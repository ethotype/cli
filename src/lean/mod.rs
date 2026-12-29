//! Everything that runs Lean, and the Lean sources that are part of this program.
use crate::{
    content,
    error::{Error, Kind, Result},
    invalid, limits,
    models::Rule,
    need,
    sys::{self, Limits, TempDir},
    toolchain,
};
use std::{
    io,
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    time::{Duration, Instant},
};

pub mod author;
pub mod check;
mod layers;
pub mod modules;
pub mod runtime;
mod tool;

pub use tool::tool;

/// A file of the Lean sources. They are part of the program, so nobody can change them on disk.
#[macro_export]
macro_rules! lean_source {
    ($name:literal) => {
        include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/lean/", $name))
    };
}

/// The Lean that every model names, with the SHA-256 of its file. Another Lean would be another set of rules.
#[cfg(test)]
const PINNED: (&[u8], &str) =
    (lean_source!("lean-toolchain"), "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205");

/// One time limit for all processes of a task.
#[derive(Debug, Clone, Copy)]
pub struct Limit {
    seconds: u64,
    end: Instant,
}

impl Limit {
    pub fn seconds(seconds: u64) -> Self {
        Self { seconds, end: Instant::now() + Duration::from_secs(seconds) }
    }

    /// For work that the user watches and can cancel.
    pub fn none() -> Self {
        Self::seconds(u32::MAX.into())
    }

    pub fn left(self) -> Duration {
        self.end.saturating_duration_since(Instant::now())
    }

    fn passed(self) -> Error {
        let text = format!("Local processing timed out after {}s. Retry with fewer simultaneous jobs.", self.seconds);
        Error::new(Kind::Timeout, text)
    }
}

/// Where the messages of a compilation go.
#[derive(Debug)]
pub enum Log {
    /// To stderr, as they come.
    Live,
    /// Kept for an error text.
    Kept(Vec<u8>),
}

impl Log {
    pub fn quiet() -> Self {
        Self::Kept(vec![])
    }

    pub fn say(&mut self, text: &str) {
        match self {
            Self::Live => sys::progress(text),
            Self::Kept(kept) => kept.extend(format!("{text}\n").bytes()),
        }
    }

    /// What was kept, without the end of the last line.
    pub fn text(&self) -> String {
        match self {
            Self::Live => String::new(),
            Self::Kept(kept) => String::from_utf8_lossy(kept).trim().to_string(),
        }
    }

    /// Run a child and log its messages. With answer, stdout is returned and only stderr is a message.
    fn run(
        &mut self,
        command: &mut Command,
        limit: Limit,
        limits: Limits,
        answer: bool,
    ) -> Result<(ExitStatus, Vec<u8>)> {
        let live = matches!(self, Self::Live);
        let stdout = if live && !answer { Stdio::from(io::stderr()) } else { Stdio::piped() };
        let stderr = if live { Stdio::inherit() } else { Stdio::piped() };
        let done = sys::run_with(command, b"", limit.left(), limits, stdout, stderr)
            .map_err(|err| if err.kind == Kind::Timeout { limit.passed() } else { err })?;
        if let Self::Kept(kept) = self {
            if !answer {
                kept.extend(&done.stdout);
            }
            kept.extend(&done.stderr);
        }
        Ok((done.status, done.stdout))
    }
}

/// Let Lean import the modules in these folders. LEAN_PATH is a list, so a colon would add a folder of somebody else.
fn imports<P: AsRef<Path>>(command: &mut Command, modules: &[P]) -> Result {
    for folder in modules {
        let folder = folder.as_ref();
        let colon = folder.as_os_str().as_encoded_bytes().contains(&b':');
        need!(!colon, "Lean cannot use {}, because the path has a colon", folder.display());
    }
    let path = std::env::join_paths(modules.iter().map(AsRef::as_ref)).map_err(|err| invalid!("{err}"))?;
    command.env("LEAN_PATH", path);
    Ok(())
}

/// Lean as authors run it. modules are the folders with the compiled modules that a file can import.
fn compiler<P: AsRef<Path>>(modules: &[P]) -> Result<Command> {
    let mut command = toolchain::command("lean")?;
    imports(&mut command, modules)?;
    command.args(["-j1", "-s", "65536"]);
    Ok(command)
}

/// Compile a Lean file of a project, by its path below `root`, which also names the module. Returns whether Lean
/// accepted it.
pub fn compile(
    root: &Path,
    file: &str,
    out: &Path,
    folders: &[PathBuf],
    options: &[&str],
    log: &mut Log,
    limit: Limit,
) -> Result<bool> {
    let mut command = compiler(folders)?;
    for option in options {
        command.arg("-D").arg(option);
    }
    command.current_dir(root).arg("-o").arg(out).arg(file);
    Ok(log.run(&mut command, limit, Limits::default(), false)?.0.success())
}

/// Run Lake in the project of an author, which can run any program that the project names. Returns whether it
/// succeeded, and what it wrote if `answer` asks for that.
pub fn lake(root: &Path, args: &[&str], answer: bool, log: &mut Log, limit: Limit) -> Result<(bool, String)> {
    let mut command = toolchain::command("lake")?;
    need!(
        Path::new(command.get_program()).is_file(),
        "This project has a lakefile. Lake comes with a full Lean, and Ethotype installs a small one. Get it with \
         elan toolchain install {}, from https://lean-lang.org/install",
        String::from_utf8_lossy(lean_source!("lean-toolchain")).trim()
    );
    command.current_dir(root).args(args);
    let (status, output) = log.run(&mut command, limit, Limits::default(), answer)?;
    Ok((status.success(), String::from_utf8_lossy(&output).into_owned()))
}

/// The rule as Lean prints it, with these names for its definitions, types and variables. If they are not for this rule,
/// the answer is why. Whoever published them has chosen them, so nothing else may depend on them.
pub fn named(rule: &Rule, names: &[u8]) -> Result<std::result::Result<String, String>> {
    let (mut log, limit) = (Log::quiet(), Limit::seconds(limits::WAIT));
    let question = check::Question::Inspect { rule, names: Some(names), name: None };
    match check::ask(question, &mut log, limit) {
        Ok(text) => Ok(Ok(text.trim().to_string())),
        Err(err) if err.kind == Kind::Timeout => Ok(Err("Lean needs too long for them".into())),
        Err(err) if err.kind != Kind::Invalid => Err(err),
        Err(_) => {
            let text = log.text();
            let reason = text.lines().find_map(|line| line.strip_prefix("uncaught exception: names: "));
            let reason = reason.filter(|reason| reason.len() <= 400 && reason.chars().all(content::printable));
            Ok(Err(reason.unwrap_or("Lean cannot use them").into()))
        }
    }
}

/// The rule as Lean prints it, with a definition or a type of its model.
pub fn inspect(rule: &Rule, name: Option<&str>) -> Result<String> {
    if name.is_none() {
        toolchain::require()?;
    } else {
        need!(name.is_some_and(definition), "Expected the name of a definition, such as Wallet.OnlyTheOwnerPays");
    }
    let (mut log, limit) = (Log::quiet(), Limit::seconds(limits::WAIT));
    let result = check::ask(check::Question::Inspect { rule, names: None, name }, &mut log, limit);
    let said = log.text();
    match (result, name) {
        (Ok(text), _) => Ok(text.trim().to_string()),
        (Err(err), Some(name)) if err.kind == Kind::Timeout => {
            Err(invalid!("Lean timed out after {}s while inspecting {name}", limit.seconds))
        }
        (Err(err), _) if err.kind != Kind::Invalid => Err(err),
        // A rule that reads the bytes of code beside its model is no rule. Its author has to know which name it was.
        (Err(_), _) if unsealed(&said).is_some() => Err(invalid!("{}", unsealed(&said).unwrap_or_default())),
        (Err(_), None) => Err(invalid!("Lean rejected this predicate")),
        (Err(_), Some(name)) if said.contains("expected a definition or a type of the model") => Err(invalid!(
            "{name} is neither a definition nor a type of this property's model or of Lean's Init and Std"
        )),
        (Err(_), Some(_)) => Err(invalid!("Lean could not check the predicate and print this part of the model")),
    }
}

/// What the checker says about a rule on a model with parts that uses a name of Lean for bytes, see `readRule` in
/// lean/Predicate.lean.
fn unsealed(said: &str) -> Option<&str> {
    let line = said.lines().find_map(|line| line.strip_prefix("uncaught exception: "))?;
    let known = line.starts_with("The rule uses ") && line.contains("a name of Lean itself for the bytes of code");
    (known && line.len() <= 400 && line.chars().all(content::printable)).then_some(line)
}

/// The name of a declaration, never other Lean code.
fn definition(name: &str) -> bool {
    name.len() <= 256
        && name.split('.').all(|part| {
            part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        })
}

/// Lean prints the whole contract as one number.
pub fn shorten(text: &str) -> String {
    let mut out = String::new();
    for part in text.split_inclusive(|c: char| !c.is_ascii_digit()) {
        let digits = part.trim_end_matches(|c: char| !c.is_ascii_digit());
        out.push_str(if digits.len() < 50 { digits } else { "…" });
        out.push_str(&part[digits.len()..]);
    }
    out.trim().to_string()
}

/// Type-check one trusted local source, which can import the modules in these folders. Returns the exit status: 0, or
/// 2 for whatever Lean reports. Lean ends with 1 for an error, which stands for FAIL in Ethotype.
pub fn env(source: &Path, folders: &[PathBuf]) -> Result<i32> {
    let work = TempDir::new()?;
    modules::stage(work.path(), &mut Log::Live, Limit::none())?;
    let folders = [&[work.path().to_path_buf()], folders].concat();
    let mut command = compiler(&folders)?;
    let (limits, streams) = (Limits::default(), [Stdio::inherit(), Stdio::inherit()]);
    let [stdout, stderr] = streams;
    let done = sys::run_with(command.arg(source), b"", Limit::none().left(), limits, stdout, stderr)?;
    Ok(if done.status.success() { 0 } else { 2 })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_toolchain_is_unchanged() {
        assert_eq!(crate::content::hex(&crate::content::sha256(PINNED.0)), PINNED.1);
    }

    #[test]
    fn a_colon_adds_no_folder() {
        let mut command = Command::new("lean");
        assert!(imports(&mut command, &["/tmp/a", "/tmp/a:b/c"]).is_err());
        assert_eq!(command.get_envs().count(), 0);
        assert!(imports(&mut command, &["/tmp/a b/c", "/tmp/d"]).is_ok());
        let path = command.get_envs().next().and_then(|(_, value)| value).unwrap();
        assert_eq!(path, "/tmp/a b/c:/tmp/d");
    }

    #[test]
    fn only_names_are_inspected() {
        for good in ["Wallet.OnlyTheOwnerPays", "Code.read", "_a.b'"] {
            assert!(definition(good), "{good}");
        }
        for bad in ["", ".", "A.", "a..b", "1a", "a b", "Wallet.Rule\n#eval IO.println 1", "é", &"a".repeat(257)] {
            assert!(!definition(bad), "{bad:?}");
        }
    }

    #[test]
    fn long_numbers_are_left_out() {
        let (short, long) = ("7".repeat(49), "7".repeat(50));
        assert_eq!(shorten(&format!(" a{long}b {short} é{long}\n")), format!("a…b {short} é…"));
        assert_eq!(shorten(&long), "…");
        assert_eq!(shorten(""), "");
    }

    #[test]
    fn a_rule_beside_its_model_is_named() {
        let why = "The rule uses ByteArray.size, a name of Lean itself for the bytes of code. Its model has parts";
        let said = format!("Checking the rule with Lean…\nuncaught exception: {why}\nLean did not accept this.");
        assert_eq!(unsealed(&said), Some(why));
        for other in [
            "uncaught exception: kernel rejected rule",
            "The rule uses a name of Lean itself for the bytes of code",
            "",
        ] {
            assert_eq!(unsealed(other), None);
        }
        let long = format!(
            "uncaught exception: The rule uses {}, a name of Lean itself for the bytes of code",
            "x".repeat(400)
        );
        assert_eq!(unsealed(&long), None);
    }

    #[test]
    fn messages() {
        let mut log = Log::quiet();
        let mut run = |script: &str, limit, answer| {
            log.run(Command::new("/bin/sh").args(["-c", script]), limit, Limits::default(), answer)
        };
        let (status, output) = run("echo PASS; echo why >&2; exit 3", Limit::none(), true).unwrap();
        assert_eq!((status.code(), &output[..]), (Some(3), &b"PASS\n"[..]));
        run("echo more", Limit::none(), false).unwrap();
        let err = run("sleep 9", Limit { seconds: 240, end: Instant::now() }, true).unwrap_err();
        assert_eq!(err.text, "Local processing timed out after 240s. Retry with fewer simultaneous jobs.");
        log.say("end");
        assert_eq!(log.text(), "why\nmore\nend");
    }
}
