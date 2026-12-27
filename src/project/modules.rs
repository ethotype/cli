//! The Lean modules of a project: which files they are, and how they are compiled. A project without packages needs
//! nothing but Ethotype. One with a lakefile is built by Lake.
//!
//! Compiled modules in the folder of a project are never taken for what its sources say. Ethotype keeps its own in
//! a private cache, and Lake checks the ones that it made.
use super::form;
use crate::{
    cache,
    content::{hex, sha256},
    error::{Error, Kind, Result},
    invalid,
    lean::{self, Limit, Log, modules::lock_within},
    lean_source, need,
    sys::{self, TempDir},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    path::{Path, PathBuf},
};

/// The modules that Ethotype supplies for a model and a library that the project names by a CID.
pub const MODEL: &str = "Model";
pub const LIBRARY: &str = "Library";
/// The folder of the files that Ethotype writes into a project, and the first part of their modules.
pub const GENERATED: &str = "Ethotype";
/// Compiled modules of a project that nobody has used for so long are removed.
const UNUSED: std::time::Duration = std::time::Duration::from_secs(30 * 24 * 60 * 60);

/// The imports of a Lean file, and where they end.
pub fn header(text: &str) -> (Vec<String>, usize) {
    let (mut imports, mut at, mut end) = (vec![], 0, 0);
    loop {
        at = skip(text, at);
        let rest = &text[at..];
        let word = &rest[..rest.find(|c: char| c.is_whitespace()).unwrap_or(rest.len())];
        match word {
            "module" | "prelude" => (at, end) = (at + word.len(), at + word.len()),
            "public" | "meta" => at += word.len(),
            "import" => {
                at = skip(text, at + word.len());
                if text[at..].starts_with("all") && text[at + 3..].starts_with(char::is_whitespace) {
                    at = skip(text, at + 3);
                }
                let rest = &text[at..];
                let name = &rest[..rest.find(|c: char| c.is_whitespace()).unwrap_or(rest.len())];
                imports.push(name.replace(['«', '»'], ""));
                at += name.len();
                end = at;
            }
            _ => return (imports, end),
        }
    }
}

/// The next byte that is neither space nor comment.
fn skip(text: &str, mut at: usize) -> usize {
    loop {
        let rest = &text[at..];
        let blank = rest.len() - rest.trim_start().len();
        at += blank;
        let rest = &text[at..];
        if rest.starts_with("--") {
            at += rest.find('\n').unwrap_or(rest.len());
        } else if rest.starts_with("/-") {
            let (mut depth, mut inner) = (0, 0);
            loop {
                let here = &rest[inner..];
                if here.starts_with("/-") {
                    (depth, inner) = (depth + 1, inner + 2);
                } else if here.starts_with("-/") {
                    (depth, inner) = (depth - 1, inner + 2);
                } else {
                    let Some(next) = here.chars().next() else { return text.len() };
                    inner += next.len_utf8();
                }
                if depth == 0 {
                    break;
                }
            }
            at += inner;
        } else {
            return at;
        }
    }
}

/// Whether every Lean has this module.
pub fn shipped(module: &str) -> bool {
    ["Init", "Std", "Lean"].contains(&module.split('.').next().unwrap_or_default())
}

/// The file of a module below the folder of the project.
pub fn file(module: &str) -> String {
    module.replace('.', "/") + ".lean"
}

fn text(here: &Path, file: &str) -> Result<String> {
    let path = here.join(file);
    let data = fs::read(&path).map_err(|err| Error::file(&path, err))?;
    String::from_utf8(data).map_err(|_| invalid!("{file} is no valid UTF-8"))
}

/// The files of the project that these modules consist of, each with the SHA-256 of its text, and every module that
/// they import from elsewhere.
pub fn closure(here: &Path, modules: &[String]) -> Result<(BTreeMap<String, String>, BTreeSet<String>)> {
    let (mut files, mut others, mut todo) = (BTreeMap::new(), BTreeSet::new(), modules.to_vec());
    while let Some(module) = todo.pop() {
        let name = file(&module);
        if files.contains_key(&name) || others.contains(&module) {
            continue;
        }
        if shipped(&module) || !form::named(&module) || !sys::regular(&here.join(&name)) {
            others.insert(module);
            continue;
        }
        let text = text(here, &name)?;
        files.insert(name, hex(&sha256(text.as_bytes())));
        todo.extend(header(&text).0);
    }
    Ok((files, others))
}

/// The files that say how Lake builds a project.
pub const LAKE: [&str; 3] = ["lakefile.toml", "lakefile.lean", "lean-toolchain"];
/// The packages that it has found for the project.
pub const PACKAGES: &str = "lake-manifest.json";

fn has_lake(here: &Path) -> bool {
    LAKE[..2].iter().any(|name| here.join(name).is_file())
}

/// The compiled modules of a project.
pub struct Lean {
    here: PathBuf,
    lake: bool,
    /// The folder with what Ethotype compiles itself.
    out: PathBuf,
    /// Where a tool finds all of them.
    pub folders: Vec<PathBuf>,
    /// The modules that Ethotype supplies, each with a word for what it has.
    given: BTreeMap<String, String>,
    /// What is compiled, with a digest of everything that it comes from.
    stamps: BTreeMap<String, String>,
    /// The modules that Lake has built or found up to date.
    built: BTreeSet<String>,
    /// Those that it tried together and could not build all of. It has said why.
    tried: BTreeSet<String>,
    _lock: Option<File>,
    _work: Option<TempDir>,
}

impl Lean {
    pub fn new(here: &Path, limit: Limit) -> Result<Self> {
        let folder = if here.as_os_str().is_empty() { Path::new(".") } else { here };
        let here = folder.canonicalize().map_err(|err| Error::file(folder, err))?;
        let key = hex(&sha256(here.as_os_str().as_encoded_bytes()));
        let (mut lock, mut work) = (None, None);
        let out = match cache::directory("modules").filter(|root| cache::prepare(root).is_ok()) {
            Some(root) => {
                cache::tidy(&root, UNUSED);
                let out = root.join(&key);
                cache::make(&out).map_err(|err| Error::file(&out, err))?;
                cache::mark(&out);
                lock = lock_within(&root.join(format!("{key}.lock")), limit.left())?;
                need!(lock.is_some(), "Another command is compiling this project");
                out
            }
            None => work.insert(TempDir::new()?).path().to_path_buf(),
        };
        let lake = has_lake(&here);
        let folders = vec![out.clone()];
        Ok(Self {
            here,
            lake,
            out,
            folders,
            given: BTreeMap::new(),
            stamps: BTreeMap::new(),
            built: BTreeSet::new(),
            tried: BTreeSet::new(),
            _lock: lock,
            _work: work,
        })
    }

    pub fn lake(&self) -> bool {
        self.lake
    }

    /// Supply a module that is in this folder. `stamp` says what it has.
    pub fn give(&mut self, module: &str, folder: &Path, stamp: &str) {
        if !self.folders.iter().any(|known| known == folder) {
            self.folders.push(folder.into());
        }
        self.given.insert(module.into(), stamp.into());
    }

    /// Let Lake build all of these at once, because every start of Lake looks at every package. What it cannot build
    /// fails again when somebody needs it.
    pub fn ahead(&mut self, modules: &[String], log: &mut Log, limit: Limit) -> Result {
        match self.build(modules, log, limit) {
            Err(err) if err.kind == Kind::Invalid => self.tried.extend(modules.iter().cloned()),
            result => return result,
        }
        Ok(())
    }

    /// Compile these modules and what they import.
    pub fn compile(&mut self, modules: &[String], log: &mut Log, limit: Limit) -> Result {
        if self.lake {
            return self.build(modules, log, limit);
        }
        modules.iter().try_for_each(|module| self.own(module, &mut vec![], log, limit).map(drop))
    }

    /// A digest that changes with anything that this compiled module comes from.
    pub fn stamp(&self, module: &str) -> Result<String> {
        if let Some(stamp) = self.stamps.get(module) {
            return Ok(stamp.clone());
        }
        // Lake notes such a digest beside each module. Somebody who compiled a package elsewhere may have left it out.
        let path = file(module);
        let place = |ending: &str| {
            let name = Path::new(&path).with_extension(ending);
            self.folders.iter().map(|folder| folder.join(&name)).find(|path| path.is_file())
        };
        let trace = place("trace").and_then(|path| fs::read(path).ok());
        let trace = trace.and_then(|raw| serde_json::from_slice::<serde_json::Value>(&raw).ok());
        if let Some(hash) = trace.as_ref().and_then(|trace| trace["depHash"].as_str()) {
            return Ok(hash.into());
        }
        let path = place("olean").ok_or_else(|| invalid!("There is no compiled module {module}"))?;
        Ok(hex(&sha256(&fs::read(&path).map_err(|err| Error::file(path, err))?)))
    }

    fn own(&mut self, module: &str, open: &mut Vec<String>, log: &mut Log, limit: Limit) -> Result<String> {
        if let Some(stamp) = self.stamps.get(module).or_else(|| self.given.get(module)) {
            return Ok(stamp.clone());
        }
        if shipped(module) {
            return Ok("lean".into());
        }
        need!(!open.iter().any(|known| known == module), "{} imports itself", open.join(" imports "));
        let name = file(module);
        let user = open.last().map_or_else(|| "ethotype.toml names".into(), |user| format!("{} imports", file(user)));
        need!(
            form::named(module) && sys::regular(&self.here.join(&name)),
            "{user} {module}, which is neither a file of this project nor a part of Lean. A project that uses packages, \
             such as Mathlib, needs a lakefile.toml, and then Ethotype builds it with Lake"
        );
        let first = module.split('.').next().unwrap_or_default();
        need!(
            !first.starts_with("Pcc") && !first.starts_with("Layer_") && !["Predicate", "Verify"].contains(&first),
            "Rename {name}. Ethotype uses that name itself"
        );
        let source = text(&self.here, &name)?;
        let mut parts =
            vec![hex(&sha256(lean_source!("lean-toolchain"))), module.to_string(), hex(&sha256(source.as_bytes()))];
        open.push(module.into());
        for import in header(&source).0 {
            parts.push(self.own(&import, open, log, limit)?);
        }
        open.pop();
        let stamp = hex(&sha256(parts.join("\n").as_bytes()));
        let (compiled, noted) =
            (self.out.join(&name).with_extension("olean"), self.out.join(&name).with_extension("stamp"));
        let fresh = sys::regular(&compiled) && fs::read(&noted).is_ok_and(|known| known == stamp.as_bytes());
        if !fresh {
            let folder = compiled.parent().unwrap_or(&self.out);
            fs::create_dir_all(folder).map_err(|err| Error::file(folder, err))?;
            // Without its note, a module that is only half there is compiled again.
            if sys::present(&noted) {
                fs::remove_file(&noted).map_err(|err| Error::file(&noted, err))?;
            }
            log.say(&format!("Compiling {name}…"));
            let folders = self.folders.clone();
            let done = lean::compile(&self.here, &name, &compiled, &folders, &[], log, limit)?;
            need!(done, "Lean does not accept {name}");
            fs::write(&noted, &stamp).map_err(|err| Error::file(&noted, err))?;
        }
        self.stamps.insert(module.into(), stamp.clone());
        Ok(stamp)
    }

    /// What a lakefile lacks that knows nothing of the files which Ethotype writes.
    fn hint(&self) -> String {
        let knows = |name: &&str| fs::read_to_string(self.here.join(name)).is_ok_and(|text| text.contains(GENERATED));
        if !self.here.join(GENERATED).is_dir() || LAKE[..2].iter().any(knows) {
            return String::new();
        }
        format!(
            ". Its lakefile.toml lacks the files that Ethotype writes. Add\n\n\
             [[lean_lib]]\nname = \"{GENERATED}\"\nglobs = [\"{GENERATED}.+\"]"
        )
    }

    fn build(&mut self, modules: &[String], log: &mut Log, limit: Limit) -> Result {
        let pinned = String::from_utf8_lossy(lean_source!("lean-toolchain")).trim().to_string();
        let named = fs::read_to_string(self.here.join("lean-toolchain")).unwrap_or_default().trim().to_string();
        need!(
            named == pinned,
            "Ethotype checks proofs with {pinned}, and the file lean-toolchain of this project {}. Write {pinned} into it",
            if named.is_empty() { "names no Lean".into() } else { format!("names {named}") }
        );
        let new: Vec<&String> = modules.iter().filter(|module| !self.built.contains(*module)).collect();
        if new.is_empty() {
            return Ok(());
        }
        let targets: Vec<String> = new.iter().map(|module| format!("+{module}")).collect();
        // Without this level, Lake repeats every warning about every package each time.
        let args = ["--log-level=error", "build"].into_iter().chain(targets.iter().map(String::as_str));
        let args: Vec<&str> = args.collect();
        let (mut quiet, tried) = (Log::quiet(), new.iter().all(|module| self.tried.contains(*module)));
        let log = if tried { &mut quiet } else { log };
        log.say("Building with Lake…");
        if !lean::lake(&self.here, &args, false, log, limit)?.0 {
            let names = targets.join(" ").replace('+', "");
            let above = if tried { ". It said why above" } else { "" };
            return Err(invalid!("Lake could not build {names}{above}{}", self.hint()));
        }
        self.built.extend(new.into_iter().cloned());
        if self.folders.len() == 1 {
            let (done, words) = lean::lake(&self.here, &["env"], true, log, limit)?;
            let path = words.lines().find_map(|line| line.strip_prefix("LEAN_PATH="));
            let path = path.filter(|_| done);
            let path = path.ok_or_else(|| invalid!("Lake does not say where the compiled modules are"))?;
            self.folders.extend(std::env::split_paths(path));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imports_of_a_file() {
        for (text, imports, end) in [
            ("def a := 1", &[][..], 0),
            ("import A\nimport B.C -- why\n\ndef a := 1", &["A", "B.C"], 19),
            ("/- import No /- nested -/ -/ -- import No\nimport A def a := 1", &["A"], 50),
            ("module\npublic import A\nimport all B\npublic meta import C\n/-! x -/", &["A", "B", "C"], 56),
            ("/-- open", &[], 0),
            ("import «A».B", &["A.B"], 14),
            ("", &[], 0),
        ] {
            let (found, at) = header(text);
            assert_eq!((found, at), (imports.iter().map(|name| name.to_string()).collect(), end), "{text}");
        }
    }

    #[test]
    fn files_of_a_module() {
        let folder = TempDir::new().unwrap();
        let here = folder.path();
        fs::create_dir(here.join("rules")).unwrap();
        fs::write(here.join("rules/A.lean"), "import Std\nimport B\nimport Far.Away").unwrap();
        fs::write(here.join("B.lean"), "import rules.A").unwrap();
        let (files, others) = closure(here, &["rules.A".into()]).unwrap();
        assert_eq!(files.keys().collect::<Vec<_>>(), ["B.lean", "rules/A.lean"]);
        assert_eq!(others.into_iter().collect::<Vec<_>>(), ["Far.Away", "Std"]);
        assert_eq!(files["B.lean"], hex(&sha256(b"import rules.A")));
    }
}
