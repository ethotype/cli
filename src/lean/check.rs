//! Ask the unmodified checker in a fresh private folder. A compiler error, crash or timeout must never be confused
//! with a checked negative result.
use super::{
    Limit, Log,
    layers::{self, Source},
    modules,
};
use crate::{
    composition,
    content::{hex, sha256},
    error::Result,
    identity, invalid, limits,
    models::{Library, Rule, Text},
    need,
    sys::{self, Limits, TempDir},
    toolchain,
};
use std::{ffi::OsString, fmt::Write, path::Path, sync::Arc};

#[derive(Debug, Clone, Copy)]
pub enum Question<'a> {
    /// Print the rule, or a definition of its model.
    Inspect { rule: &'a Rule, names: Option<&'a [u8]>, name: Option<&'a str> },
    /// Load a model and the libraries on it and nothing else. A layer that is replayed says how many steps that took.
    /// With `again` all of them are replayed, also those that an earlier check has kept.
    Layers { model: &'a Text, libraries: &'a [Arc<Library>], again: bool },
    /// check or validate what is in a private folder: rules on this model, contracts, and uncompressed proofs
    /// with the libraries that they name, from the model upwards. lean/Verify.lean says which files it has.
    Folder { action: &'a str, folder: &'a Path, model: &'a Text, libraries: &'a [Arc<Library>] },
}

/// A private folder with proofs and what they are about.
#[derive(Debug)]
pub struct Folder {
    work: TempDir,
    /// For each proof its contracts and its premises, by their numbers in this folder.
    graph: String,
}

impl Folder {
    /// About these contracts, and for so many rows of values.
    pub fn new(codes: &[Vec<u8>], rows: &[Vec<String>]) -> Result<Self> {
        let folder = Self { work: TempDir::new()?, graph: String::new() };
        for (at, code) in codes.iter().enumerate() {
            folder.write(&format!("c{at}.hex"), hex(code).as_bytes())?;
            folder.write(&format!("c{at}.digest"), hex(&sha256(code)).as_bytes())?;
        }
        folder.write("values", rows.iter().map(|row| row.join(" ") + "\n").collect::<String>().as_bytes())?;
        Ok(folder)
    }

    fn write(&self, name: &str, data: &[u8]) -> Result {
        sys::create_new(&self.work.path().join(name), data)
    }

    /// The next proof. Its premises are earlier ones.
    pub fn add(&mut self, rule: &Rule, proof: &[u8], contracts: &[usize], premises: &[usize]) -> Result {
        let at = self.graph.lines().count();
        self.write(&format!("n{at}.expr"), rule)?;
        self.write(&format!("n{at}.proof"), proof)?;
        let premises = if premises.is_empty() { "-".into() } else { composition::csv(premises) };
        let _ = writeln!(self.graph, "{} {premises}", composition::csv(contracts));
        Ok(())
    }

    /// The rule of a premise whose proof nobody has here. Only validate can do without that proof.
    pub fn premise(&self, at: usize, rule: &Rule) -> Result {
        self.write(&format!("p{at}.expr"), rule)
    }

    /// Check or validate the proofs, for rules on this model and with these libraries. This is the last step.
    pub fn question<'a>(
        &'a self,
        action: &'a str,
        model: &'a Text,
        libraries: &'a [Arc<Library>],
    ) -> Result<Question<'a>> {
        self.write("graph", self.graph.as_bytes())?;
        Ok(Question::Folder { action, folder: self.work.path(), model, libraries })
    }
}

/// Lean accepted a proof with the claim IF, and its evaluator is false for these values. So the proof says nothing
/// about them.
pub const UNCOVERED: &str = "UNCOVERED";

/// The answer of Lean without its line break. Everything else is an error, never a verdict.
pub fn ask(question: Question, log: &mut Log, limit: Limit) -> Result<String> {
    let work = TempDir::new()?;
    // The checker gets private copies, so nobody can exchange a file between two steps.
    let file = |name: &str, data: &[u8]| -> Result<OsString> {
        let path = work.path().join(name);
        sys::create_new(&path, data)?;
        Ok(path.into())
    };
    let again = matches!(question, Question::Layers { again: true, .. });
    let (action, args, model, libraries) = match question {
        Question::Inspect { rule, names, name } => {
            let mut args = vec![file("rule.expr", rule)?];
            if let Some(names) = names {
                args.extend(["--names".into(), file("rule.names", names)?]);
            }
            args.extend(name.map(OsString::from));
            ("inspect", args, &**rule.model(), &[][..])
        }
        Question::Layers { model, libraries, .. } => ("layers", vec![], model, libraries),
        Question::Folder { action, folder, model, libraries } => (action, vec![folder.into()], model, libraries),
    };
    let checker = modules::stage(work.path(), log, limit)?;
    // Without the folder of the checker, nothing of what earlier checks kept is there.
    let kept = if again { None } else { checker.as_deref() };
    let (layers, staged) = below(work.path(), kept, model, libraries, true, log, limit)?;
    // Importing takes longest, so Lean imports everything once, for the compiled checker and for the kernel.
    let program = b"import Verify\nexample := keepImports%\ndef main := Ethotype.Checker.main\n";
    let program = file("Check.lean", program)?;
    let mut command = toolchain::command("lean")?;
    super::imports(&mut command, &[work.path()])?;
    command.current_dir(work.path());
    let (memory, limits) = limits(libraries.len(), staged.kept);
    command.args(["-t0", "-M", &memory.to_string(), "-j1", "-s", "65536", "--run"]).arg(program).args(layers);
    let (status, output) = log.run(command.arg(action).args::<Vec<OsString>, _>(args), limit, limits, true)?;
    need!(status.success(), "Lean did not accept this. It ended with {status}");
    let answer = answer(action, &output).ok_or_else(|| invalid!("Lean gave an unexpected answer"))?;
    // Only now: every layer that Lean replayed has passed, within the limits of one check.
    staged.keep();
    Ok(answer)
}

/// Put a model and the libraries on it into the folder of a Lean program. Returns the arguments that name them, and what
/// a check keeps of them once it has its answer. Without `keep`, the program writes no layer: only the checker does.
///
/// The model and its libraries are layers. A check keeps those that it replays as modules, and the next check gets
/// the modules in place of the texts. A layer is known by the CID of its list of links, which follows from its
/// blocks like the text that Lean gets. So a kept module is of exactly the text that Lean would replay in its
/// place, on exactly these layers below. The model without parts is no layer, because Lean has it already.
pub(super) fn below(
    work: &Path,
    checker: Option<&Path>,
    model: &Text,
    libraries: &[Arc<Library>],
    keep: bool,
    log: &mut Log,
    limit: Limit,
) -> Result<(Vec<OsString>, layers::Staged)> {
    need!(libraries.len() <= limits::LIBRARIES, "A proof names at most {} libraries", limits::LIBRARIES);
    let own = (!model.parts().is_empty()).then(|| (identity::model_cid(model), model));
    let above = identity::stack(model, libraries)?;
    let above = above.iter().map(|layer| (layer.cid.clone(), &layer.library.text));
    let chain: Vec<(String, &Text)> = own.into_iter().chain(above).collect();
    let cids: Vec<String> = chain.iter().map(|(cid, _)| cid.clone()).collect();
    let staged = layers::stage(checker, &cids, work, log, limit);
    let mut args: Vec<OsString> = vec![];
    for (at, (cid, text)) in chain.iter().enumerate() {
        // The first layer is the model, unless that one has no parts.
        let library = at > 0 || model.parts().is_empty();
        let (word, name) = if library { ("library", Some(cid)) } else { ("model", None) };
        match &staged.sources[at] {
            Source::Kept(module) => {
                args.push(format!("--kept-{word}").into());
                args.extend(name.map(OsString::from));
                args.push(module.into());
            }
            source => {
                let path = work.join(format!("layer-{at}.ndjson"));
                sys::create_new(&path, &text.unpack()?)?;
                args.push(format!("--{word}").into());
                args.extend(name.map(OsString::from));
                args.push(path.into());
                args.extend(if keep { source.keep() } else { vec![] });
            }
        }
    }
    Ok((args, staged))
}

/// What Lean may use in a check: its own limit in MB, and the limits of the process. macOS cannot limit address space,
/// and Lean's own limit applies everywhere. The address space is twice that. kept is the size of the modules that the
/// check imports in place of texts.
///
/// The limits are the same whether the kernel replays the layers or Lean imports their modules. The rule and the
/// proof take their own time of that. So a proof that has its answer on the first check has it on every later one,
/// and does not lose it because its layers are kept. Lean maps a module into its memory, so the modules add their size.
fn limits(libraries: usize, kept: u64) -> (u64, Limits) {
    let (seconds, memory) = match libraries {
        0 => (limits::SECONDS, limits::MEMORY),
        _ => (limits::LIBRARY_SECONDS, limits::LIBRARY_MEMORY),
    };
    let memory = memory + kept.div_ceil(1 << 20);
    (memory, Limits { cpu_seconds: Some(seconds), memory: Some(memory << 21) })
}

/// The only outputs that count, after a clean end of Lean.
fn answer(action: &str, output: &[u8]) -> Option<String> {
    let text = std::str::from_utf8(output).ok()?.strip_suffix('\n')?;
    let expected = match action {
        "inspect" => !text.trim().is_empty(),
        "validate" => matches!(text, "PASS" | "FAIL" | "IFF" | "IF"),
        // The steps of each layer, from the model upwards.
        "layers" => text
            .strip_prefix("LAYERS ")
            .is_some_and(|steps| steps.split(' ').all(|step| step == "-" || step.parse::<u64>().is_ok())),
        // One line for each row of values.
        "check" => text.split('\n').all(|line| matches!(line, "PASS" | "FAIL" | UNCOVERED | "UNKNOWN")),
        _ => false,
    };
    expected.then(|| text.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_check_has_the_same_limits_on_texts_and_on_their_modules() {
        let mb = 1u64 << 20;
        let all = |libraries, kept| {
            let (lean, process) = super::limits(libraries, kept);
            (process.cpu_seconds.unwrap(), lean, process.memory.unwrap())
        };
        // What a proof without libraries may use, and what one with a library or with four.
        let kinds = [
            (0, limits::SECONDS, limits::MEMORY),
            (1, limits::LIBRARY_SECONDS, limits::LIBRARY_MEMORY),
            (limits::LIBRARIES, limits::LIBRARY_SECONDS, limits::LIBRARY_MEMORY),
        ];
        for (libraries, seconds, memory) in kinds {
            assert_eq!(all(libraries, 0), (seconds, memory, 2 * memory * mb));
            // Lean imports modules of 67 MB and a byte. The proof has the same time, and the modules have room.
            assert_eq!(all(libraries, 67 * mb + 1), (seconds, memory + 68, 2 * (memory + 68) * mb));
        }
        assert_eq!(all(0, 0), (60, 4096, 8 << 30));
        assert_eq!(all(1, 0), (150, 8192, 16 << 30));
    }

    #[test]
    fn only_exact_answers_count() {
        for (action, good) in [
            ("inspect", "fun code => True\nmore"),
            ("validate", "PASS"),
            ("validate", "FAIL"),
            ("validate", "IFF"),
            ("validate", "IF"),
            ("layers", "LAYERS 1200"),
            ("layers", "LAYERS - 7 -"),
            ("check", "PASS"),
            ("check", "FAIL"),
            ("check", "UNCOVERED"),
            ("check", "UNKNOWN"),
            ("check", "PASS\nFAIL\nUNKNOWN\nUNCOVERED"),
        ] {
            assert_eq!(answer(action, format!("{good}\n").as_bytes()).as_deref(), Some(good));
            assert_eq!(answer(action, good.as_bytes()), None, "cut off {action}");
        }
        for (action, bad) in [
            ("inspect", " "),
            ("check", ""),
            ("check", "IFF"),
            ("check", "PASS\n"),
            ("check", "PASS\n\nFAIL"),
            ("check", "pass"),
            ("check", " PASS"),
            ("check", "PASS\r"),
            ("check", "warning\nPASS"),
            ("validate", "PASS 0"),
            ("validate", "UNCOVERED"),
            ("validate", "UNKNOWN"),
            ("validate", "PASS\nPASS"),
            ("layers", "LAYERS "),
            ("layers", "LAYERS 1  2"),
            ("layers", "LAYERS x"),
            ("layers", "PASS"),
            ("anything", "PASS"),
        ] {
            assert_eq!(answer(action, format!("{bad}\n").as_bytes()), None, "{action} {bad:?}");
        }
        assert_eq!(answer("check", b"PASS\xff\n"), None);
    }

    #[test]
    fn libraries_out_of_order_never_reach_lean() {
        // No module stands for a library that does not rest on the layer before it, and no text either.
        let model = Text::default();
        let on = |base: &str, text: &[u8]| Arc::new(Library::new(base, Text::cut(text).unwrap()).unwrap());
        let low = on(&identity::model_cid(&model), b"low\n");
        let top = on(&identity::library_cid(&low), b"top\n");
        let folder = TempDir::new().unwrap();
        for libraries in
            [&[top.clone(), low.clone()][..], std::slice::from_ref(&top), &[low.clone(), low.clone(), top.clone()]]
        {
            // Every question gets its libraries through here before Lean starts, so this needs no Lean.
            let found = below(folder.path(), None, &model, libraries, true, &mut Log::quiet(), Limit::seconds(1));
            let error = found.expect_err("libraries out of order").text;
            assert!(error.contains("of this proof rests on"), "{error}");
            assert_eq!(std::fs::read_dir(folder.path()).unwrap().count(), 0);
        }
    }
}
