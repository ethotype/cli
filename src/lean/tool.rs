//! The program under the commands of a wallet, for tests and tools that give it tables instead of blocks.
use super::{
    Limit, Log,
    check::{self, Folder, Question},
    runtime::read_bytes,
};
use crate::{
    composition::Header,
    display,
    error::{Error, Result},
    identity, invalid, limits,
    models::{Library, Rule, Text},
    need, sys, verifier,
};
use std::{path::Path, sync::Arc};

/// Run lean-check and return the exit status. None for any other command.
pub fn tool(args: &[String]) -> Option<i32> {
    let (name, args) = args.split_first()?;
    if name != "lean-check" {
        return None;
    }
    Some(check(args).unwrap_or_else(|err| {
        // Without a text, Lean has already printed the reason.
        if !err.text.is_empty() {
            sys::progress(&err.text);
        }
        2
    }))
}

const USAGE: &str = "Usage: ethotype lean-check [--model TEXT] [--library TEXT]... and one of\n  \
                     inspect RULE [--names FILE] [NAME]\n  \
                     verify RULE CONTRACT PROOF [VALUE...]\n  \
                     validate RULE CONTRACT PROOF [PREMISE_RULE...]\n  \
                     check FOLDER";

fn read(path: impl AsRef<Path>, limit: usize) -> Result<Vec<u8>> {
    let path = path.as_ref();
    sys::read_limited(path, limit)?
        .ok_or_else(|| invalid!("{} too large", path.file_name().unwrap_or_default().to_string_lossy()))
}

fn text(path: impl AsRef<Path>) -> Result<Text> {
    Text::cut(&read(path, limits::TEXT)?)
}

/// Take a flag and the path after it from the front.
fn take<'a>(args: &mut &'a [String], flag: &str) -> Option<&'a str> {
    let [first, path, rest @ ..] = *args else { return None };
    if first != flag {
        return None;
    }
    *args = rest;
    Some(path)
}

/// The model in the text of a file, and the libraries on it in others, from the lowest one upwards. Without --model it
/// is the one without parts. They are cut and named as a wallet finds them in their blocks.
fn layers(args: &mut &[String]) -> Result<(Arc<Text>, Vec<Arc<Library>>)> {
    let model = Arc::new(take(args, "--model").map_or_else(|| Ok(Text::default()), text)?);
    let (mut below, mut libraries) = (identity::model_cid(&model), vec![]);
    while let Some(path) = take(args, "--library") {
        need!(libraries.len() < limits::LIBRARIES, "A proof names at most {} libraries", limits::LIBRARIES);
        let library = Library::new(&below, text(path)?)?;
        below = identity::library_cid(&library);
        libraries.push(Arc::new(library));
    }
    Ok((model, libraries))
}

fn check(mut args: &[String]) -> Result<i32> {
    let (model, libraries) = layers(&mut args)?;
    let rule = |path: &str| Ok::<_, Error>(Rule::new(read(path, limits::RULE)?, model.clone()));
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let (log, limit) = (&mut Log::Live, Limit::none());
    // One proof in a folder of its own, for one row of values.
    let single = |[path, code, proof]: [&str; 3], values: &[&str]| {
        let mut folder = Folder::new(
            &[read_bytes(Path::new(code))?],
            &[values.iter().map(|value| value.to_string()).collect::<Vec<_>>()],
        )?;
        folder.add(&rule(path)?, &read(proof, limits::PROOF)?, &[0], &[])?;
        Ok::<_, Error>(folder)
    };
    let answer = match words[..] {
        ["inspect", path, "--names", file] => {
            need!(libraries.is_empty(), "A rule never names a library");
            // Lean says what is wrong with names, also if there are too many.
            let names = read(file, limits::RULE + limits::NAMES)?;
            let question = Question::Inspect { rule: &rule(path)?, names: Some(&names), name: None };
            display::quoted(&check::ask(question, log, limit)?)
        }
        ["inspect", path, ref name @ ..] if name.len() <= 1 => {
            need!(libraries.is_empty(), "A rule never names a library");
            let question = Question::Inspect { rule: &rule(path)?, names: None, name: name.first().copied() };
            display::quoted(&check::ask(question, log, limit)?)
        }
        ["verify", path, code, proof, ref values @ ..] if values.len() <= limits::INPUTS => {
            let folder = single([path, code, proof], values)?;
            check::ask(folder.question("check", &model, &libraries)?, log, limit)?
        }
        ["validate", path, code, proof, ref premises @ ..] if premises.len() <= limits::PREMISES => {
            let folder = single([path, code, proof], &[])?;
            let (table, code) = (read(proof, limits::PROOF)?, read_bytes(Path::new(code))?);
            let named = Header::read(&table, &identity::property_id(&rule(path)?)?, &code)?.premises.len();
            need!(
                premises.len() == named,
                "This proof has {named} premises. Name the rule of each one, in their order"
            );
            for (at, premise) in premises.iter().enumerate() {
                folder.premise(at, &rule(premise)?)?;
            }
            check::ask(folder.question("validate", &model, &libraries)?, log, limit)?
        }
        ["check", folder] => {
            let folder = std::path::absolute(folder)?;
            let question = Question::Folder { action: "check", folder: &folder, model: &model, libraries: &libraries };
            check::ask(question, log, limit)?
        }
        _ => return Err(invalid!("{USAGE}")),
    };
    // A single row without a verdict leaves stdout empty, and the status is that of UNKNOWN.
    let verify = words[0] == "verify";
    need!(!verify || answer != check::UNCOVERED, "This proof {}", verifier::UNCOVERED);
    need!(!verify || answer != "UNKNOWN", "This proof has no answer for these values");
    sys::out(&format!("{answer}\n"))?;
    Ok(match words[0] {
        "verify" => i32::from(answer == "FAIL"),
        "check" => verifier::status(answer.lines().map(verifier::verdict)),
        _ => 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(line: &str) -> Option<i32> {
        tool(&line.split(' ').map(String::from).collect::<Vec<_>>())
    }

    #[test]
    fn other_commands_are_not_ours() {
        assert_eq!(
            (tool(&[]), run("check a b"), run("lean check"), run("--model a lean-check")),
            (None, None, None, None)
        );
    }

    #[test]
    fn wrong_arguments_end_with_two() {
        for line in [
            "lean-check",
            "lean-check inspect",
            "lean-check inspect a b c",
            "lean-check verify a b",
            "lean-check verify a b c 1 2 3 4 5 6 7 8 9",
            "lean-check validate a b c 1",
            "lean-check validate a b",
            "lean-check prepare a b c",
            "lean-check check",
            "lean-check check a b",
            "lean-check --model absent inspect a",
            "lean-check --model a",
            "lean-check inspect /absent",
            "lean-check verify /absent /absent /absent",
            // An empty file is no text, neither of a model nor of a library.
            "lean-check --model /dev/null verify a b c",
            "lean-check --library /dev/null verify a b c",
            "lean-check --library /absent verify a b c",
        ] {
            assert_eq!(run(line), Some(2), "{line}");
        }
    }

    #[test]
    fn a_rule_has_no_library() {
        let folder = crate::sys::TempDir::new().unwrap();
        let text = folder.path().join("text");
        std::fs::write(&text, "definitions\n").unwrap();
        let text = text.display();
        for line in [
            format!("lean-check --library {text} inspect /dev/null"),
            // One flag for the model, before the libraries.
            format!("lean-check --library {text} --model {text} verify a b c"),
            format!("lean-check --model {text} --model {text} verify a b c"),
        ] {
            assert_eq!(run(&line), Some(2), "{line}");
        }
    }
}
