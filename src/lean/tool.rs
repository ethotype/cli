//! The two programs under the commands of a wallet and an author, for tests and tools that call them directly.
use super::{
    Limit, Log,
    check::{self, Folder, Question},
    export::{self, Own},
    runtime::read_bytes,
};
use crate::{
    composition::Header,
    content::{Codec, valid},
    display,
    error::{Error, Result},
    identity, invalid, limits,
    models::{self, Library, Rule, Text},
    need, proving, sys, verifier,
};
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};

/// Run lean-check or lean-export and return the exit status. None for any other command.
pub fn tool(args: &[String]) -> Option<i32> {
    let (name, args) = args.split_first()?;
    let (status, text) = match name.as_str() {
        "lean-check" => (check(args), ""),
        "lean-export" => (export(args), "Export failed: "),
        _ => return None,
    };
    Some(status.unwrap_or_else(|err| {
        // Without a text, Lean has already printed the reason.
        if !err.text.is_empty() {
            sys::progress(&format!("{text}{err}"));
        }
        2
    }))
}

const CHECK: &str = "Usage: ethotype lean-check [--model TEXT] [--library TEXT]... and one of\n  \
                     inspect RULE [NAME]\n  \
                     verify RULE CONTRACT PROOF [VALUE...]\n  \
                     validate RULE CONTRACT PROOF [PREMISE_RULE...]\n  \
                     prepare RULE CONTRACT PROOF\n  \
                     check FOLDER";
const EXPORT: &str = "Usage: ethotype lean-export [--model SOURCE TEXT] [--library SOURCE TEXT]... and one of\n  \
                      RULE CONTRACT SOURCE OUTPUT [CONTRACT_NUMBER PREMISE_RULE]...\n  \
                      --author SOURCE OUTPUT [INPUT...]\n  \
                      --define SOURCE OUTPUT\n  \
                      --define-library SOURCE OUTPUT [--for RULE]... NAME...\n  \
                      --cut TEXT FOLDER [BASE_CID]";

fn read(path: impl AsRef<Path>, limit: usize) -> Result<Vec<u8>> {
    let path = path.as_ref();
    sys::read_limited(path, limit)?
        .ok_or_else(|| invalid!("{} too large", path.file_name().unwrap_or_default().to_string_lossy()))
}

fn text(path: impl AsRef<Path>) -> Result<Text> {
    Text::cut(&read(path, limits::TEXT)?)
}

/// Take a flag and the paths after it from the front. Lean runs in another folder, so the paths become absolute.
fn take<const N: usize>(args: &mut &[String], flag: &str) -> Result<Option<[PathBuf; N]>> {
    let [first, rest @ ..] = *args else { return Ok(None) };
    if first != flag || rest.len() < N {
        return Ok(None);
    }
    let (paths, rest) = rest.split_at(N);
    *args = rest;
    Ok(paths.iter().map(std::path::absolute).collect::<std::io::Result<Vec<_>>>()?.try_into().ok())
}

/// The model in the text of a file, and the libraries on it in others, from the lowest one upwards. Without --model it
/// is the one without parts. They are cut and named as a wallet finds them in their blocks. `at` is the place of
/// the text among the paths of a flag.
type Layers<const N: usize> = (Option<[PathBuf; N]>, Arc<Text>, Vec<([PathBuf; N], Arc<Library>)>);

fn layers<const N: usize>(args: &mut &[String]) -> Result<Layers<N>> {
    let named = take::<N>(args, "--model")?;
    let model = Arc::new(named.as_ref().map_or_else(|| Ok(Text::default()), |paths| text(&paths[N - 1]))?);
    let (mut below, mut libraries) = (identity::model_cid(&model), vec![]);
    while let Some(paths) = take::<N>(args, "--library")? {
        need!(libraries.len() < limits::LIBRARIES, "A proof names at most {} libraries", limits::LIBRARIES);
        let library = Library::new(&below, text(&paths[N - 1])?)?;
        below = identity::library_cid(&library);
        libraries.push((paths, Arc::new(library)));
    }
    Ok((named, model, libraries))
}

fn check(mut args: &[String]) -> Result<i32> {
    let (_, model, libraries) = layers::<1>(&mut args)?;
    let libraries: Vec<_> = libraries.into_iter().map(|(_, library)| library).collect();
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
        ["inspect", path, ref name @ ..] if name.len() <= 1 => {
            need!(libraries.is_empty(), "A rule never names a library");
            let question = Question::Inspect { rule: &rule(path)?, name: name.first().copied() };
            display::quoted(&check::ask(question, log, limit)?)
        }
        ["verify", path, code, proof, ref values @ ..] if values.len() <= limits::INPUTS => {
            let folder = single([path, code, proof], values)?;
            check::ask(folder.question("check", &model, &libraries)?, log, limit)?
        }
        ["validate", path, code, proof, ref premises @ ..] if premises.len() <= limits::PREMISES => {
            let folder = single([path, code, proof], &[])?;
            let named = Header::read(&read(proof, limits::PROOF)?, &read_bytes(Path::new(code))?)?.premises.len();
            need!(
                premises.len() == named,
                "This proof has {named} premises. Name the rule of each one, in their order"
            );
            for (at, premise) in premises.iter().enumerate() {
                folder.premise(at, &rule(premise)?)?;
            }
            check::ask(folder.question("validate", &model, &libraries)?, log, limit)?
        }
        ["prepare", path, code, proof] => {
            let folder = single([path, code, proof], &[])?;
            check::ask(folder.question("prepare", &model, &libraries)?, log, limit)?
        }
        ["check", folder] => {
            let folder = std::path::absolute(folder)?;
            let question = Question::Folder { action: "check", folder: &folder, model: &model, libraries: &libraries };
            check::ask(question, log, limit)?
        }
        _ => return Err(invalid!("{CHECK}")),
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

fn export(mut args: &[String]) -> Result<i32> {
    let (named, model, libraries) = layers::<2>(&mut args)?;
    let named = named.map(|[source, _]| source);
    let libraries: Vec<_> = libraries.into_iter().map(|([source, _], library)| (source, library)).collect();
    let own = Own { source: named.as_deref(), model: model.clone(), libraries: &libraries };
    let alone = own.source.is_none() && libraries.is_empty();
    let rule = |path: &str| Ok::<_, Error>(Rule::new(read(path, limits::RULE)?, model.clone()));
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let (log, limit) = (&mut Log::Live, Limit::none());
    let (output, data, answer) = match words[..] {
        ["--define", source, output] if alone => {
            fresh(output)?;
            (output, export::define(Path::new(source), log, limit)?, None)
        }
        ["--define-library", source, output, ..] => {
            fresh(output)?;
            // The rules that the library is for. It has the types that they bring under the names of their shapes.
            let (mut rules, mut rest) = (vec![], &args[3..]);
            while let Some([path]) = take(&mut rest, "--for")? {
                rules.push(Rule::new(read(path, limits::RULE)?, model.clone()));
            }
            let roots: Vec<&str> = rest.iter().map(String::as_str).collect();
            need!(!roots.is_empty() && !roots[0].starts_with("--"), "{EXPORT}");
            (output, export::define_library(&own, Path::new(source), &roots, &rules, log, limit)?, None)
        }
        ["--cut", text, folder, ref base @ ..] if alone && base.len() <= 1 => {
            return cut(Path::new(text), Path::new(folder), base.first().copied());
        }
        ["--author", source, output, ..] if libraries.is_empty() => {
            fresh(output)?;
            fresh(&format!("{output}.names"))?;
            let found = export::author(Path::new(source), &args[3..], &own, log, limit)?;
            if let Some(names) = found.names {
                // What the author called the types that the rule brings. The rule and its CID do not cover this.
                sys::create_new(Path::new(&format!("{output}.names")), &names)?;
            }
            if !found.rule.model().parts().is_empty() {
                // The rule uses the author's model.
                sys::create_new(Path::new(&format!("{output}.model")), b"")?;
            }
            (output, found.rule.to_vec(), Some(found.text))
        }
        [path, code, source, output, ref premises @ ..]
            if !path.starts_with("--") && premises.len().is_multiple_of(2) =>
        {
            fresh(output)?;
            let premise = |pair: &[&str]| {
                let contract =
                    pair[0].parse().map_err(|_| invalid!("Expected the number of a contract, not {}", pair[0]))?;
                Ok::<_, Error>((contract, rule(pair[1])?))
            };
            let premises = premises.chunks(2).map(premise).collect::<Result<Vec<_>>>()?;
            let code = read_bytes(Path::new(code))?;
            let (table, claim) = export::proof(&rule(path)?, &code, Path::new(source), &premises, &own, log, limit)?;
            if let Some(text) = proving::answers(&claim) {
                sys::progress(text);
            }
            (output, table, Some(claim))
        }
        _ => return Err(invalid!("{EXPORT}")),
    };
    sys::create_new(Path::new(output), &data)?;
    if let Some(answer) = answer {
        sys::out(&format!("{answer}\n"))?;
    }
    Ok(0)
}

/// Cut a text into the blocks of a model, or with base into those of a library on the model or library with this CID. The
/// new folder gets the parts and the list of their links, under the names that a saved copy has for them.
fn cut(source: &Path, folder: &Path, base: Option<&str>) -> Result<i32> {
    let text = text(source)?;
    let (list, listed) = match base {
        Some(base) => {
            need!(valid(base, Codec::Dag), "Expected the CID of the model or library that this library rests on");
            (LIBRARY, identity::library(&Library::new(base, text.clone())?))
        }
        None => (crate::bundle::MODEL, identity::model(&text)),
    };
    std::fs::create_dir(folder).map_err(|err| Error::file(folder, err))?;
    for (at, block) in text.blocks().iter().enumerate() {
        sys::create_new(&folder.join(models::file(at)), block)?;
    }
    sys::create_new(&folder.join(list), &listed)?;
    sys::out(&format!("{}\n", crate::content::cid(&listed, Codec::Dag)))?;
    Ok(0)
}

/// The list of links of a library, beside its parts.
const LIBRARY: &str = "library.cbor";

/// Fail before the work of a minute. create_new() decides in the end.
fn fresh(output: &str) -> Result {
    need!(!sys::present(Path::new(output)), "Refusing to overwrite {output}");
    Ok(())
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
            "lean-check prepare a b",
            "lean-check prepare a b c d",
            "lean-check check",
            "lean-check check a b",
            "lean-check --model absent inspect a",
            "lean-check --model a",
            "lean-check inspect /absent",
            "lean-check verify /absent /absent /absent",
            "lean-export",
            "lean-export a b c",
            "lean-export a b c d 0",
            "lean-export --define a",
            "lean-export --author a",
            "lean-export --define /absent /dev/null",
            "lean-export --surprise b c d",
            // An empty file is no text, neither of a model nor of a library.
            "lean-check --model /dev/null verify a b c",
            "lean-check --library /dev/null verify a b c",
            "lean-check --library /absent verify a b c",
            "lean-export --model a /dev/null --define-library a b Root",
            "lean-export --library a /dev/null a b c d",
            "lean-export --define-library a b",
            "lean-export --define-library a b --for c",
            // Only a library is for the proofs of a rule.
            "lean-export --for /dev/null --author a b",
            "lean-export --define-library a b --for /absent Root",
            "lean-export --cut a b not-a-cid",
            "lean-export --cut /absent c bafyreidatr7kwzwkvuopryeylioar2ww45g3tsb3f2optln2caix7fuuiu",
            "lean-export --cut /dev/null c bafyreidatr7kwzwkvuopryeylioar2ww45g3tsb3f2optln2caix7fuuiu",
            "lean-export --cut /dev/null c",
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
            format!("lean-export --library a {text} --author a b"),
            format!("lean-export --library a {text} --define a b"),
            format!("lean-export --library a {text} --cut {text} b"),
            // One flag for the model, before the libraries.
            format!("lean-check --library {text} --model {text} verify a b c"),
            format!("lean-check --model {text} --model {text} verify a b c"),
        ] {
            assert_eq!(run(&line), Some(2), "{line}");
        }
    }
}
