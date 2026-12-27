//! ethotype.toml in the project of an author: what the rules rest on, the rules, and the contracts with their proofs.
use crate::{
    catalog,
    content::{Codec, slug, valid},
    error::Result,
    inputs, invalid, need, sys,
};
use std::{
    collections::BTreeMap,
    ffi::OsStr,
    fs,
    path::{Component, Path, PathBuf},
};

/// What a model or a library of the project is.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum Source {
    #[default]
    None,
    /// A published one.
    Cid(String),
    /// Lean modules and folders of them, as the file lists them.
    Lean(Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Entry {
    /// A rule of this project: its Lean file, which defines a rule of the same name, and its inputs.
    Lean { file: String, inputs: Vec<String> },
    /// A published rule.
    Cid(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
    /// The file with its bytecode.
    pub code: String,
    /// Lean files with theorems about it, each with the name of the theorem to publish if the file has several.
    pub proofs: Vec<(String, Option<String>)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Form {
    pub model: Source,
    pub library: Source,
    pub rules: BTreeMap<String, Entry>,
    /// The CIDs of the names that somebody has published for the definitions in one of these rules.
    pub names: BTreeMap<String, String>,
    pub contracts: BTreeMap<String, Contract>,
}

/// A word that Lean and every file system read as the same name.
fn word(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic()) && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// The module that a Lean file of the project is, or None if no other file can import it.
pub fn module(file: &str) -> Option<String> {
    let parts: Vec<_> = file.strip_suffix(".lean")?.split('/').collect();
    parts.iter().all(|part| word(part)).then(|| parts.join("."))
}

/// Whether this is the name of a module.
pub fn named(module: &str) -> bool {
    let part = |text: &str| !text.is_empty() && !text.contains(['/', '\\', '"']) && !text.contains(char::is_whitespace);
    module.split('.').all(part)
}

/// size-limit becomes SizeLimit. Labels and names of contracts are such words, so two of them never become one.
pub fn camel(label: &str) -> String {
    let words = label.split('-').map(|part| part[..1].to_uppercase() + &part[1..]);
    // A digit has no capital letter. So the words of v-1 and v1 need something between them.
    words
        .reduce(
            |all, next| if next.starts_with(|c: char| c.is_ascii_digit()) { all + "_" + &next } else { all + &next },
        )
        .unwrap_or_default()
}

/// Whether a contract or a published rule can have this name. Ethotype.Table is a file of ours.
pub fn free(name: &str) -> bool {
    name != "table"
}

/// A regular file of the project, by a path that stays inside it and follows no link.
pub fn file<'a>(here: &Path, name: Option<&'a str>, purpose: &str, example: &str) -> Result<&'a str> {
    let name = name.ok_or_else(|| invalid!("{purpose} must name a file of this project, such as {example}"))?;
    let plain = !name.is_empty()
        && !name.contains("//")
        && Path::new(name).components().all(|part| matches!(part, Component::Normal(_)));
    let ending = Path::new(name).extension() == Path::new(example).extension();
    need!(plain && ending, "{purpose} must name a file of this project, such as {example}");
    let mut path = PathBuf::from(here);
    for part in Path::new(name).components() {
        path.push(part);
        need!(!path.is_symlink(), "{purpose} names {name}, which is behind a link. Use the file itself");
    }
    need!(sys::regular(&here.join(name)), "There is no file {name} in this project, which {purpose} names");
    Ok(name)
}

fn lean<'a>(here: &Path, name: Option<&'a str>, purpose: &str) -> Result<&'a str> {
    let name = file(here, name, purpose, "SizeLimit.lean")?;
    need!(
        module(name).is_some(),
        "{purpose} names {name}. Lean can only import a file whose name and folders have letters, digits and _, and \
         start with a letter"
    );
    Ok(name)
}

impl Form {
    pub fn read(here: &Path) -> Result<Self> {
        Self::parse(here, &catalog::read_text(&here.join(catalog::FILE))?)
    }

    pub fn parse(here: &Path, text: &str) -> Result<Self> {
        let whole = catalog::document(text)?;
        let rules = whole["properties"].as_table().into_iter().flatten();
        let mut form = Self {
            model: source(whole.get("model"), "model")?,
            library: source(whole.get("library"), "library")?,
            rules: rules
                .map(|(label, value)| Ok((label.clone(), entry(here, label, value)?)))
                .collect::<Result<_>>()?,
            names: whole["properties"]
                .as_table()
                .into_iter()
                .flatten()
                .filter_map(|(label, value)| Some((label.clone(), catalog::names(value)?)))
                .collect(),
            contracts: BTreeMap::new(),
        };
        if let Some((label, _)) = form.names.iter().find(|(_, names)| !valid(names, Codec::Raw)) {
            return Err(invalid!("The names of {label} must be a CID from ethotype build"));
        }
        let wrong = || invalid!("Expected a table [contracts.NAME] with code and proofs for each contract");
        let contracts = whole.get("contracts").map(|value| value.as_table().ok_or_else(wrong)).transpose()?;
        need!(
            form.rules.iter().all(|(label, entry)| free(label) || !matches!(entry, Entry::Cid(_))),
            "No Lean file can import a published rule under the name table. Give it another one in ethotype.toml"
        );
        for (name, value) in contracts.into_iter().flatten() {
            need!(
                slug(name) && name.len() <= 63 && free(name),
                "Invalid contract name {name}. Use lowercase names like my-token"
            );
            need!(
                !form.rules.contains_key(name),
                "{name} is the name of a rule and of a contract. Lean files import both by name, so rename one"
            );
            form.contracts.insert(name.clone(), contract(here, name, value.as_table().ok_or_else(wrong)?)?);
        }
        Ok(form)
    }

    /// Whether there is anything in this project for Lean.
    pub fn authored(&self) -> bool {
        !self.contracts.is_empty() || self.rules.values().any(|entry| matches!(entry, Entry::Lean { .. }))
    }
}

fn source(value: Option<&toml::Value>, key: &str) -> Result<Source> {
    let form = || {
        invalid!(
            "{key} must be the CID of a published {key}, or a list of Lean modules and folders of this project, such \
             as {key} = [\"Opcodes\"]"
        )
    };
    match value {
        None => Ok(Source::None),
        Some(toml::Value::String(cid)) if valid(cid, Codec::Dag) => Ok(Source::Cid(cid.clone())),
        Some(toml::Value::String(name)) => match name.strip_suffix(".lean") {
            Some(stem) => Err(invalid!("{key} is a list of modules. Write {key} = [\"{}\"]", stem.replace('/', "."))),
            None => Err(form()),
        },
        Some(toml::Value::Array(items)) if !items.is_empty() => {
            let items = items.iter().map(|item| {
                let item = item.as_str().ok_or_else(form)?;
                need!(
                    !item.ends_with(".lean"),
                    "{key} is a list of modules. Write {} for {item}",
                    item.trim_end_matches(".lean").replace('/', ".")
                );
                Ok(item.trim_end_matches('/').to_string())
            });
            Ok(Source::Lean(items.collect::<Result<_>>()?))
        }
        Some(_) => Err(form()),
    }
}

fn entry(here: &Path, label: &str, value: &toml::Value) -> Result<Entry> {
    let texts = |key: &String| catalog::TEXT.iter().any(|(name, _)| name == key);
    let (name, names) = match value {
        toml::Value::Table(spec) if spec.contains_key("cid") => {
            need!(
                spec.keys().all(|key| catalog::published_key(key)),
                "Expected cid, and optionally {} for {label}",
                catalog::EXTRA
            );
            spec.get("source").map(|source| catalog::source(label, source)).transpose()?;
            let cid = spec["cid"].as_str().filter(|cid| valid(cid, Codec::Dag));
            return Ok(Entry::Cid(cid.ok_or_else(|| invalid!("Invalid property CID for {label}"))?.into()));
        }
        toml::Value::Table(spec) => {
            need!(
                spec.contains_key("file") && spec.keys().all(|key| key == "file" || key == "inputs" || texts(key)),
                "{label} needs file, and optionally inputs, summary, fail and details"
            );
            (spec["file"].as_str(), spec.get("inputs").map_or(Ok(vec![]), strings)?)
        }
        other => (other.as_str(), vec![]),
    };
    if let Some(cid) = name.filter(|name| valid(name, Codec::Dag)) {
        return Ok(Entry::Cid(cid.into()));
    }
    inputs::header(&names)?;
    Ok(Entry::Lean { file: lean(here, name, label)?.into(), inputs: names })
}

fn strings(value: &toml::Value) -> Result<Vec<String>> {
    let items = value.as_array().ok_or_else(|| invalid!("Expected a list of at most eight input sources"))?;
    items
        .iter()
        .map(|item| item.as_str().map(String::from).ok_or_else(|| invalid!("Expected a string input source")))
        .collect()
}

fn contract(here: &Path, name: &str, spec: &toml::Table) -> Result<Contract> {
    need!(
        spec.contains_key("code") && spec.keys().all(|key| key == "code" || key == "proofs"),
        "[contracts.{name}] needs code, a file with the bytecode as hex, and takes proofs, a list of Lean files"
    );
    let form = || {
        invalid!(
            "proofs of {name} must be a list of Lean files, each like \"Proof.lean\" or \
             {{ file = \"Proof.lean\", theorem = \"Name\" }}"
        )
    };
    let purpose = format!("proofs of {name}");
    let mut proofs = vec![];
    for item in spec.get("proofs").map_or(Ok(&[][..]), |value| value.as_array().map(Vec::as_slice).ok_or_else(form))? {
        let (path, theorem) = match item {
            toml::Value::String(path) => (Some(path.as_str()), None),
            toml::Value::Table(item) if item.keys().all(|key| key == "file" || key == "theorem") => {
                let theorem = item.get("theorem").map(|value| value.as_str().filter(|name| named(name)));
                (item.get("file").and_then(toml::Value::as_str), theorem.map(|name| name.ok_or_else(form)).transpose()?)
            }
            _ => return Err(form()),
        };
        let proof = (lean(here, path, &purpose)?.to_string(), theorem.map(String::from));
        need!(!proofs.contains(&proof), "proofs of {name} lists {} twice", proof.0);
        proofs.push(proof);
    }
    Ok(Contract { code: file(here, spec["code"].as_str(), &format!("code of {name}"), "token.hex")?.into(), proofs })
}

/// The modules that such a list names, in the order of their names. An entry that is a folder of the project stands
/// for every Lean file below it, and for the file beside it that has its name.
pub fn modules(here: &Path, items: &[String], key: &str) -> Result<Vec<String>> {
    let mut found = vec![];
    for item in items {
        let folder = here.join(item);
        let inside = Path::new(item).components().all(|part| matches!(part, Component::Normal(_)));
        if inside && folder.is_dir() {
            let before = found.len();
            walk(&folder, item, &mut found)?;
            let beside = format!("{item}.lean");
            found.extend(module(&beside).filter(|_| sys::regular(&here.join(&beside))));
            need!(found.len() > before, "{key} lists the folder {item}, which has no Lean file");
        } else {
            need!(named(item), "{key} lists {item}, which is neither a folder of this project nor a module");
            found.push(item.clone());
        }
    }
    found.sort();
    found.dedup();
    Ok(found)
}

fn walk(folder: &Path, name: &str, found: &mut Vec<String>) -> Result {
    for entry in fs::read_dir(folder).map_err(|err| crate::error::Error::file(folder, err))? {
        let entry = entry?;
        let path = entry.path();
        let inner = format!("{name}/{}", entry.file_name().to_string_lossy());
        if entry.file_type()?.is_dir() {
            walk(&path, &inner, found)?;
        } else if path.extension() == Some(OsStr::new("lean")) {
            found.push(module(&inner).ok_or_else(|| invalid!("Lean cannot import {inner} by that name"))?);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::cid, sys::TempDir};
    use std::os::unix::fs::symlink;

    fn folder() -> TempDir {
        let folder = TempDir::new().unwrap();
        let here = folder.path();
        fs::create_dir_all(here.join("kit/deep")).unwrap();
        fs::create_dir(here.join("empty")).unwrap();
        for name in ["A.lean", "a-b.lean", "1.lean", "kit/B.lean", "kit/deep/C.lean", "kit/note.txt", "token.hex"] {
            fs::write(here.join(name), "").unwrap();
        }
        symlink("A.lean", here.join("Link.lean")).unwrap();
        symlink("kit", here.join("other")).unwrap();
        folder
    }

    fn parse(here: &Path, text: &str) -> Result<Form> {
        Form::parse(here, text)
    }

    #[test]
    fn a_source_is_a_domain_or_a_root() {
        let (folder, rule) = (folder(), cid(b"rule", Codec::Dag));
        let (root, other) = (format!("\"{}\"", cid(b"root", Codec::Raw)), format!("\"{rule}\""));
        for (source, good) in [("\"x.org\"", true), (&*root, true), ("\"x\"", false), (&*other, false), ("5", false)] {
            let text = format!("[properties]\nfar = {{ cid = \"{rule}\", source = {source} }}\n");
            assert_eq!(parse(folder.path(), &text).is_ok(), good, "{source}");
        }
    }

    #[test]
    fn a_whole_project() {
        let folder = folder();
        let (rule, model) = (cid(b"rule", Codec::Dag), cid(b"model", Codec::Dag));
        let text = format!(
            "indexes = []\nmodel = \"{model}\"\nlibrary = [\"kit\", \"Far.Away\"]\n[properties]\n\
             one = \"A.lean\"\ntwo = {{ file = \"kit/B.lean\", inputs = [\"wallet:a\", \"storage:0\"], summary = \"?\" }}\n\
             far = {{ cid = \"{rule}\", source = \"x.org\" }}\nplain = \"{rule}\"\n\
             [contracts.my-token]\ncode = \"token.hex\"\nproofs = [\"A.lean\", {{ file = \"kit/B.lean\", theorem = \"B.b\" }}]\n\
             [contracts.bare]\ncode = \"token.hex\"\n"
        );
        let form = parse(folder.path(), &text).unwrap();
        assert_eq!(form.model, Source::Cid(model));
        assert_eq!(form.library, Source::Lean(vec!["kit".into(), "Far.Away".into()]));
        assert_eq!(form.rules["far"], Entry::Cid(rule.clone()));
        assert_eq!(form.rules["plain"], Entry::Cid(rule));
        let inputs = vec!["wallet:a".into(), "storage:0".into()];
        assert_eq!(form.rules["two"], Entry::Lean { file: "kit/B.lean".into(), inputs });
        let proofs = vec![("A.lean".into(), None), ("kit/B.lean".into(), Some("B.b".into()))];
        assert_eq!(form.contracts["my-token"], Contract { code: "token.hex".into(), proofs });
        assert!(form.contracts["bare"].proofs.is_empty() && form.authored());
        assert!(!parse(folder.path(), "[properties]\n").is_ok_and(|form| form.authored()));
    }

    #[test]
    fn what_a_project_cannot_say() {
        let folder = folder();
        let here = folder.path();
        let rules = "[properties]\none = \"A.lean\"\n";
        for (text, reason) in [
            ("model = \"Own.lean\"\n", "model is a list of modules. Write model = [\"Own\"]"),
            ("model = [\"kit/B.lean\"]\n", "Write kit.B for kit/B.lean"),
            ("model = 1\n", "model must be the CID of a published model, or a list"),
            ("model = []\n", "model must be"),
            ("library = \"kit\"\n", "library must be"),
            ("library = [1]\n", "library must be"),
        ] {
            let err = parse(here, &format!("{text}{rules}")).unwrap_err();
            assert!(err.text.contains(reason), "{text}: {err}");
        }
        for (text, reason) in [
            ("[contracts]\nx = 1", "Expected a table [contracts.NAME]"),
            ("[contracts.X]\ncode = \"token.hex\"", "Invalid contract name X"),
            ("[contracts.one]\ncode = \"token.hex\"", "one is the name of a rule and of a contract"),
            ("[contracts.x]\nproofs = []", "[contracts.x] needs code"),
            ("[contracts.x]\ncode = \"token.hex\"\nproof = []", "[contracts.x] needs code"),
            ("[contracts.x]\ncode = \"absent.hex\"", "There is no file absent.hex"),
            ("[contracts.x]\ncode = \"A.lean\"", "such as token.hex"),
            ("[contracts.x]\ncode = \"token.hex\"\nproofs = \"A.lean\"", "proofs of x must be a list"),
            (
                "[contracts.x]\ncode = \"token.hex\"\nproofs = [{ file = \"A.lean\", name = \"a\" }]",
                "proofs of x must be a list",
            ),
            (
                "[contracts.x]\ncode = \"token.hex\"\nproofs = [{ file = \"A.lean\", theorem = \"a b\" }]",
                "proofs of x must be a list",
            ),
            ("[contracts.x]\ncode = \"token.hex\"\nproofs = [\"A.lean\", \"A.lean\"]", "lists A.lean twice"),
            ("[contracts.x]\ncode = \"token.hex\"\nproofs = [\"a-b.lean\"]", "Lean can only import"),
        ] {
            let err = parse(here, &format!("{rules}{text}\n")).unwrap_err();
            assert!(err.text.contains(reason), "{text}: {err}");
        }
    }

    #[test]
    fn files_of_rules() {
        let folder = folder();
        let read = |value: &str| parse(folder.path(), &format!("[properties]\nx = {value}\n"));
        for bad in [
            "../A.lean",
            "/etc/passwd",
            "A.txt",
            "Missing.lean",
            "Link.lean",
            "other/B.lean",
            "",
            ".lean",
            "1.lean",
            "a-b.lean",
            "kit//B.lean",
            "./A.lean",
        ] {
            assert!(read(&format!("{bad:?}")).is_err(), "{bad}");
        }
        for (spec, reason) in [
            ("inputs = [\"storage:-1\"]", ""),
            ("inputs = \"wallet:a\"", "Expected a list of at most eight input sources"),
            ("inputs = [1]", "Expected a string input source"),
            ("extra = 1", "x needs file, and optionally inputs, summary, fail and details"),
            ("inputs = [\"wallet:a\", \"wallet:a\"]", "Duplicate input source"),
            ("inputs = [\"rpc:call\"]", "Expected code:SLOT"),
        ] {
            let err = read(&format!("{{ file = \"A.lean\", {spec} }}")).unwrap_err();
            assert!(err.text.contains(reason), "{err}");
        }
        assert!(read("1").is_err() && read("{ summary = \"a\" }").is_err());
        assert!(read("{ cid = \"no\" }").is_err() && read("\"bafy\"").is_err());
    }

    #[test]
    fn lists_of_modules() {
        let folder = folder();
        let list = |items: &[&str]| {
            let items: Vec<_> = items.iter().map(|item| item.to_string()).collect();
            modules(folder.path(), &items, "library")
        };
        assert_eq!(list(&["kit", "A", "kit.B", "Far.Away"]).unwrap(), ["A", "Far.Away", "kit.B", "kit.deep.C"]);
        assert!(list(&["empty"]).unwrap_err().text.contains("no Lean file"));
        for bad in ["../x", "a b", "", "a..b", "/etc"] {
            assert!(list(&[bad]).is_err(), "{bad}");
        }
        // The file beside a folder often imports everything in it, and can have more.
        fs::write(folder.path().join("kit.lean"), "").unwrap();
        fs::write(folder.path().join("empty.lean"), "").unwrap();
        assert_eq!(list(&["kit"]).unwrap(), ["kit", "kit.B", "kit.deep.C"]);
        assert_eq!(list(&["empty"]).unwrap(), ["empty"]);
        // Another file cannot import a-b.lean by its name.
        fs::write(folder.path().join("kit/a-b.lean"), "").unwrap();
        assert!(list(&["kit"]).unwrap_err().text.contains("kit/a-b.lean"));
    }

    #[test]
    fn names_for_lean() {
        for (label, name) in
            [("size-limit", "SizeLimit"), ("a", "A"), ("v1", "V1"), ("v-1", "V_1"), ("a-1b-c", "A_1bC")]
        {
            assert_eq!(camel(label), name);
        }
        assert_eq!(module("rules/A.lean").as_deref(), Some("rules.A"));
        for bad in ["A", "a-b.lean", "SizeLimit.proof.lean", "1/A.lean", "/A.lean", ""] {
            assert_eq!(module(bad), None, "{bad}");
        }
    }
}
