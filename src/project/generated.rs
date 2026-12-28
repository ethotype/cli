//! The Lean files that Ethotype writes into a project: published rules and contracts under names that a theorem can
//! use. A file of the project gets one by importing it, and what nobody imports is not written.
use super::{
    form::{self, Entry, Form, camel},
    modules::{GENERATED, closure, file, generated},
};
use crate::{
    error::{Error, Result},
    inputs, invalid, lean_source, limits,
    models::Rule,
    need, sys,
};
use std::{
    fmt::Write,
    fs,
    path::{Path, PathBuf},
};

/// The first line of every such file. Only a file that starts with it is ever replaced.
const MARK: &str = "/- Written by ethotype from ethotype.toml. The next ethotype build replaces it.";

/// The module that reads the tables. No label and no contract becomes a name that ends in `_`, so a rule can be called
/// table, also where a file system does not tell upper from lower case.
const TABLE: &str = "Table_";

/// What a module below `Ethotype` is.
#[derive(Debug, PartialEq, Eq)]
pub enum Kind<'a> {
    /// The one that reads the tables.
    Table,
    /// The label of a published rule.
    Rule(&'a str),
    /// The name of a contract.
    Contract(&'a str),
}

/// What such a module of this project has.
pub fn kind<'a>(form: &'a Form, module: &str) -> Result<Kind<'a>> {
    let name = module.split_once('.').map_or("", |(_, name)| name);
    if name == TABLE {
        return Ok(Kind::Table);
    }
    let published = form.rules.iter().filter(|(_, entry)| matches!(entry, Entry::Cid(_))).map(|(label, _)| label);
    let names: Vec<_> = published.chain(form.contracts.keys()).collect();
    // On a file system that does not tell upper from lower case, one of these files would replace the other one.
    if let [one, other, ..] =
        names.iter().filter(|known| camel(known).eq_ignore_ascii_case(name)).collect::<Vec<_>>()[..]
    {
        return Err(invalid!("{one} and {other} would have the same file for Lean on some computers. Rename one"));
    }
    if let Some((label, entry)) = form.rules.iter().find(|(label, _)| camel(label) == name) {
        return match entry {
            Entry::Cid(_) => Ok(Kind::Rule(label)),
            Entry::Lean { file, .. } => Err(invalid!(
                "{module} would be the published rule {label}, and {label} is a rule of this project. Import {}",
                form::module(file).unwrap_or_default()
            )),
        };
    }
    if let Some((name, _)) = form.contracts.iter().find(|(known, _)| camel(known) == name) {
        return Ok(Kind::Contract(name));
    }
    let names: Vec<_> = names.into_iter().map(|name| format!("{GENERATED}.{}", camel(name))).collect();
    Err(invalid!(
        "A file imports {module}, and ethotype.toml has no published rule and no contract of that name. It has {}",
        if names.is_empty() { "none at all".into() } else { names.join(", ") }
    ))
}

/// The modules below `Ethotype` among these and those that their files import.
pub fn wanted(here: &Path, roots: &[PathBuf], modules: &[String]) -> Result<Vec<String>> {
    Ok(closure(here, roots, modules)?.1.into_iter().filter(|module| generated(module)).collect())
}

/// Text inside a comment of Lean.
fn comment(text: &str) -> String {
    text.replace("-/", "- /").replace("/-", "/ -")
}

/// The file for a published rule. `imports` are the modules of its model. With the names of its publisher, which have to
/// fit it, theorems can use those too.
pub fn rule(label: &str, cid: &str, rule: &Rule, given: Option<&[u8]>, imports: &[String]) -> Result<String> {
    let table = String::from_utf8_lossy(given.unwrap_or(rule));
    let rows = table.split_once('\n').map_or("", |(_, rows)| rows);
    let word = if given.is_some() { "named%" } else { "published%" };
    let names = inputs::names(rule)?;
    let (codes, values) = inputs::split(&names);
    let mut text = format!("{MARK}\n   It has the published rule {label}, {cid} -/\nimport {GENERATED}.{TABLE}\n");
    for module in imports {
        let _ = writeln!(text, "import {module}");
    }
    let taken = if names.is_empty() { String::new() } else { format!(", with the inputs {}", names.join(", ")) };
    let _ = write!(
        text,
        "\nset_option maxRecDepth {} in\n/-- The published rule {label} for a contract{}. ethotype show {label} prints it. -/\n\
         def {} : ByteArray → {}{}Prop := {word} \"\n{rows}\"\n",
        limits::DEPTH,
        comment(&taken),
        camel(label),
        "ByteArray → ".repeat(codes.len()),
        "Nat → ".repeat(values.len()),
    );
    // A row has no character that a string of Lean writes in another way.
    need!(!rows.contains(['"', '\\', '{', '}']), "The rule {label} has a name that Lean cannot read back");
    Ok(text)
}

/// The file for a contract.
pub fn contract(name: &str, file: &str, code: &[u8]) -> String {
    format!(
        "{MARK}\n   It has the contract {name}, the bytes in {} -/\nimport {GENERATED}.{TABLE}\n\n\
         set_option maxRecDepth {} in\n/-- The bytecode of {name}. -/\n\
         noncomputable def {}.code : ByteArray := contract% \"{}\"\n",
        comment(file),
        limits::DEPTH,
        camel(name),
        crate::content::hex(code)
    )
}

/// Write one of these files, if it is not there already.
pub fn write(here: &Path, module: &str, text: &str) -> Result {
    let folder = here.join(GENERATED);
    need!(!folder.is_symlink(), "Refusing to write into {GENERATED}, which is a link");
    fs::create_dir_all(&folder).map_err(|err| Error::file(&folder, err))?;
    // Every build can write these files again, so no version control needs them.
    let ignore = folder.join(".gitignore");
    if !sys::present(&ignore) {
        sys::create_new(&ignore, b"*\n")?;
    }
    let name = file(module);
    let path = here.join(&name);
    if sys::present(&path) {
        let known = if sys::regular(&path) { fs::read(&path).map_err(|err| Error::file(&path, err))? } else { vec![] };
        // Lake builds a file again that has a new date.
        if known == text.as_bytes() {
            return Ok(());
        }
        need!(
            known.starts_with(MARK.as_bytes()),
            "Refusing to overwrite {name}, which ethotype did not write. The folder {GENERATED} is for its files"
        );
    }
    let work = sys::TempDir::within(&folder, "tmp")?;
    let staged = work.path().join("file");
    fs::write(&staged, text)?;
    fs::rename(&staged, &path).map_err(|err| Error::file(path, err))
}

/// Write the module that reads the tables.
pub fn table(here: &Path) -> Result {
    let text = format!("{MARK} -/\n{}", String::from_utf8_lossy(lean_source!("Table.lean")));
    write(here, &format!("{GENERATED}.{TABLE}"), &text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        sys::TempDir,
    };

    fn project() -> (TempDir, Form) {
        let folder = TempDir::new().unwrap();
        for (name, text) in [
            ("Own.lean", ""),
            ("token.hex", "00"),
            ("Proof.lean", "import Own\nimport Ethotype.Token\nimport Ethotype.Far"),
        ] {
            fs::write(folder.path().join(name), text).unwrap();
        }
        let text = format!(
            "[properties]\nown = \"Own.lean\"\nfar = \"{}\"\n[contracts.token]\ncode = \"token.hex\"\n",
            cid(b"rule", Codec::Dag)
        );
        let form = Form::parse(folder.path(), &text).unwrap();
        (folder, form)
    }

    #[test]
    fn what_a_file_can_import() {
        let (folder, form) = project();
        assert_eq!(kind(&form, "Ethotype.Far").unwrap(), Kind::Rule("far"));
        assert_eq!(kind(&form, "Ethotype.Token").unwrap(), Kind::Contract("token"));
        assert_eq!(kind(&form, "Ethotype.Table_").unwrap(), Kind::Table);
        assert!(kind(&form, "Ethotype.Table").is_err());
        assert!(kind(&form, "Ethotype.Own").unwrap_err().text.ends_with("Import Own"));
        let err = kind(&form, "Ethotype.Tokn").unwrap_err();
        assert!(err.text.ends_with("It has Ethotype.Far, Ethotype.Token"), "{err}");
        let same = "[contracts.fa-r]\ncode = \"token.hex\"\n[properties]\nfar = \"";
        let same = Form::parse(folder.path(), &format!("{same}{}\"\n", cid(b"rule", Codec::Dag))).unwrap();
        let err = kind(&same, "Ethotype.Far").unwrap_err();
        assert!(err.text.starts_with("far and fa-r would have the same file for Lean on some computers"), "{err}");
        let find = || wanted(folder.path(), &[], &["Proof".into(), "Ethotype.Token".into()]).unwrap();
        assert_eq!(find(), ["Ethotype.Far", "Ethotype.Token"]);
        // The same once they are there.
        table(folder.path()).unwrap();
        write(folder.path(), "Ethotype.Token", &contract("token", "token.hex", &[0])).unwrap();
        assert_eq!(find(), ["Ethotype.Far", "Ethotype.Token"]);
    }

    #[test]
    fn a_rule_by_its_rows() {
        let term = "ethotype-rule-v1 code:1 wallet:a\nc ByteArray\nc True\nl 0 1\n";
        let text = rule("far-away", "bafy", &Rule::plain(term), None, &["A".into(), "b.C".into()]).unwrap();
        assert!(text.starts_with(MARK) && text.contains("\nimport Ethotype.Table_\nimport A\nimport b.C\n"));
        assert!(text.contains("with the inputs code:1, wallet:a."));
        let def = "def FarAway : ByteArray → ByteArray → Nat → Prop := published% \"\nc ByteArray\nc True\nl 0 1\n\"\n";
        assert!(text.ends_with(def), "{text}");
        for bad in ["ethotype-rule-v1\nc A\"\n", "ethotype-rule-v1\nc A{x}\n", "ethotype-rule-v1\nc \\n\n"] {
            assert!(rule("x", "bafy", &Rule::plain(bad), None, &[]).is_err());
        }
        // With names, those are what Lean reads.
        let given = b"ethotype-names-v1\nc ByteArray\nc True\nl runtime 0 1\n";
        let text = rule("far-away", "bafy", &Rule::plain(term), Some(given), &[]).unwrap();
        assert!(text.ends_with("Prop := named% \"\nc ByteArray\nc True\nl runtime 0 1\n\"\n"), "{text}");
    }

    #[test]
    fn only_our_own_files_are_replaced() {
        let (folder, _) = project();
        let here = folder.path();
        let path = here.join("Ethotype/Token.lean");
        let [first, second] = [0, 1].map(|byte| contract("token", "token.hex", &[byte]));
        write(here, "Ethotype.Token", &first).unwrap();
        let time = fs::metadata(&path).unwrap().modified().unwrap();
        write(here, "Ethotype.Token", &first).unwrap();
        assert_eq!(fs::metadata(&path).unwrap().modified().unwrap(), time);
        write(here, "Ethotype.Token", &second).unwrap();
        assert_eq!(fs::read_to_string(&path).unwrap(), second);
        assert_eq!(fs::read_dir(here.join("Ethotype")).unwrap().count(), 2);
        assert_eq!(fs::read_to_string(here.join("Ethotype/.gitignore")).unwrap(), "*\n");
        fs::write(&path, "-- mine").unwrap();
        assert!(
            write(here, "Ethotype.Token", &first)
                .unwrap_err()
                .text
                .contains("Refusing to overwrite Ethotype/Token.lean")
        );
        fs::remove_file(&path).unwrap();
        std::os::unix::fs::symlink("absent", &path).unwrap();
        assert!(write(here, "Ethotype.Token", &first).is_err());
    }
}
