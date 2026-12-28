//! The first theorem about a contract, and the lines of ethotype.toml that go with it.
use super::form::{Entry, Form, camel};
use crate::{
    catalog,
    content::slug,
    error::{Error, Result},
    inputs, invalid,
    models::Rule,
    need, sys,
};
use std::{fmt::Write, fs, path::Path};

/// A first theorem, which lets Lean compute the answer. The contract is a list with a term for each byte. The proof
/// leaves it folded, so that only the kernel walks through it.
pub struct Starter<'a> {
    /// The module with the rule, and the name of its definition.
    pub module: &'a str,
    pub rule: &'a str,
    /// The names of the contract and the rule in ethotype.toml.
    pub contract: &'a str,
    pub label: &'a str,
    /// The values that the rule takes.
    pub values: Vec<String>,
}

impl<'a> Starter<'a> {
    pub fn new(label: &'a str, rule: &Rule, module: &'a str, contract: &'a str) -> Result<Self> {
        let (codes, values) = inputs::split(&inputs::names(rule)?);
        need!(
            codes.is_empty(),
            "The rule {label} speaks about {} contracts, and only you know what your proof needs of the others. Write \
             the theorem into a Lean file and add it to the proofs of [contracts.{contract}]",
            codes.len() + 1
        );
        Ok(Self { module, rule: module.rsplit('.').next().unwrap_or(module), contract, label, values })
    }

    /// The file. ContractSizeLimit.lean is for the rule size-limit and contract.hex.
    pub fn file(&self) -> String {
        format!("{}{}.lean", camel(self.contract), camel(self.label))
    }

    /// The theorem that the rule holds, or that it does not.
    pub fn text(&self, holds: bool) -> String {
        let Self { module, rule, contract, label, values } = self;
        let (code, theorem) = (format!("{}.code", camel(contract)), format!("{}.{}", camel(contract), snake(label)));
        let mut text = format!("import {module}\nimport Ethotype.{}\n\n", camel(contract));
        if values.is_empty() {
            let _ = write!(
                text,
                "-- Lean computes the answer. Replace the last line if a rule needs more than that.\n\
                 -- To prove that the rule does not hold, put ¬ before {rule}.\n\
                 -- As long as you leave this file as it is, ethotype prove tries both.\n\
                 theorem {theorem} : {}{rule} {code} := by\n  unfold {rule}\n  decide +kernel\n",
                if holds { "" } else { "¬ " }
            );
            return text;
        }
        let args = (0..values.len()).map(|at| format!("x{at}")).collect::<Vec<_>>().join(" ");
        let _ = write!(
            text,
            "-- Inputs in order: {}\n\
             -- Replace this evaluator and its proof if the rule needs more than computation. A wallet runs the\n\
             -- evaluator for its values, so make it short.\n\
             -- A theorem with (h : {theorem}.evaluate {args} = true) : {rule} {code} {args} is accepted too.\n\
             -- From that one-way proof wallets get PASS or UNKNOWN, and never FAIL.\n\
             noncomputable def {theorem}.evaluate ({args} : Nat) : Bool :=\n  \
             @decide ({rule} {code} {args}) (by unfold {rule}; infer_instance)\n\n\
             theorem {theorem} ({args} : Nat) :\n    {rule} {code} {args} ↔ {theorem}.evaluate {args} = true := by\n  \
             simp [{theorem}.evaluate]\n",
            values.join(", ")
        );
        text
    }
}

/// size-limit becomes size_limit, a name in Lean.
fn snake(label: &str) -> String {
    let name = label.replace('-', "_");
    if name.starts_with(|c: char| c.is_ascii_digit()) { format!("rule_{name}") } else { name }
}

/// A name for the contract in this file. MyToken.hex becomes my-token.
pub fn contract_name(form: &Form, file: &Path) -> String {
    let stem = file.file_stem().unwrap_or_default().to_string_lossy();
    let mut name = String::new();
    let mut before = ' ';
    for c in stem.chars() {
        if c.is_ascii_alphanumeric() {
            if c.is_ascii_uppercase() && (before.is_ascii_lowercase() || before.is_ascii_digit()) {
                name.push('-');
            }
            name.push(c.to_ascii_lowercase());
        } else if !name.is_empty() && !name.ends_with('-') {
            name.push('-');
        }
        before = c;
    }
    name.truncate(40);
    let name = name.trim_matches('-');
    let free = |name: &str| !form.contracts.contains_key(name) && !form.rules.contains_key(name);
    let plain = slug(name) && name.starts_with(|c: char| c.is_ascii_lowercase()) && free(name);
    if plain {
        return name.into();
    }
    let long = if name.is_empty() { "contract".into() } else { format!("contract-{name}") };
    let more = (2..).map(|number| format!("{long}-{number}"));
    std::iter::once(long.clone()).chain(more).find(|name| free(name)).unwrap_or(long)
}

/// A new version of ethotype.toml. Everything that the author wrote stays as it is, with comments and order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sheet {
    pub text: String,
}

fn quoted(value: &str) -> String {
    toml::Value::from(value).to_string()
}

impl Sheet {
    /// Take the new text if it says what the old one says and this change, and nothing else.
    fn take(&mut self, text: String, line: &str, change: impl FnOnce(&mut toml::Table)) -> Result {
        let mut wanted = catalog::document(&self.text)?;
        change(&mut wanted);
        need!(
            catalog::document(&text).is_ok_and(|found| found == wanted),
            "Cannot safely edit {}. Add this yourself\n{line}",
            catalog::FILE
        );
        self.text = text;
        Ok(())
    }

    /// The lines of a table, without its header and the empty lines at its end.
    fn section(&self, path: &[&str]) -> Option<(usize, usize)> {
        let rows: Vec<&str> = self.text.split_inclusive('\n').collect();
        let start = rows.iter().position(|row| header(row).is_some_and(|found| found == path))? + 1;
        let length = rows[start..].iter().position(|row| row.trim_start().starts_with('['));
        let mut end = length.map_or(rows.len(), |length| start + length);
        while end > start && rows[end - 1].trim().is_empty() {
            end -= 1;
        }
        let at = |count: usize| rows[..count].iter().map(|row| row.len()).sum();
        Some((at(start), at(end)))
    }

    fn insert(&self, at: usize, line: &str) -> String {
        let (before, after) = self.text.split_at(at);
        let between = if before.is_empty() || before.ends_with('\n') { "" } else { "\n" };
        format!("{before}{between}{line}\n{after}")
    }

    /// The published model that the project is on, at the top.
    pub fn model(&mut self, key: &str) -> Result {
        let line = format!("model = \"{key}\"");
        let first = self.text.lines().find(|row| !row.trim().is_empty() && !row.trim_start().starts_with('#'));
        // An empty line belongs in front of a table, and of the comments above it.
        let table = first.is_some_and(|row| row.trim_start().starts_with('[')) && !self.text.starts_with('\n');
        let text = self.insert(0, &format!("{line}{}", if table { "\n" } else { "" }));
        self.take(text, &line, |whole| drop(whole.insert("model".into(), key.into())))
    }

    /// The published library that its proofs rest on, below the model.
    pub fn library(&mut self, key: &str) -> Result {
        let line = format!("library = \"{key}\"");
        // The top of the file is right too, for example if the model is not on one line.
        let mut end = 0;
        let mut rows = self.text.split_inclusive('\n').take_while(|row| !row.trim_start().starts_with('['));
        let model = rows.find_map(|row| {
            end += row.len();
            catalog::toml(row).is_ok_and(|entry| entry.contains_key("model")).then_some(end)
        });
        let text = self.insert(model.unwrap_or(0), &line);
        self.take(text, &line, |whole| drop(whole.insert("library".into(), key.into())))
    }

    /// A published rule, with the domain that it comes from and the CID of its names.
    pub fn rule(&mut self, label: &str, key: &str, source: Option<&str>, names: Option<&str>) -> Result {
        let more: Vec<(&str, &str)> =
            [("source", source), ("names", names)].into_iter().filter_map(|(key, value)| Some((key, value?))).collect();
        let line = match &more[..] {
            [] => format!("{label} = \"{key}\""),
            more => {
                let more: String = more.iter().map(|(key, value)| format!(", {key} = \"{value}\"")).collect();
                format!("{label} = {{ cid = \"{key}\"{more} }}")
            }
        };
        let text = match self.section(&["properties"]) {
            Some((_, end)) => self.insert(end, &line),
            None => format!("{}\n\n[properties]\n{line}\n", self.text.trim_end_matches('\n')),
        };
        let value = if more.is_empty() {
            toml::Value::from(key)
        } else {
            let all = [("cid", key)].into_iter().chain(more);
            toml::Table::from_iter(all.map(|(key, value)| (key.to_string(), value.into()))).into()
        };
        self.take(text, &line, |whole| {
            if let Some(toml::Value::Table(rules)) = whole.get_mut("properties") {
                rules.insert(label.into(), value);
            }
        })
    }

    /// Another version of a rule that was saved from this source.
    pub fn update(&mut self, label: &str, key: &str, source: &str, names: Option<&str>) -> Result {
        let rules = catalog::table(&self.text)?;
        let entry =
            rules.get(label).filter(|entry| entry.get("source").is_some_and(|known| known.as_str() == Some(source)));
        let entry = entry.ok_or_else(|| invalid!("No tracked property {source}/{label}"))?;
        let line = |cid: &str| format!("{label} = {{ cid = \"{cid}\", source = \"{source}\"");
        let original = line(entry.get("cid").and_then(toml::Value::as_str).unwrap_or_default());
        let known = catalog::names(entry);
        let names = names.filter(|_| known.is_some());
        let field = |names: Option<&str>| names.map_or(String::new(), |names| format!(", names = \"{names}\""));
        let (before, after) = (field(known.as_deref()), field(names));
        // A description may follow the source on the same line.
        let rows = self.text.split('\n').map(|row| match row.strip_prefix(&original) {
            Some(rest) => line(key) + &rest.replacen(&before, &after, 1),
            None => row.into(),
        });
        let text = rows.collect::<Vec<_>>().join("\n");
        let mut changed = entry.clone();
        self.take(text, "", |whole| {
            if let Some(entry) = changed.as_table_mut() {
                entry.insert("cid".into(), key.into());
                entry.remove("names");
                entry.extend(names.map(|names| ("names".into(), names.into())));
            }
            if let Some(toml::Value::Table(rules)) = whole.get_mut("properties") {
                rules.insert(label.into(), changed);
            }
        })
        .map_err(|_| invalid!("Cannot safely edit {}. Update the CID manually", catalog::FILE))
    }

    pub fn contract(&mut self, name: &str, code: &str) -> Result {
        let line = format!("[contracts.{name}]\ncode = {}", quoted(code));
        let text = format!("{}\n\n{line}\n", self.text.trim_end_matches('\n'));
        self.take(text, &line, |whole| {
            let contracts = whole.entry("contracts").or_insert_with(|| toml::Table::new().into());
            if let toml::Value::Table(contracts) = contracts {
                contracts.insert(name.into(), toml::Table::from_iter([("code".into(), code.into())]).into());
            }
        })
    }

    /// One more file with theorems about this contract, in front of the others.
    pub fn proof(&mut self, contract: &str, file: &str) -> Result {
        let line = format!("proofs = [{}]", quoted(file));
        let cannot = || {
            invalid!(
                "Cannot safely edit {}. Add {} to the proofs of [contracts.{contract}] yourself",
                catalog::FILE,
                quoted(file)
            )
        };
        let (start, end) = self.section(&["contracts", contract]).ok_or_else(cannot)?;
        let known = catalog::document(&self.text)?["contracts"][contract].get("proofs").cloned();
        let text = match &known {
            None => self.insert(end, &line),
            Some(list) => {
                let empty = list.as_array().is_some_and(Vec::is_empty);
                let rows = self.text[start..end].split_inclusive('\n');
                let mut rows = rows.scan(0, |at, row| Some((std::mem::replace(at, *at + row.len()), row)));
                let named = |row: &str| row.trim_start().trim_start_matches(['"', '\'']).starts_with("proofs");
                let (key, _) = rows.find(|(_, row)| named(row)).ok_or_else(cannot)?;
                let open = start + key + self.text[start + key..end].find('[').ok_or_else(cannot)? + 1;
                let comma = if empty { "" } else { ", " };
                format!("{}{}{comma}{}", &self.text[..open], quoted(file), &self.text[open..])
            }
        };
        self.take(text, &line, |whole| {
            let mut list = known.and_then(|list| list.as_array().cloned()).unwrap_or_default();
            list.insert(0, file.into());
            whole["contracts"][contract]
                .as_table_mut()
                .map(|contract| contract.insert("proofs".into(), toml::Value::Array(list)));
        })
        .map_err(|_| cannot())
    }

    /// Replace the file, if it still has what it had when this edit began. A new one gets this mode. No command writes a
    /// file that the next one refuses.
    pub fn save(&self, path: &Path, old: Option<&str>, mode: u32) -> Result {
        if old == Some(&self.text) {
            return Ok(());
        }
        let folder = path.parent().filter(|folder| !folder.as_os_str().is_empty()).unwrap_or(Path::new("."));
        need!(self.text.len() <= catalog::LOCAL_LIMIT, "Local TOML exceeds 256 KiB");
        Form::parse(folder, &self.text).map_err(|err| invalid!("Cannot safely edit {}. {err}", catalog::FILE))?;
        need!(!path.is_symlink(), "Refusing to edit a symlink");
        let now = if path.exists() { Some(catalog::read_text(path)?) } else { None };
        need!(now.as_deref() == old, "{} changed during edit", catalog::FILE);
        if old.is_none() {
            return sys::create(path, self.text.as_bytes(), mode);
        }
        let work = sys::TempDir::within(folder, ".ethotype-")?;
        let staged = work.path().join(catalog::FILE);
        fs::write(&staged, &self.text)?;
        fs::set_permissions(&staged, fs::metadata(path)?.permissions())?;
        fs::rename(&staged, path).map_err(|err| Error::file(path, err))
    }
}

/// The table that a line begins, for example contracts and token for `[contracts.token] # mine`. None for every other line.
fn header(row: &str) -> Option<Vec<String>> {
    // Alone in a file, such a line gives tables with one entry each, and an empty one at the end.
    let mut table = catalog::toml(row).ok().filter(|_| row.trim_start().starts_with('['))?;
    let mut path = vec![];
    while let Some((name, value)) = table.into_iter().next() {
        path.push(name);
        let toml::Value::Table(below) = value else { return None };
        table = below;
    }
    Some(path)
}

/// The label of a published rule that the project has already.
pub fn known<'a>(form: &'a Form, key: &str) -> Option<&'a str> {
    let same = |entry: &Entry| matches!(entry, Entry::Cid(cid) if cid == key);
    form.rules.iter().find(|(_, entry)| same(entry)).map(|(label, _)| label.as_str())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        sys::TempDir,
    };

    fn starter(values: &[&str]) -> Starter<'static> {
        let values = values.iter().map(|value| value.to_string()).collect();
        Starter { module: "rules.SizeLimit", rule: "SizeLimit", contract: "my-token", label: "size-limit", values }
    }

    #[test]
    fn the_first_theorem() {
        let plain = starter(&[]);
        assert_eq!(plain.file(), "MyTokenSizeLimit.lean");
        for (holds, not) in [(true, ""), (false, "¬ ")] {
            let text = plain.text(holds);
            assert!(text.starts_with("import rules.SizeLimit\nimport Ethotype.MyToken\n\n--"), "{text}");
            // The contract stays folded.
            let end = format!(
                "\ntheorem MyToken.size_limit : {not}SizeLimit MyToken.code := by\n  unfold SizeLimit\n  decide +kernel\n"
            );
            assert!(text.ends_with(&end), "{text}");
        }
        // With inputs it brings an evaluator. Lean compiles none, because it could read the contract.
        let text = starter(&["storage:0", "wallet:owner"]).text(true);
        assert!(text.contains("-- Inputs in order: storage:0, wallet:owner\n"), "{text}");
        assert!(text.contains("\nnoncomputable def MyToken.size_limit.evaluate (x0 x1 : Nat) : Bool :=\n"), "{text}");
        assert!(text.contains("\n    SizeLimit MyToken.code x0 x1 ↔ MyToken.size_limit.evaluate x0 x1 = true := by\n"));
        assert_eq!((snake("a-b"), snake("6-b")), ("a_b".into(), "rule_6_b".into()));
    }

    #[test]
    fn rules_about_several_contracts_get_no_first_theorem() {
        let rule = Rule::plain("ethotype-rule-v1 code:1 wallet:a\nc ByteArray\nc True\nl 0 1\n");
        let err = Starter::new("two", &rule, "Two", "token").err().unwrap().text;
        assert!(err.contains("about 2 contracts") && err.contains("[contracts.token]"), "{err}");
    }

    #[test]
    fn names_for_contracts() {
        let folder = TempDir::new().unwrap();
        fs::write(folder.path().join("a.hex"), "00").unwrap();
        let text = format!("[properties]\nsize = \"{}\"\n[contracts.a]\ncode = \"a.hex\"\n", cid(b"r", Codec::Dag));
        let form = Form::parse(folder.path(), &text).unwrap();
        for (file, name) in [
            ("contract.hex", "contract"),
            ("x/MyToken.hex", "my-token"),
            ("WETH9.runtime.hex", "weth9-runtime"),
            ("example runtime.hex", "example-runtime"),
            ("__a_b--c.hex", "a-b-c"),
            ("a.hex", "contract-a"),
            ("size.hex", "contract-size"),
            ("table.hex", "table"),
            ("0x00.hex", "contract-0x00"),
            ("é.hex", "contract"),
        ] {
            assert_eq!(contract_name(&form, Path::new(file)), name, "{file}");
        }
    }

    #[test]
    fn edits_keep_what_the_author_wrote() {
        let mut sheet = Sheet { text: "[properties]\n".into() };
        sheet.rule("quiet", "bafyx", Some("example.org"), None).unwrap();
        sheet.model("bafym").unwrap();
        sheet.contract("token", "a \"b\".hex").unwrap();
        sheet.proof("token", "TokenQuiet.lean").unwrap();
        let first = "model = \"bafym\"\n\n[properties]\nquiet = { cid = \"bafyx\", source = \"example.org\" }\n\n\
                     [contracts.token]\ncode = 'a \"b\".hex'\nproofs = [\"TokenQuiet.lean\"]\n";
        assert_eq!(sheet.text, first);

        let mut sheet = Sheet {
            text: "# mine\nindexers = []\n\n[properties] # my rules\n# last\n\n[contracts.b]\n# proofs [of mine]\n\
                   proofs = [ # why\n  \"B.lean\"]\ncode = \"b.hex\""
                .into(),
        };
        sheet.rule("quiet", "bafyx", None, None).unwrap();
        assert!(sheet.text.contains("[properties] # my rules\n# last\nquiet = \"bafyx\"\n\n[contracts.b]\n"));
        sheet.model("bafym").unwrap();
        assert!(sheet.text.starts_with("model = \"bafym\"\n# mine\nindexers = []\n"));
        // An entry in front of a comment is safe only on the line of the bracket.
        sheet.proof("b", "New.lean").unwrap();
        assert!(sheet.text.contains("proofs = [\"New.lean\",  # why\n  \"B.lean\"]"), "{}", sheet.text);
        sheet.contract("c", "c.hex").unwrap();
        assert!(sheet.text.ends_with("code = \"b.hex\"\n\n[contracts.c]\ncode = \"c.hex\"\n"));
        assert!(sheet.proof("absent", "New.lean").is_err());
        let mut bare = Sheet { text: "model = [\"M\"]\n".into() };
        bare.rule("quiet", "bafyx", None, None).unwrap();
        assert_eq!(bare.text, "model = [\"M\"]\n\n[properties]\nquiet = \"bafyx\"\n");
        bare.rule("named", "bafyy", None, Some("bafkn")).unwrap();
        assert!(bare.text.ends_with("quiet = \"bafyx\"\nnamed = { cid = \"bafyy\", names = \"bafkn\" }\n"));
        // A table that is written inside of another entry is not found, and the end of the file is another table.
        let mut dotted = Sheet { text: "properties.a = \"bafyx\"\n[contracts.b]\ncode = \"b.hex\"\n".into() };
        let old = dotted.clone();
        let err = dotted.rule("quiet", "bafyx", None, None).unwrap_err().text;
        assert_eq!(err, "Cannot safely edit ethotype.toml. Add this yourself\nquiet = \"bafyx\"");
        assert_eq!(dotted, old);
        let mut inline = Sheet { text: "contracts = { a = { code = \"a.hex\" } }\n[properties]\n".into() };
        assert!(inline.proof("a", "A.lean").unwrap_err().text.contains("to the proofs of [contracts.a] yourself"));
    }

    /// Everything that TOML allows around the name of a table, and in front of the first entry.
    #[test]
    fn edits_find_their_place_in_every_notation() {
        for (row, path) in [
            ("[properties]", &["properties"] as &[&str]),
            ("  [ properties ]\t# mine [x]\r\n", &["properties"]),
            ("[\"properties\"]\n", &["properties"]),
            ("[contracts . 'a-b'] # [contracts.c]", &["contracts", "a-b"]),
        ] {
            assert_eq!(header(row).unwrap(), path, "{row}");
        }
        for row in
            ["", "# [properties]", "properties = []", "[[properties]]", "[properties", "[a]]", "a = 1 # [b]", "[]"]
        {
            assert_eq!(header(row), None, "{row}");
        }
        for (rules, contract) in [
            ("[properties] # my rules", "[contracts.a] # my contract"),
            ("[ properties ]", "[ contracts . a ]"),
            ("['properties']#", "\t[contracts.\"a\"]"),
        ] {
            let mut sheet = Sheet {
                text: format!(
                    "{rules}\nmine = \"Mine.lean\"\n\n{contract}\ncode = \"a.hex\"\n\n[contracts.b]\ncode = \"b.hex\"\n"
                ),
            };
            sheet.rule("quiet", "bafyx", None, None).unwrap();
            sheet.proof("a", "A.lean").unwrap();
            sheet.proof("a", "B.lean").unwrap();
            let wanted = format!(
                "{rules}\nmine = \"Mine.lean\"\nquiet = \"bafyx\"\n\n{contract}\ncode = \"a.hex\"\n\
                 proofs = [\"B.lean\", \"A.lean\"]\n\n[contracts.b]\ncode = \"b.hex\"\n"
            );
            assert_eq!(sheet.text, wanted);
        }
        // The model is at the top and the library below it, whatever stands in front of the first entry or table.
        let both = |text: &str| {
            let mut sheet = Sheet { text: text.into() };
            sheet.model("M").unwrap();
            sheet.library("L").unwrap();
            sheet.text
        };
        let lines = "model = \"M\"\nlibrary = \"L\"\n";
        assert_eq!(both("[properties]\n"), format!("{lines}\n[properties]\n"));
        assert_eq!(both("# mine\n\n [properties]\n"), format!("{lines}\n# mine\n\n [properties]\n"));
        assert_eq!(both("\n[properties]\n"), format!("{lines}\n[properties]\n"));
        assert_eq!(
            both("# mine\nindexers = []\n[properties]\n"),
            format!("{lines}# mine\nindexers = []\n[properties]\n")
        );
        let below = |text: &str| {
            let mut sheet = Sheet { text: text.into() };
            sheet.library("L").unwrap();
            sheet.text
        };
        assert_eq!(
            below("# model\n\n\"model\" = \"M\" # x\n[properties]\n"),
            "# model\n\n\"model\" = \"M\" # x\nlibrary = \"L\"\n[properties]\n"
        );
        assert_eq!(below("model = [\n\"M\"]\n"), "library = \"L\"\nmodel = [\n\"M\"]\n");
    }

    #[test]
    fn a_file_that_changed_meanwhile_stays() {
        let folder = TempDir::new().unwrap();
        let path = folder.path().join(catalog::FILE);
        let (first, second) = (Sheet { text: "[properties]\n".into() }, Sheet { text: "[properties]\n# 2\n".into() });
        let save = |sheet: &Sheet, old: Option<&str>| sheet.save(&path, old, sys::USUAL);
        save(&first, None).unwrap();
        assert!(save(&second, None).is_err());
        save(&second, Some(&first.text)).unwrap();
        assert_eq!(fs::read_to_string(&path).unwrap(), second.text);
        assert!(save(&first, Some(&first.text)).is_ok() && save(&first, Some("other")).is_err());
        // Nothing is written that the next command refuses.
        fs::write(folder.path().join("a.hex"), "00").unwrap();
        fs::write(folder.path().join("A.lean"), "").unwrap();
        let mut twice = Sheet { text: "[contracts.a]\ncode = \"a.hex\"\nproofs = [\"A.lean\"]\n".into() };
        twice.proof("a", "A.lean").unwrap();
        let err = save(&twice, Some(&second.text)).unwrap_err().text;
        assert_eq!(err, "Cannot safely edit ethotype.toml. proofs of a lists A.lean twice");
        assert_eq!(fs::read_to_string(&path).unwrap(), second.text);
        assert_eq!(fs::read_dir(folder.path()).unwrap().count(), 3);
    }
}
