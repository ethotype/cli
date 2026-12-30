//! Presentation of public observations. No text here participates in verification.
use crate::{
    VERSION,
    catalog::{CODE_ALONE, Catalog, Note},
    content::{hex, printable, sha256},
    error::Result,
    ethereum::Snapshot,
    inputs, json, lean_source,
    library::Overview,
    models::Rule,
    notices::Report,
    toolchain,
    uint::U256,
    world::World,
};
use serde_json::json;
use std::{collections::BTreeMap, fmt::Write, path::Path, sync::OnceLock};

/// ethotype --version
pub fn version() -> String {
    let pin = lean_source!("lean-toolchain");
    format!("Ethotype {VERSION} (checker {}, {})", checker(), String::from_utf8_lossy(pin).trim())
}

/// The programs that check a proof, with the versions that `version` prints and as a publisher names them who says that
/// one of them is wrong.
pub fn programs() -> [String; 2] {
    [format!("lean:{}", toolchain::VERSION), format!("checker:{}", checker())]
}

/// A digest that covers every file that decides about a verdict. A check of a whole catalog needs it for every rule.
fn checker() -> &'static str {
    static CHECKER: OnceLock<String> = OnceLock::new();
    CHECKER.get_or_init(digest)
}

/// The SHA-256 of each Rust file that decides about a verdict. build.rs hashes them and names them in this order, so
/// the program does not carry their text.
const SOURCES: [[u8; 32]; 8] = include!(concat!(env!("OUT_DIR"), "/sources.rs"));

fn digest() -> String {
    let lean = |source: &[u8]| sha256(source);
    let [verifier, check, models, identity, composition, inputs, limits, layers] = SOURCES;
    let files: [[u8; 32]; 15] = [
        verifier,
        check,
        models,
        identity,
        composition,
        inputs,
        lean(lean_source!("lean-toolchain")),
        limits,
        layers,
        lean(lean_source!("EthotypeLimits.lean")),
        lean(lean_source!("Verify.lean")),
        lean(lean_source!("EthotypeNames.lean")),
        lean(lean_source!("EthotypeCodec.lean")),
        lean(lean_source!("EthotypeModel.lean")),
        lean(lean_source!("Predicate.lean")),
    ];
    hex(&sha256(&files.concat()))[..12].into()
}

/// Text from a catalog, a file or a service must never look like a verdict. Move such a line by a space.
pub fn harmless(text: &str) -> String {
    let mut out = String::new();
    // Every character that ends a line for some reader, such as a form feed or the Unicode line separator.
    let ends = ['\n', '\r', '\u{b}', '\u{c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}', '\u{2028}', '\u{2029}'];
    for (index, line) in text.split_inclusive(ends).enumerate() {
        if index > 0 && ["PASS", "FAIL"].iter().any(|word| line.starts_with(word)) {
            out.push(' ');
        }
        out.push_str(line);
    }
    out
}

/// The same for a text that starts a line itself.
pub fn quoted(text: &str) -> String {
    harmless(&format!("\n{text}")).split_off(1)
}

/// A file name can hold anything, even line breaks.
pub fn filename(path: &Path) -> String {
    match path.to_str() {
        Some(text) if text.chars().all(printable) => text.into(),
        _ => escaped(&path.to_string_lossy()),
    }
}

/// One word for a shell, like shlex.quote in Python.
pub fn shell(word: &str) -> String {
    let safe = |c: char| c.is_ascii_alphanumeric() || "_@%+=:,./-".contains(c);
    if !word.is_empty() && word.chars().all(safe) {
        return word.into();
    }
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

/// A number with commas between its thousands.
pub fn figure(number: u64) -> String {
    let digits = number.to_string();
    let mut out = String::new();
    for (at, digit) in digits.chars().enumerate() {
        if at > 0 && (digits.len() - at).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}

/// By how much something is more than a limit.
pub fn above(number: u64, most: u64, what: &str) -> String {
    let more = figure(number.saturating_sub(most));
    format!("It has {} {what} and the limit is {}, so it is {more} above", figure(number), figure(most))
}

/// A path that would be unsafe to print, like ascii() in Python.
fn escaped(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') { '"' } else { '\'' };
    let mut out = String::from(quote);
    for c in text.chars() {
        let _ = match c {
            '\\' => write!(out, "\\\\"),
            '\n' => write!(out, "\\n"),
            '\r' => write!(out, "\\r"),
            '\t' => write!(out, "\\t"),
            c if c == quote => write!(out, "\\{c}"),
            ' '..='~' => write!(out, "{c}"),
            c if (c as u32) < 0x100 => write!(out, "\\x{:02x}", c as u32),
            c if (c as u32) < 0x10000 => write!(out, "\\u{:04x}", c as u32),
            c => write!(out, "\\U{:08x}", c as u32),
        };
    }
    out.push(quote);
    out
}

/// Start with what a catalog says about the rule, if anything.
pub fn overview(rule: &Rule, reference: &str, about: Option<&(String, Note)>) -> Result<String> {
    let mut lines = vec![];
    if let Some((source, note)) = about {
        lines.extend(["summary", "details"].iter().filter_map(|part| note.get(*part)).map(|text| quoted(text)));
        lines.push(format!("This description comes from {source}. The Lean below is the exact rule."));
        lines.push(String::new());
    }
    let names = inputs::names(rule)?;
    let (paths, scalars) = inputs::split(&names);
    if !names.is_empty() {
        lines.push(format!("Arguments    runtime, {}", names.join(", ")));
    }
    let deployed = !paths.is_empty() || scalars.iter().any(|name| !name.starts_with("wallet:"));
    let wallet = scalars.iter().filter_map(|name| name.strip_prefix("wallet:"));
    let flags: String = wallet.map(|name| format!(" --input {name}=VALUE")).collect();
    let (target, hint) = if deployed {
        ("ADDRESS", "Ethotype asks a public Ethereum service, or yours if ETH_RPC_URL is set.")
    } else {
        ("TARGET", "TARGET is a contract address or a file with runtime bytecode.")
    };
    lines.push(format!("Check        ethotype check {reference} {target}{flags}"));
    lines.push(format!("             {hint}"));
    Ok(lines.join("\n"))
}

/// What the model of a rule is called, as lines below its CID. A model without parts has a name for every reader. `said`
/// are the words of the publisher that the rule came from, and nobody verifies them. Each is one printable line, because
/// whoever reads a document or a file refuses any other.
pub fn model(bare: bool, said: Option<&(String, Note)>) -> String {
    // The format lets a document use the name of the model without parts for any model. A reader would take a model
    // with a machine for one without.
    let said = said.filter(|(_, note)| note.get("name").is_none_or(|name| name != CODE_ALONE));
    let mut lines = vec![];
    if bare {
        lines.push(format!("{CODE_ALONE}. It describes no machine, so the rule reads the code alone."));
    }
    if let Some((source, note)) = said {
        let text = |part: &str| note.get(part).map(String::as_str);
        lines.push(format!("{}, in the words of {source}", text("name").unwrap_or_default()));
        lines.extend(text("summary").map(String::from));
        lines.extend(text("gaps").map(|gaps| format!("Gaps: {gaps}")));
        lines.extend(text("details").map(String::from));
    }
    let labels = ["\nModel        "].into_iter().chain(std::iter::repeat("\n             "));
    labels.zip(lines).map(|(label, line)| format!("{label}{line}")).collect()
}

/// Everything that one check has found out.
#[derive(Debug, Default)]
pub struct Record {
    pub property: String,
    pub target: String,
    /// PASS, FAIL or UNKNOWN
    pub verdict: String,
    pub reason: Option<String>,
    pub proof: Option<String>,
    pub components: Vec<String>,
    pub codes: Vec<String>,
    pub observed: Option<Observations>,
    /// The notices about the model of the rule, and the sources that could not be read.
    pub notices: Option<Report>,
}

#[derive(Debug)]
pub struct Observations {
    pub runtime: String,
    /// In the order of the declaration.
    pub inputs: Vec<(String, U256)>,
    /// Number and hash.
    pub block: Option<(String, String)>,
    pub service: Option<String>,
}

pub fn observations(world: &dyn World, snapshot: &Snapshot, row: &[U256], names: &[String]) -> Observations {
    let (_, scalars) = inputs::split(names);
    let block = snapshot.block.clone().zip(snapshot.block_hash.clone());
    // The snapshot names only a preset service. A configured address can hold a key.
    let service = world.provenance(snapshot).split_once(" rpc=").map(|(_, host)| host.to_string());
    Observations {
        runtime: hex(&sha256(&snapshot.code)),
        inputs: scalars.into_iter().zip(row.iter().copied()).collect(),
        service: service.filter(|_| block.is_some()),
        block,
    }
}

impl Record {
    /// One line of canonical JSON. Unknown fields are left out.
    pub fn json(&self) -> String {
        let mut record = json!({"property": self.property, "target": self.target, "verdict": self.verdict});
        if let Some(observed) = &self.observed {
            let inputs = observed.inputs.iter().map(|(name, value)| (name.clone(), value.hex().into()));
            record["runtime_sha256"] = json!(observed.runtime);
            record["inputs"] = serde_json::Value::Object(inputs.collect());
            record["checker"] = json!(version());
            if let Some((number, hash)) = &observed.block {
                record["block"] = json!(number);
                record["block_hash"] = json!(hash);
            }
            if let Some(service) = &observed.service {
                record["rpc"] = json!(service);
            }
        }
        for (name, value) in [("reason", &self.reason), ("proof", &self.proof)] {
            if let Some(value) = value {
                record[name] = json!(value);
            }
        }
        if !self.components.is_empty() {
            record["components"] = json!(self.components);
            record["codes"] = json!(self.codes);
        }
        if let Some(report) = &self.notices {
            report.json(&mut record);
        }
        json::canonical(&record)
    }

    /// The verdict for people. Scripts get one line or JSON instead.
    pub fn answer(&self, reference: &str, about: Option<&(String, Note)>) -> String {
        let note = |part: &str| about.and_then(|(_, note)| note.get(part)).map(String::as_str);
        let text = match self.verdict.as_str() {
            "UNKNOWN" => self.reason.as_deref().unwrap_or_default(),
            "PASS" if note("summary").is_some() => "Yes.",
            "PASS" => "The rule holds.",
            _ => note("fail").unwrap_or("The rule does not hold."),
        };
        let mut out = String::new();
        if let (Some(summary), Some((source, _))) = (note("summary"), about) {
            out += &format!("\n{}  ({source})\n", quoted(summary));
        }
        out += &format!("\n{}  {}\n\n", self.verdict, harmless(text));
        if self.verdict != "UNKNOWN" {
            out += "This is proved for exactly this bytecode.\n";
        }
        let same = reference == self.property;
        let rule = if same { reference.into() } else { format!("{reference}  {}", self.property) };
        let mut rows = vec![("Rule", rule), ("Target", self.target.clone())];
        if let Some(observed) = &self.observed {
            rows.extend(observed.inputs.iter().map(|(name, value)| (name.as_str(), value.hex())));
            rows.extend(observed.block.iter().map(|(number, _)| ("Block", number.clone())));
            rows.extend(observed.service.iter().map(|service| ("Ethereum", service.clone())));
            rows.push(("Code", format!("sha256 {}", observed.runtime)));
        }
        rows.extend(self.proof.iter().map(|proof| ("Proof", proof.clone())));
        rows.extend(self.notices.iter().flat_map(Report::rows));
        let rows: Vec<_> = rows.iter().map(|(name, value)| format!("{name:<9}  {}", harmless(value))).collect();
        out + &rows.join("\n")
    }
}

/// Print usable names. Descriptions and what the publisher says against a rule only go to people, so that scripts can
/// split each line.
pub fn listing(catalog: &Catalog, source: Option<&str>, people: bool, remarks: &BTreeMap<String, String>) -> String {
    let prefix = source.map_or(String::new(), |source| format!("{source}/"));
    let width = catalog.entries.keys().map(String::len).max().unwrap_or(0);
    let mut lines = vec![];
    for (label, key) in &catalog.entries {
        lines.push(format!("{prefix}{label:<width$}  {key}"));
        let summary = catalog.notes.get(label).and_then(|note| note.get("summary"));
        lines.extend(summary.filter(|_| people).map(|summary| format!("  {summary}")));
        lines.extend(remarks.get(key).filter(|_| people).map(|text| format!("  Notice: {text}")));
    }
    if source.is_none() {
        lines.push("\nUse ethotype list --all for known catalogs and fetched copies.".into());
    }
    lines.join("\n")
}

pub fn library_overview(data: &Overview) -> String {
    let mut lines: Vec<String> = vec![];
    if !data.fetched.is_empty() {
        lines.push("Fetched copies".into());
        for copy in &data.fetched {
            let path = copy.path.to_string_lossy();
            lines.push(if path.chars().all(printable) && copy.path.to_str().is_some() {
                format!("  cd {} && ethotype show {}", shell(&path), copy.name)
            } else {
                format!("  {}  {}", copy.name, escaped(&path))
            });
        }
        lines.push(String::new());
    }
    if data.catalogs.is_empty() {
        // No catalog comes with the program. The domain is only an example.
        lines.push(
            "No known catalogs. Read one with ethotype list DOMAIN, for example ethotype list wallet.winterlock.app."
                .into(),
        );
        return lines.join("\n");
    }
    lines.push("Known catalogs  ·  offline view".into());
    for (domain, properties) in &data.catalogs {
        lines.push(format!("  {domain}  (cached)"));
        lines.extend(properties.keys().map(|label| format!("    {domain}/{label}")));
    }
    lines.push("\nRefresh a catalog with ethotype list DOMAIN. Read a rule with ethotype show DOMAIN/NAME.".into());
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    #[test]
    fn file_names_stay_in_their_line() {
        assert_eq!(filename(Path::new("a b.proof")), "a b.proof");
        assert_eq!(filename(Path::new("a\nPASS \u{1b}[2J.proof")), "'a\\nPASS \\x1b[2J.proof'");
        assert_eq!(filename(Path::new("\u{202e}.proof")), "'\\u202e.proof'");
    }

    use super::*;
    use std::collections::BTreeMap;

    fn note(texts: &[(&str, &str)]) -> (String, Note) {
        let texts = texts.iter().map(|(name, text)| (name.to_string(), text.to_string()));
        ("example.org".into(), texts.collect())
    }

    #[test]
    fn foreign_lines_are_no_verdicts() {
        assert_eq!(harmless("PASS a"), "PASS a");
        assert_eq!(harmless("x\nPASS a\nFAIL\r\nPASSED\nok\rFAIL"), "x\n PASS a\n FAIL\r\n PASSED\nok\r FAIL");
        // Python's splitlines and other readers end a line at these too.
        for end in ['\u{b}', '\u{c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}', '\u{2028}', '\u{2029}'] {
            assert_eq!(harmless(&format!("x{end}PASS a")), format!("x{end} PASS a"));
        }
        assert_eq!(quoted("PASS a\nb\n"), " PASS a\nb\n");
        assert_eq!(quoted(""), "");
    }

    #[test]
    fn words_for_a_shell() {
        for (word, expected) in [
            ("a/b-1.hex", "a/b-1.hex"),
            ("", "''"),
            ("my copy", "'my copy'"),
            ("it's", "'it'\"'\"'s'"),
            ("$(x)", "'$(x)'"),
            ("é", "'é'"),
        ] {
            assert_eq!(shell(word), expected);
        }
        assert_eq!(escaped("a\n\u{1b}é\u{202e}\u{1f600}'\\"), r#""a\n\x1b\xe9\u202e\U0001f600'\\""#);
        assert_eq!(escaped("'\""), r#"'\'"'"#);
    }

    #[test]
    fn a_rule_is_shown_with_its_check() {
        let rule = |inputs: &str| Rule::plain(format!("ethotype-rule-v1{inputs}\nc True\n"));
        let text = overview(&rule(""), "wallet.winterlock.app/sole-exit-permission-48h", None).unwrap();
        // The words of a catalog need a catalog. A name alone promises nothing.
        assert_eq!(
            text,
            "Check        ethotype check wallet.winterlock.app/sole-exit-permission-48h TARGET\n             \
             TARGET is a contract address or a file with runtime bytecode."
        );
        let about = note(&[("summary", "Can the owner leave?"), ("details", "FAIL is no verdict here.")]);
        let text = overview(&rule(" storage:0 wallet:owner"), "exit", Some(&about)).unwrap();
        assert!(
            text.starts_with(
                "Can the owner leave?\n FAIL is no verdict here.\nThis description comes from example.org."
            )
        );
        assert!(text.contains(
            "\n\nArguments    runtime, storage:0, wallet:owner\nCheck        ethotype check exit \
                               ADDRESS --input owner=VALUE\n"
        ));
    }

    /// The build script, which hashes the sources of the checker.
    #[allow(dead_code)]
    mod build {
        include!(concat!(env!("CARGO_MANIFEST_DIR"), "/build.rs"));
    }

    #[test]
    fn the_build_hashes_the_sources_of_the_checker() {
        // Every length around the end of a block, where the padding of SHA-256 changes.
        for size in (0..200).chain([4095, 4096, 4097]) {
            let data: Vec<u8> = (0..size).map(|at| (at * 31 % 251) as u8).collect();
            assert_eq!(build::sha256(&data), sha256(&data), "{size} bytes");
        }
        let sources: [&[u8]; 8] = [
            include_bytes!("verifier.rs"),
            include_bytes!("lean/check.rs"),
            include_bytes!("models.rs"),
            include_bytes!("identity.rs"),
            include_bytes!("composition.rs"),
            include_bytes!("inputs.rs"),
            include_bytes!("limits.rs"),
            include_bytes!("lean/layers.rs"),
        ];
        assert_eq!(sources.map(sha256), SOURCES);
        assert_eq!(checker().len(), 12);
    }

    #[test]
    fn what_a_model_is_called() {
        let said = |pairs: &[(&str, &str)]| {
            let note: Note = pairs.iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
            ("example.org".to_string(), note)
        };
        assert_eq!(model(false, None), "");
        let bare = "\nModel        code-alone. It describes no machine, so the rule reads the code alone.";
        assert_eq!(model(true, None), bare);
        assert_eq!(model(false, Some(&said(&[("name", "evm")]))), "\nModel        evm, in the words of example.org");
        let all = said(&[
            ("name", "evm"),
            ("summary", "The EVM of Osaka."),
            ("gaps", "It has no gas."),
            ("details", "More."),
        ]);
        assert_eq!(
            model(false, Some(&all)),
            "\nModel        evm, in the words of example.org\n             The EVM of Osaka.\n             \
             Gaps: It has no gas.\n             More."
        );
        // The words of a publisher stand below the name that every reader uses.
        let both = model(true, Some(&said(&[("name", "bytes"), ("gaps", "None.")])));
        assert_eq!(both, format!("{bare}\n             bytes, in the words of example.org\n             Gaps: None."));
        // Nobody else gives a model that name.
        let taken = said(&[("name", "code-alone"), ("summary", "It describes no machine.")]);
        assert_eq!((model(false, Some(&taken)), model(true, Some(&taken))), (String::new(), bare.to_string()));
    }

    #[test]
    fn records() {
        let mut record = Record {
            property: "bafyx".into(),
            target: "0x01".into(),
            verdict: "PASS".into(),
            proof: Some("bafkx".into()),
            components: vec!["bafky".into()],
            codes: vec!["0x02".into()],
            observed: Some(Observations {
                runtime: "00".into(),
                inputs: vec![("storage:0".into(), 10.into())],
                block: Some(("0x7".into(), "0xef".into())),
                service: Some("node.example".into()),
            }),
            ..Record::default()
        };
        let value: serde_json::Value = serde_json::from_str(&record.json()).unwrap();
        let mut expected = json!({
            "property": "bafyx", "target": "0x01", "verdict": "PASS", "proof": "bafkx", "components": ["bafky"],
            "codes": ["0x02"], "runtime_sha256": "00", "inputs": {"storage:0": U256::from(10).hex()},
            "block": "0x7", "block_hash": "0xef", "rpc": "node.example",
        });
        expected["checker"] = version().into();
        assert_eq!(value, expected);
        assert!(!record.json().contains('\n'));
        let text = record.answer("rule", None);
        assert!(text.starts_with("\nPASS  The rule holds.\n\nThis is proved for exactly this bytecode.\n"), "{text}");
        assert!(text.contains("Rule       rule  bafyx\n") && text.contains("Ethereum   node.example\n"), "{text}");
        record.verdict = "FAIL".into();
        assert!(record.answer("bafyx", None).contains("\nFAIL  The rule does not hold.\n"));
        (record.verdict, record.reason) = ("UNKNOWN".into(), Some("No.\nPASS".into()));
        let text = record.answer("bafyx", None);
        assert!(text.contains("\nUNKNOWN  No.\n PASS\n") && !text.contains("proved"), "{text}");
    }

    #[test]
    fn lists() {
        let entries = BTreeMap::from([("a".to_string(), "bafyx".to_string()), ("long".into(), "bafyy".into())]);
        let notes = BTreeMap::from([("a".to_string(), note(&[("summary", "Is it?")]).1)]);
        let known = Catalog { entries, notes, ..Catalog::default() };
        let none = BTreeMap::new();
        assert_eq!(listing(&known, Some("a.b"), false, &none), "a.b/a     bafyx\na.b/long  bafyy");
        assert_eq!(listing(&known, Some("a.b"), true, &none), "a.b/a     bafyx\n  Is it?\na.b/long  bafyy");
        let remarks = BTreeMap::from([("bafyx".to_string(), "It is wrong.".to_string())]);
        assert_eq!(listing(&known, Some("a.b"), false, &remarks), "a.b/a     bafyx\na.b/long  bafyy");
        let text = "a.b/a     bafyx\n  Is it?\n  Notice: It is wrong.\na.b/long  bafyy";
        assert_eq!(listing(&known, Some("a.b"), true, &remarks), text);
        assert!(
            listing(&known, None, false, &none)
                .ends_with("\n\nUse ethotype list --all for known catalogs and fetched copies.")
        );
        let data = Overview { catalogs: BTreeMap::from([("a.b".to_string(), known.entries)]), fetched: vec![] };
        let text = library_overview(&data);
        assert!(
            text.starts_with("Known catalogs  ·  offline view\n  a.b  (cached)\n    a.b/a\n    a.b/long\n\n"),
            "{text}"
        );
    }

    #[test]
    fn version_names_the_checker_and_lean() {
        let text = version();
        let digest = text.split_once("(checker ").unwrap().1.split(',').next().unwrap();
        assert!(digest.len() == 12 && digest.bytes().all(|c| c.is_ascii_hexdigit()), "{text}");
        assert!(text.starts_with(&format!("Ethotype {VERSION} (")) && text.ends_with(')') && text.contains("lean4"));
        let lean = text.rsplit_once(":v").unwrap().1.trim_end_matches(')');
        assert_eq!(programs(), [format!("lean:{lean}"), format!("checker:{digest}")]);
    }
}
