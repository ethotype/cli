//! An IPFS catalog is canonical JSON. It names rules and describes them. Only local TOML remembers where they came from.
use crate::{
    content::{self, Codec, suggestion, valid, validate_name},
    document::{self, Document, Place, Replaced, Row},
    domains,
    error::{Error, Result},
    invalid, json, library, limits, need,
    project::start::Sheet,
    root::{self, Publisher},
    sys,
    world::World,
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::Path};

/// Bytes of a catalog or a root of version 0.3.
pub const LIMIT: usize = 32768;
/// Also allow tracked domains and comments in local TOML.
pub const LOCAL_LIMIT: usize = 256 * 1024;
pub const FILE: &str = "ethotype.toml";
pub const FORMAT: &str = "pcc-catalog-v1";
/// What the publisher says about a rule, in characters. The summary is a question that PASS answers with yes.
/// FAIL proves the opposite of the rule, and "fail" says what that means. It must be true each time.
pub const TEXT: [(&str, usize); 3] = [("summary", 160), ("fail", 160), ("details", 1200)];

/// The publisher's texts about one rule. Nobody verifies them.
pub type Note = BTreeMap<String, String>;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Catalog {
    /// Name to property CID.
    pub entries: BTreeMap<String, String>,
    pub notes: BTreeMap<String, Note>,
    /// The CIDs of the names of definitions, types and variables, for the rules that have them. They change how
    /// ethotype show prints a rule, and nothing else.
    pub names: BTreeMap<String, String>,
}

fn validate_names<'a>(names: impl Iterator<Item = &'a String>) -> Result {
    let names: Vec<_> = names.collect();
    need!(!names.is_empty(), "Expected a nonempty catalog");
    names.iter().try_for_each(|name| validate_name(name))?;
    // Before a single Lean file is compiled.
    need!(names.len() <= limits::ENTRIES, "A document has at most {} rules", limits::ENTRIES);
    Ok(())
}

pub fn validate(entries: &BTreeMap<String, String>) -> Result {
    validate_names(entries.keys())?;
    for (label, key) in entries {
        need!(
            !key.ends_with(".lean"),
            "{label} is a Lean file of your own project. This command only works with published rules."
        );
        need!(valid(key, Codec::Dag), "Invalid property CID for {label}");
    }
    Ok(())
}

impl Catalog {
    /// Checks everything that a published catalog must meet.
    pub fn new(
        entries: BTreeMap<String, String>,
        notes: BTreeMap<String, Note>,
        names: BTreeMap<String, String>,
    ) -> Result<Self> {
        validate(&entries)?;
        for (label, key) in &names {
            need!(
                entries.contains_key(label) && valid(key, Codec::Raw),
                "The names of {label} must be a CID from ethotype build"
            );
        }
        need!(
            notes.keys().all(|label| entries.contains_key(label)),
            "Descriptions must belong to a rule in the catalog"
        );
        for (label, note) in &notes {
            need!(!note.is_empty(), "Describe {label} with summary, fail and details");
            for (name, text) in note {
                let (_, limit) = TEXT
                    .iter()
                    .find(|(known, _)| known == name)
                    .ok_or_else(|| invalid!("Describe {label} with summary, fail and details"))?;
                // Line breaks and terminal control characters could imitate other output.
                need!(
                    text.chars().all(content::printable) && (1..=*limit).contains(&text.chars().count()),
                    "The {name} of {label} must be one line of 1 to {limit} printable characters"
                );
            }
        }
        Ok(Self { entries, notes, names })
    }

    /// The rules of a document. It has been checked as a whole, and it can have more of them than a catalog.
    pub fn of(document: &Document) -> Self {
        let mut found = Self::default();
        for rule in &document.rules {
            let texts = [("summary", &rule.summary), ("fail", &rule.fail), ("details", &rule.details)];
            let note: Note = texts.into_iter().filter_map(|(name, text)| Some((name.into(), text.clone()?))).collect();
            found.entries.insert(rule.name.clone(), rule.rule.clone());
            found.names.extend(rule.names.iter().map(|names| (rule.name.clone(), names.clone())));
            if !note.is_empty() {
                found.notes.insert(rule.name.clone(), note);
            }
        }
        found
    }

    pub fn raw(&self) -> Vec<u8> {
        let rules = self.entries.iter().map(|(label, key)| {
            let mut rule = self.notes.get(label).cloned().unwrap_or_default();
            rule.insert("cid".into(), key.clone());
            rule.extend(self.names.get(label).map(|names| ("names".into(), names.clone())));
            (label.clone(), json!(rule))
        });
        let rules = Value::Object(rules.collect());
        json::canonical(&json!({"format": FORMAT, "properties": rules})).into_bytes()
    }
}

/// The text, or an empty one for anything else. No check in this file accepts an empty text.
fn text(value: &Value) -> String {
    value.as_str().unwrap_or_default().into()
}

pub fn decode(raw: &[u8]) -> Result<Catalog> {
    need!(raw.len() <= LIMIT, "A catalog has at most {LIMIT} bytes");
    let wrong = || invalid!("Expected a canonical Ethotype catalog");
    let object = json::parse(raw)?;
    need!(object.get("format").is_some_and(|format| format == FORMAT), "Expected a catalog in the format {FORMAT}");
    let rules = object.get("properties").and_then(Value::as_object).ok_or_else(wrong)?;
    let (mut entries, mut notes, mut names) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for (label, rule) in rules {
        let rule = rule.as_object().ok_or_else(wrong)?;
        entries.insert(label.clone(), text(rule.get("cid").ok_or_else(wrong)?));
        names.extend(rule.get("names").map(|names| (label.clone(), text(names))));
        let note = rule.iter().filter(|(name, _)| *name != "cid" && *name != "names");
        let note: Note = note.map(|(name, value)| (name.clone(), text(value))).collect();
        if !note.is_empty() {
            notes.insert(label.clone(), note);
        }
    }
    let result = Catalog::new(entries, notes, names)?;
    if result.raw() != raw {
        return Err(wrong());
    }
    Ok(result)
}

/// Read the rules of a domain, of a publisher that is named by a CID or, without a source, of ethotype.toml. library
/// remembers what they say.
pub fn load(world: &dyn World, source: Option<&str>, browse: bool) -> Result<Catalog> {
    let Some(source) = source else {
        let path = world.folder().join(FILE);
        let result = described(&path)?;
        library::saw(FILE, Some(&result), &extras(&path)?.1.proofs);
        return Ok(result);
    };
    current(world, source, browse)?.ok_or_else(|| invalid!("{source} publishes no rules"))
}

/// The rules of a domain or of a publisher that is named by a CID. None if it has none any more. It can still have notices.
pub fn current(world: &dyn World, source: &str, browse: bool) -> Result<Option<Catalog>> {
    let found = root::load(world, source, browse)?;
    let rules = match &found.publisher {
        Publisher::Document(document) => Some(Catalog::of(document)).filter(|rules| !rules.entries.is_empty()),
        Publisher::Root(root) => {
            let read = |key: &String| decode(&world.get(key, LIMIT)?);
            root.rules.as_ref().map(read).transpose()?
        }
    };
    library::saw(source, rules.as_ref(), &found.proofs());
    if !root::is_key(source) {
        library::remember(source, &found, rules.as_ref())?;
    }
    Ok(rules)
}

/// Where a domain or the publisher with this CID says that proofs are, for a choice that was saved from it. The rules
/// are not looked at. The saved CID stays the rule, whatever is published under its name today.
pub fn indexes(world: &dyn World, source: &str) -> Result<Vec<String>> {
    let found = root::load(world, source, false)?;
    library::saw(source, None, &found.proofs());
    if !root::is_key(source) {
        library::remember(source, &found, None)?;
    }
    Ok(found.proofs())
}

/// The property CID behind a CID, a local name, DOMAIN/NAME or CID/NAME.
pub fn lookup(world: &dyn World, reference: &str, browse: bool) -> Result<String> {
    Ok(find(world, reference, browse)?.0)
}

/// The same, and the CID of the names that the catalog has for this rule.
pub fn find(world: &dyn World, reference: &str, browse: bool) -> Result<(String, Option<String>)> {
    if valid(reference, Codec::Dag) {
        return Ok((reference.into(), None));
    }
    let (source, label) = match reference.split_once('/') {
        Some((source, label)) => (Some(source), label),
        None => (None, reference),
    };
    need!(content::slug(label) && label.len() <= 63, "Expected a property CID, a local name, DOMAIN/NAME or CID/NAME");
    need!(
        source.is_some() || world.folder().join(FILE).exists(),
        "No {FILE} in this directory. Use DOMAIN/{label} from ethotype list or run ethotype add DOMAIN/{label} \
         to save the short name."
    );
    let Catalog { entries, mut names, .. } = load(world, source, browse)?;
    let Some(key) = entries.get(label) else {
        let hint = suggestion(label, entries.keys().map(String::as_str));
        return Err(invalid!("No property named {label} in {}.{hint}", source.unwrap_or(FILE)));
    };
    // A terminal shows the CID with the result.
    if !browse && !world.terminal() {
        world.progress(&format!("property {label} {key}"));
    }
    Ok((key.clone(), names.remove(label)))
}

/// Read a local TOML file with its size limit.
pub fn read_text(path: &Path) -> Result<String> {
    need!(!path.exists() || path.is_file(), "Expected a regular file at {}", path.display());
    let data = sys::read_limited(path, LOCAL_LIMIT)?.ok_or_else(|| invalid!("Local TOML exceeds 256 KiB"))?;
    let text = String::from_utf8(data).map_err(|_| invalid!("{} is no valid UTF-8", path.display()))?;
    Ok(text.replace("\r\n", "\n"))
}

/// The [properties] table of a local file.
pub fn table(text: &str) -> Result<toml::Table> {
    match document(text)?.remove("properties") {
        Some(toml::Value::Table(rules)) => Ok(rules),
        _ => Err(invalid!("Expected a single [properties] table")),
    }
}

/// A local TOML file as a table. An error names the line.
pub fn toml(text: &str) -> Result<toml::Table> {
    text.parse().map_err(|err: toml::de::Error| {
        let before = err.span().and_then(|span| text.get(..span.start)).unwrap_or_default();
        invalid!("Invalid TOML in line {}. {}", before.matches('\n').count() + 1, err.message().replace('\n', " "))
    })
}

/// The whole local file, after checking its top level.
pub fn document(text: &str) -> Result<toml::Table> {
    let mut whole = toml(text)?;
    // Who only proves something about a contract needs no rule in the file.
    if ["contracts", "library", "model"].iter().chain(&LISTS).any(|name| whole.contains_key(*name)) {
        whole.entry("properties").or_insert_with(|| toml::Table::new().into());
    }
    let tables = ["contracts", "library", "model", "properties"];
    let known = whole.keys().all(|name| tables.iter().chain(&LISTS).any(|known| known == name));
    let lists = LISTS.iter().filter_map(|name| whole.get(*name)).all(toml::Value::is_array);
    let Some(rules) = whole.get("properties").and_then(toml::Value::as_table).filter(|_| known && lists) else {
        return Err(invalid!(
            "Expected a single [properties] table, with optional lists of proofs and indexers above it and optional \
             tables [[replaced]] and [[places]] below it"
        ));
    };
    // A project can begin without a rule. What needs one says so.
    if !rules.is_empty() {
        validate_names(rules.keys())?;
    }
    Ok(whole)
}

/// What a local file can have for a document beside the rules.
const LISTS: [&str; 4] = ["indexers", "places", "proofs", "replaced"];
/// The kind that takes a replacement back.
const WITHDRAWN: &str = "withdrawn";

/// What a local file says for a document beside the rules. No list is something else than an empty one.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Said {
    pub indexers: Option<Vec<String>>,
    pub places: Option<Vec<Place>>,
    /// The CIDs of proofs that somebody has published.
    pub proofs: Vec<String>,
    pub replaced: Vec<Replaced>,
    pub withdrawn: Vec<String>,
}

/// The rows of a list of tables. `only` are the keys that they can have.
fn rows<'a>(whole: &'a toml::Table, name: &str, only: &[&str]) -> Result<Vec<&'a toml::Table>> {
    let rows = whole.get(name).and_then(toml::Value::as_array).into_iter().flatten();
    let row = |row: &'a toml::Value| {
        let row = row.as_table().filter(|row| row.keys().all(|key| only.contains(&key.as_str())));
        row.ok_or_else(|| invalid!("Expected tables [[{name}]] with {}", only.join(", ")))
    };
    rows.map(row).collect()
}

/// A word in a row. An error names the row, because a wrong type must not look like a missing word.
fn field(row: &toml::Table, list: &str, name: &str) -> Result<Option<String>> {
    let text = |value: &toml::Value| value.as_str().map(String::from);
    let wrong = || invalid!("Expected a text as {name} in [[{list}]]");
    row.get(name).map(|value| text(value).ok_or_else(wrong)).transpose()
}

fn needed(row: &toml::Table, list: &str, name: &str) -> Result<String> {
    field(row, list, name)?.ok_or_else(|| invalid!("A table [[{list}]] lacks {name}"))
}

/// The tables [[places]] of a local file, in the order of a document. None if there is no such list. A row that cannot be
/// read is an error, because it could speak against a verdict.
fn listed(whole: &toml::Table) -> Result<Option<Vec<Place>>> {
    let Some(rows) = whole.get("places").and_then(toml::Value::as_array) else { return Ok(None) };
    let places = rows.iter().enumerate().map(|(at, row)| {
        let number = at + 1;
        place(row).ok_or_else(|| {
            invalid!(
                "Row {number} of places: Expected [[places]] with chain and from, a Unix time, and optionally fork, model \
                 and reason"
            )
        })
    });
    let wrong = |err: Error| invalid!("Invalid places in the file. {}", err.text);
    Place::sorted(places.collect::<Result<_>>().map_err(wrong)?).map(Some).map_err(wrong)
}

/// Everything that a local file says for a document beside the rules.
fn said(whole: &toml::Table) -> Result<Said> {
    const LIST: &str = "replaced";
    let texts = |name: &str| -> Result<Vec<String>> {
        let values = whole.get(name).and_then(toml::Value::as_array).into_iter().flatten();
        let text = |value: &toml::Value| value.as_str().map(String::from);
        values.map(|value| text(value).ok_or_else(|| invalid!("Expected {name} = [\"…\"]"))).collect()
    };
    let proofs = texts("proofs")?;
    need!(proofs.iter().all(|key| valid(key, Codec::Raw)), "Expected the CIDs of published proofs in proofs");
    let indexers = whole.contains_key("indexers").then(|| texts("indexers")).transpose()?;
    need!(
        indexers.iter().flatten().all(|address| document::is_address(address)),
        "Expected HTTPS addresses in small letters without a path in indexers, like https://index.example.org"
    );
    let mut result = Said { indexers, places: listed(whole)?, proofs, ..Said::default() };
    for row in rows(whole, LIST, &["old", "by", "kind", "reason"])? {
        let (old, kind) = (needed(row, LIST, "old")?, needed(row, LIST, "kind")?);
        let known = result.replaced.iter().any(|row| row.old == old) || result.withdrawn.contains(&old);
        need!(!known, "There are two tables [[{LIST}]] for {old}");
        if kind == WITHDRAWN {
            need!(row.len() == 2, "A table [[{LIST}]] with the kind {WITHDRAWN} has only old and kind");
            result.withdrawn.push(old);
            continue;
        }
        need!(kind == document::OUTDATED || kind == "wrong", "The kind in [[{LIST}]] is outdated, wrong or withdrawn");
        let row = Replaced {
            old,
            by: field(row, LIST, "by")?,
            kind,
            reason: needed(row, LIST, "reason")?,
            others: document::Others::new(),
        };
        row.check()?;
        result.replaced.push(row);
    }
    Ok(result)
}

/// What a local file can say about a published rule beside its CID.
pub const EXTRA: &str = "source, names, summary, fail and details";

pub fn published_key(name: &str) -> bool {
    ["cid", "names", "source"].contains(&name) || TEXT.iter().any(|(text, _)| *text == name)
}

/// Descriptions by name, and what the file says beside the rules.
pub type Extras = (BTreeMap<String, Note>, Said);

/// The descriptions in a local file, for any kind of entry, and what it says for a document beside the rules.
pub fn extras(path: &Path) -> Result<Extras> {
    let whole = document(&read_text(path)?)?;
    // Catalog::new rejects the empty text that stands for a value of another type.
    let text = |value: &toml::Value| value.as_str().unwrap_or_default().to_string();
    let rules = whole.get("properties").and_then(toml::Value::as_table).into_iter().flatten();
    let notes = rules.filter_map(|(label, value)| {
        let value = value.as_table()?;
        let note: Note =
            TEXT.iter().filter_map(|(name, _)| Some((name.to_string(), text(value.get(*name)?)))).collect();
        (!note.is_empty()).then(|| (label.clone(), note))
    });
    Ok((notes.collect(), said(&whole)?))
}

/// The places in a local file: which model describes a chain from when on, in the words of whoever wrote the file. They
/// also serve models and chains of a project alone, which no publisher knows.
pub fn places(path: &Path) -> Result<Vec<Place>> {
    Ok(listed(&document(&read_text(path)?)?)?.unwrap_or_default())
}

fn place(row: &toml::Value) -> Option<Place> {
    let fields = row.as_table()?;
    let known = |name: &String| ["chain", "fork", "from", "model", "reason"].contains(&name.as_str());
    let text = |name: &str| match fields.get(name) {
        None => Some(None),
        Some(value) => value.as_str().map(|text| Some(text.to_string())),
    };
    fields.keys().all(known).then_some(Place {
        chain: text("chain")??,
        from: fields.get("from")?.as_integer()?.try_into().ok()?,
        fork: text("fork")?,
        model: text("model")?,
        reason: text("reason")?,
        ..Place::default()
    })
}

/// The names that an entry of a local file has for its rule. Catalog::new and Form reject the empty text that stands for
/// a value of another type.
pub fn names(entry: &toml::Value) -> Option<String> {
    entry.as_table()?.get("names").map(|key| key.as_str().unwrap_or_default().into())
}

/// Refuse what is neither a domain nor the CID of a root.
fn check_source(source: &str) -> Result {
    if root::is_key(source) { Ok(()) } else { domains::name(source).map(drop) }
}

/// The domain that an entry of a local file was saved from, or the CID of the root.
pub fn source<'a>(label: &str, source: &'a toml::Value) -> Result<&'a str> {
    let source = source.as_str().unwrap_or_default();
    check_source(source)
        .map_err(|err| invalid!("Expected a domain or the CID of a document as the source of {label}. {err}"))?;
    Ok(source)
}

/// The domains and roots that the published rules in a local file were saved from, by their names there. A project can
/// have them beside Lean files and contracts.
pub fn sources(path: &Path) -> Result<BTreeMap<String, String>> {
    let rules = table(&read_text(path)?)?;
    let saved = rules.iter().filter_map(|(label, value)| Some((label, value.get("source")?)));
    saved.map(|(label, source)| Ok((label.clone(), self::source(label, source)?.into()))).collect()
}

/// Fixed CIDs and the domains and roots they came from.
type Local = (BTreeMap<String, String>, BTreeMap<String, String>);

pub fn parse(text: &str) -> Result<Local> {
    let found = choices(table(text)?)?;
    validate(&found.0)?;
    Ok(found)
}

fn choices(rules: toml::Table) -> Result<Local> {
    let (mut entries, mut sources) = Local::default();
    for (label, mut value) in rules {
        if let toml::Value::Table(mut fields) = value {
            let known = |name: &String| published_key(name) && name != "cid";
            let Some(key) = fields.remove("cid").filter(|_| fields.keys().all(known)) else {
                return Err(invalid!("Expected cid, and optionally {EXTRA} for {label}"));
            };
            if let Some(source) = fields.remove("source") {
                sources.insert(label.clone(), self::source(&label, &source)?.into());
            }
            value = key;
        }
        entries.insert(label, value.as_str().unwrap_or_default().into());
    }
    Ok((entries, sources))
}

/// Whether an entry of a local file is a rule in a Lean file of the project.
pub fn own(entry: &toml::Value) -> bool {
    match entry {
        toml::Value::String(name) => name.ends_with(".lean"),
        toml::Value::Table(fields) => fields.contains_key("file"),
        _ => false,
    }
}

/// The published rules in a local file. A project can have them beside rules of its own and contracts.
pub fn saved(path: &Path) -> Result<Local> {
    published(&found(path)?)
}

fn published(text: &str) -> Result<Local> {
    let found = choices(table(text)?.into_iter().filter(|(_, entry)| !own(entry)).collect())?;
    if !found.0.is_empty() {
        validate(&found.0)?;
    }
    Ok(found)
}

fn found(path: &Path) -> Result<String> {
    need!(
        path != Path::new(FILE) || path.exists(),
        "No ethotype.toml in this directory. Browse with ethotype list DOMAIN, save a choice with \
         ethotype add DOMAIN/NAME, or create a project with ethotype init"
    );
    read_text(path)
}

pub fn local(path: &Path) -> Result<Local> {
    parse(&found(path)?)
}

/// Everything in a local file with published rules, or None in place of the rules if it says nothing about them.
pub fn whole(path: &Path) -> Result<(Option<Catalog>, Said)> {
    let says = toml(&read_text(path)?)?.contains_key("properties");
    let rules = if says { Some(described(path)?) } else { None };
    Ok((rules, extras(path)?.1))
}

/// A local file with fixed CIDs as a catalog.
pub fn described(path: &Path) -> Result<Catalog> {
    describe(path, local(path)?.0)
}

fn describe(path: &Path, entries: BTreeMap<String, String>) -> Result<Catalog> {
    let (mut notes, _) = extras(path)?;
    notes.retain(|label, _| entries.contains_key(label));
    let names = table(&read_text(path)?)?.into_iter().filter_map(|(label, value)| Some((label, names(&value)?)));
    let names = names.filter(|(label, _)| entries.contains_key(label)).collect();
    Catalog::new(entries, notes, names)
}

/// The CID of the published rule with this name in a local file, if there is one. What the file says about it and where
/// proofs are is known to this command from then on.
pub fn chosen(path: &Path, label: &str) -> Result<Option<String>> {
    let (entries, _) = saved(path)?;
    let Some(key) = entries.get(label).cloned() else { return Ok(None) };
    library::saw(FILE, Some(&describe(path, entries)?), &extras(path)?.1.proofs);
    Ok(Some(key))
}

/// Save a choice from a domain or a root, or replace its CID with update. Names fit one rule only, so those of the old
/// one give way to `names`, if there are any for the new one. Everything else in the file stays as it is.
pub fn edit(path: &Path, source: &str, label: &str, key: &str, names: Option<&str>, update: bool) -> Result {
    check_source(source)?;
    need!(!path.is_symlink(), "Refusing to edit a symlink");
    let old = if path.exists() { Some(read_text(path)?) } else { None };
    let mut sheet = Sheet { text: old.clone().unwrap_or("[properties]\n".into()) };
    let (mut entries, _) = published(&sheet.text)?;
    entries.insert(label.into(), key.into());
    validate(&entries)?;
    if update {
        sheet.update(label, key, source, names)?;
    } else {
        need!(!table(&sheet.text)?.contains_key(label), "{label} already exists in {FILE}");
        sheet.rule(label, key, Some(source), None)?;
    }
    // What somebody has chosen for himself is nobody else's business.
    sheet.save(path, old.as_deref(), sys::PRIVATE)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::cid, identity::property_id, models::Rule, world::fake::Fake};
    use std::{fs, os::unix::fs::PermissionsExt};

    const TERM: &str = "ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";
    const DOMAIN: &str = "example.org";

    fn first() -> String {
        property_id(&Rule::plain(TERM)).unwrap()
    }

    fn next() -> String {
        property_id(&Rule::plain(TERM.replace("True", "False"))).unwrap()
    }

    fn map<const N: usize>(entries: [(&str, &str); N]) -> BTreeMap<String, String> {
        entries.into_iter().map(|(name, value)| (name.into(), value.into())).collect()
    }

    fn plain(entries: BTreeMap<String, String>) -> Catalog {
        Catalog { entries, ..Catalog::default() }
    }

    /// 239 long names and two shorter ones fill the JSON budget.
    fn many(count: usize) -> BTreeMap<String, String> {
        (0..count).map(|i| (format!("x{i}"), first())).collect()
    }

    #[test]
    fn strict_catalog() {
        let key = first();
        let long = "x".repeat(64);
        for name in ["-x", "test/name", "x\n", "X", "", &long, &key] {
            assert!(validate(&map([(name, &key)])).is_err(), "{name:?}");
        }
        assert!(validate(&BTreeMap::new()).is_err());
        assert!(validate(&map([("x", "not a CID")])).is_err());
        assert!(validate(&map([("x", "Rule.lean")])).unwrap_err().text.contains("your own project"));
        assert!(validate(&map([("x", &cid(b"raw", Codec::Raw))])).is_err());
        let raw = plain(map([("x", &key)])).raw();
        assert_eq!(decode(&raw).unwrap(), plain(map([("x", &key)])));
        let text = String::from_utf8(raw.clone()).unwrap();
        let expected = format!("{{\"format\":\"pcc-catalog-v1\",\"properties\":{{\"x\":{{\"cid\":\"{key}\"}}}}}}");
        assert_eq!(text, expected);
        let rule = format!("\"x\":{{\"cid\":\"{key}\"}}");
        for bad in [
            text.clone() + "\n",
            text.replace(&rule, &format!("{rule},{rule}")),
            text.replace(&rule, ""),
            text.replace(&rule, "\"x\":1"),
            text.replace(&rule, &format!("\"x\":\"{key}\"")),
            // A root says where proofs are.
            text.replace("\"properties\"", "\"indexes\":[],\"properties\""),
            // Names and CIDs alone are no catalog.
            format!("{{\"x\":\"{key}\"}}"),
            "[]".into(),
            "{}".into(),
            "null".into(),
        ] {
            assert!(decode(bad.as_bytes()).is_err(), "{bad}");
        }
    }

    #[test]
    fn names_of_a_fixed_root() {
        let world = Fake::new();
        let source = world.root(&plain(map([("exit", &first())])), &[]);
        assert_eq!(lookup(&world, &format!("{source}/exit"), false).unwrap(), first());
        assert_eq!(world.err.take(), format!("property exit {}\n", first()));
        assert_eq!(lookup(&world, &first(), false).unwrap(), first());
        let err = lookup(&world, &format!("{source}/exitt"), false).unwrap_err();
        assert_eq!(err.text, format!("No property named exitt in {source}. Did you mean exit?"));
        let err = lookup(&world, "exit", false).unwrap_err();
        assert!(err.text.contains("DOMAIN/exit") && err.text.contains("ethotype add"), "{err}");
        assert!(lookup(&world, "a/b/c", false).is_err());
        // A catalog alone is no source, and a root without rules has none.
        let alone = world.block(&plain(map([("exit", &first())])).raw(), Codec::Raw);
        let err = lookup(&world, &format!("{alone}/exit"), false).unwrap_err().text;
        assert!(err.starts_with("This is the CID of a catalog. Use the CID of the root that names it"), "{err}");
        let root = root::Root { notices: Some(alone), ..root::Root::default() };
        let source = world.block(&root.raw().unwrap(), Codec::Raw);
        assert_eq!(load(&world, Some(&source), false).unwrap_err().text, format!("{source} publishes no rules"));
    }

    #[test]
    fn a_stale_cache_never_answers_a_lookup() {
        let mut world = Fake::new();
        let cache = world.folder.path().join("cache");
        library::start(Some(cache));
        let source = world.root(&plain(map([("exit", &first())])), &[]);
        world.domains.insert(DOMAIN.into(), source);
        assert_eq!(lookup(&world, "example.org/exit", false).unwrap(), first());
        assert!(library::overview().catalogs.contains_key(DOMAIN));
        world.domains.clear();
        assert_eq!(lookup(&world, "example.org/exit", false).unwrap_err().text, "offline");
    }

    #[test]
    fn descriptions() {
        let key = first();
        let note = map([("summary", "Can the owner leave?"), ("details", "Within 48 hours.")]);
        let exit = || map([("exit", &key)]);
        let notes = |note: &Note| BTreeMap::from([("exit".to_string(), note.clone())]);
        let entries = map([("exit", &key), ("other", &next())]);
        let none = BTreeMap::new;
        let whole = Catalog::new(entries, notes(&note), none()).unwrap();
        let raw = String::from_utf8(whole.raw()).unwrap();
        assert_eq!(decode(raw.as_bytes()).unwrap(), whole);
        assert!(raw.contains("\"format\":\"pcc-catalog-v1\""));
        // A rule can have every name, also those of the fields.
        for name in ["exit", "format", "properties", "cid"] {
            let known = plain(map([(name, &key)]));
            assert_eq!(decode(&known.raw()).unwrap(), known);
        }
        let long = "é".repeat(160);
        assert!(Catalog::new(exit(), notes(&map([("summary", &long)])), none()).is_ok());
        for bad in ["", &format!("{long}é"), "two\nlines", "\x1b[31mred", "\u{202e}back"] {
            assert!(Catalog::new(exit(), notes(&map([("summary", bad)])), none()).is_err(), "{bad:?}");
        }
        for notes in [
            BTreeMap::from([("gone".to_string(), note.clone())]),
            notes(&Note::new()),
            notes(&map([("verdict", "PASS")])),
        ] {
            assert!(Catalog::new(exit(), notes.clone(), none()).is_err(), "{notes:?}");
        }
        for (old, new) in [
            ("pcc-catalog-v1", "pcc-catalog-v2"),
            ("\"cid\"", "\"key\""),
            ("\"properties\":{", "\"properties\": {"),
            ("\"Can the owner leave?\"", "7"),
            ("\"Can the owner leave?\"", "null"),
        ] {
            assert!(raw.contains(old), "{old}");
            assert!(decode(raw.replace(old, new).as_bytes()).is_err(), "{old}");
        }
    }

    #[test]
    fn names_are_beside_the_rule() {
        let (key, names) = (first(), cid(b"names", Codec::Raw));
        let made =
            |label: &str, names: &str| Catalog::new(map([("exit", &key)]), BTreeMap::new(), map([(label, names)]));
        let known = made("exit", &names).unwrap();
        let raw = String::from_utf8(known.raw()).unwrap();
        assert!(raw.contains(&format!("{{\"exit\":{{\"cid\":\"{key}\",\"names\":\"{names}\"}}}}")), "{raw}");
        assert_eq!(decode(raw.as_bytes()).unwrap(), known);
        for (label, names) in [("gone", names.as_str()), ("exit", &key), ("exit", "")] {
            assert!(made(label, names).is_err(), "{label} {names}");
        }
        for new in ["1", "null", "\"\"", &format!("\"{key}\"")] {
            assert!(decode(raw.replace(&format!("\"{names}\""), new).as_bytes()).is_err(), "{new}");
        }
    }

    #[test]
    fn local_files() {
        let (key, proof, names) = (first(), cid(b"proof", Codec::Raw), cid(b"names", Codec::Raw));
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let text = format!(
            "proofs = [\"{proof}\"]\r\n[properties]\r\nplain = \"{}\"\r\n\
             exit = {{ cid = \"{key}\", source = \"example.org\", names = \"{names}\", \
             summary = \"Leave?\" }}\r\n",
            next()
        );
        fs::write(&path, &text).unwrap();
        let notes = BTreeMap::from([("exit".to_string(), map([("summary", "Leave?")]))]);
        let entries = map([("plain", &next()), ("exit", &key)]);
        let known = Catalog { entries, notes, names: map([("exit", &names)]) };
        assert_eq!(described(&path).unwrap(), known);
        assert_eq!(extras(&path).unwrap().1, Said { proofs: vec![proof], ..Said::default() });
        // The new CID keeps the rest of the file. Only the names of the old rule do not fit it.
        let other = cid(b"other names", Codec::Raw);
        edit(&path, DOMAIN, "exit", &next(), Some(&other), true).unwrap();
        let changed = text.replace(&key, &next()).replace(&names, &other).replace("\r\n", "\n");
        assert_eq!(fs::read_to_string(&path).unwrap(), changed);
        assert_eq!(described(&path).unwrap().notes, known.notes);
        for bad in [
            "",
            "[properties]\n",
            "x = 1\n[properties]\na = \"KEY\"\n",
            "proofs = 1\n[properties]\na = \"KEY\"\n",
            "indexes = []\n[properties]\na = \"KEY\"\n",
            "[properties]\na = \"KEY\"\na = \"KEY\"\n",
            "[properties]\na = \"KEY\"\n[other]\n",
            "[properties]\na = 1\n",
            "[properties]\na = { source = \"example.org\" }\n",
            "[properties]\na = { cid = \"KEY\", other = 1 }\n",
            "[properties]\na = { cid = \"KEY\", source = 1 }\n",
            "[properties]\na = { cid = \"KEY\", source = \"Example.org\" }\n",
            "[properties]\na = { cid = \"KEY\", source = \"KEY/a\" }\n",
            "[[properties]]\na = \"KEY\"\n",
        ] {
            assert!(parse(&bad.replace("KEY", &key)).is_err(), "{bad}");
        }
        for bad in ["summary = 1", "fail = \"\"", "details = [\"x\"]", "names = 1", "names = \"x\""] {
            fs::write(&path, format!("[properties]\na = {{ cid = \"{key}\", {bad} }}\n")).unwrap();
            assert!(described(&path).is_err(), "{bad}");
        }
    }

    /// What a file can say for a document beside the rules.
    #[test]
    fn more_than_rules() {
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let (key, model, proof) = (first(), next(), cid(b"proof", Codec::Raw));
        let read = |text: &str| {
            let text = text.replace("KEY", &key).replace("MODEL", &model).replace("PROOF", &proof);
            fs::write(&path, text).unwrap();
            whole(&path)
        };
        let (rules, said) = read(
            "proofs = [\"PROOF\"]\nindexers = [\"https://index.example.org\"]\n[properties]\na = \"MODEL\"\n\
             [[replaced]]\nold = \"KEY\"\nby = \"MODEL\"\nkind = \"wrong\"\nreason = \"It ignores fees.\"\n\
             [[replaced]]\nold = \"v4.37.1\"\nkind = \"withdrawn\"\n\
             [[places]]\nchain = \"eip155:1\"\nfrom = 20\nreason = \"New instructions.\"\n\
             [[places]]\nchain = \"eip155:1\"\nfrom = 10\nfork = \"0x07c9462e\"\nmodel = \"MODEL\"\n",
        )
        .unwrap();
        assert_eq!(rules.unwrap().entries, map([("a", &model)]));
        assert_eq!((said.proofs, said.withdrawn), (vec![proof.clone()], vec!["v4.37.1".to_string()]));
        assert_eq!(said.indexers.unwrap(), ["https://index.example.org"]);
        let row = &said.replaced[0];
        assert_eq!((&row.old, row.by.as_ref(), row.is_wrong()), (&key, Some(&model), true));
        // In the order of a document, whatever the order in the file.
        let places = said.places.unwrap();
        assert_eq!(places.iter().map(|place| place.from).collect::<Vec<_>>(), [10, 20]);
        assert_eq!((places[0].model.as_ref(), places[1].model.as_ref()), (Some(&model), None));
        // Nothing about something is not the same as an empty list of it. A file for ethotype.eth has no rules.
        let (rules, said) = read("[properties]\na = \"KEY\"\n").unwrap();
        assert_eq!((rules.is_some(), said), (true, Said::default()));
        let (rules, said) = read("indexers = []\nplaces = []\n").unwrap();
        assert!(rules.is_none() && said.indexers == Some(vec![]) && said.places == Some(vec![]));
        for (bad, why) in [
            ("proofs = [\"MODEL\"]", "CIDs of published proofs"),
            ("proofs = [1]", "Expected proofs"),
            ("proofs = \"PROOF\"", "[properties]"),
            ("indexers = [\"http://index.example.org\"]", "HTTPS addresses"),
            ("indexers = [\"https://index.example.org/\"]", "HTTPS addresses"),
            ("[[replaced]]\nold = \"KEY\"\nkind = \"wrong\"", "lacks reason"),
            ("[[replaced]]\nold = \"KEY\"\nreason = \"x\"", "lacks kind"),
            ("[[replaced]]\nold = \"KEY\"\nkind = \"bad\"\nreason = \"x\"", "outdated, wrong or withdrawn"),
            ("[[replaced]]\nold = \"KEY\"\nkind = \"withdrawn\"\nreason = \"x\"", "only old and kind"),
            ("[[replaced]]\nold = \"KEY\"\nkind = 1\nreason = \"x\"", "a text as kind"),
            ("[[replaced]]\nold = \"KEY\"\nto = \"MODEL\"", "with old, by, kind, reason"),
            ("[[places]]\nchain = \"eip155:1\"", "chain and from"),
            ("[[places]]\nchain = \"eip155:1\"\nfrom = -1", "chain and from"),
            ("[[places]]\nchain = \"1\"\nfrom = 0\nmodel = \"MODEL\"", "chain"),
            ("[[places]]\nchain = \"eip155:1\"\nfrom = 0\nmodel = \"PROOF\"", "model"),
        ] {
            let err = read(bad).unwrap_err().text;
            assert!(err.contains(why), "{bad}: {err}");
        }
        let twice = "[[replaced]]\nold = \"KEY\"\nkind = \"withdrawn\"\n";
        assert!(read(&twice.repeat(2)).unwrap_err().text.contains("There are two tables [[replaced]]"));
        let twice = "[[places]]\nchain = \"eip155:1\"\nfrom = 1\nmodel = \"MODEL\"\n";
        assert!(read(&twice.repeat(2)).is_err());
    }

    #[test]
    fn local_places() {
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let (key, model) = (first(), cid(b"model", Codec::Dag));
        let read = |text: &str| {
            fs::write(&path, text).unwrap();
            places(&path)
        };
        let begin = format!("[[places]]\nchain = \"eip155:31337\"\nfrom = 0\nmodel = \"{model}\"\n");
        let end = "[[places]]\nchain = \"eip155:31337\"\nfrom = 9\nfork = \"0x07c9462e\"\nreason = \"A test.\"\n";
        let chain = "eip155:31337".to_string();
        let expected = [
            Place { chain: chain.clone(), model: Some(model.clone()), ..Place::default() },
            Place {
                chain,
                from: 9,
                fork: Some("0x07c9462e".into()),
                reason: Some("A test.".into()),
                ..Place::default()
            },
        ];
        // The order in the file says nothing. A file can have places alone, or beside rules and contracts.
        assert_eq!(read(&format!("{end}\n{begin}")).unwrap(), expected);
        let rules = format!("proofs = []\n[properties]\na = \"{key}\"\n\n");
        assert_eq!(read(&format!("{rules}{begin}{end}")).unwrap(), expected);
        assert_eq!(described(&path).unwrap().entries, map([("a", &key)]));
        // A choice that is saved later leaves them as they are.
        edit(&path, DOMAIN, "exit", &next(), None, false).unwrap();
        edit(&path, DOMAIN, "exit", &key, None, true).unwrap();
        assert_eq!(places(&path).unwrap(), expected);
        read(&begin).unwrap();
        edit(&path, DOMAIN, "exit", &key, None, false).unwrap();
        assert_eq!((places(&path).unwrap(), local(&path).unwrap().0), (expected[..1].to_vec(), map([("exit", &key)])));
        for none in [&rules, "places = []\n"] {
            assert_eq!(read(none).unwrap(), []);
        }
        for (old, new, why) in [
            ("from = 0", "from = 0.5", "Row 1 of places: Expected [[places]] with chain and from"),
            ("from = 0", "from = \"0\"", "Row 1 of places: Expected"),
            ("from = 0", "from = -1", "Row 1 of places: Expected"),
            ("from = 0", "from = 2027-01-26T00:00:00Z", "Row 1 of places: Expected"),
            ("from = 0\n", "", "Row 1 of places: Expected"),
            ("from = 0", "from = 253402300800", "Row 1 of places: from must be a Unix time before the year 10000"),
            ("chain = \"eip155:31337\"\n", "", "Row 1 of places: Expected"),
            ("\"eip155:31337\"", "31337", "Row 1 of places: Expected"),
            ("\"eip155:31337\"", "\"31337\"", "Row 1 of places: chain must be written as in CAIP-2"),
            ("from = 0", "from = 0\nuntil = 9", "Row 1 of places: Expected"),
            ("from = 0", "from = 0\nfork = 7", "Row 1 of places: Expected"),
            ("from = 0", "from = 0\nfork = \"prague\"", "Row 1 of places: fork must be a fork ID"),
            ("from = 0", "from = 0\nreason = \"\"", "Row 1 of places: reason must be one line"),
            (&*model, &*cid(b"model", Codec::Raw), "Row 1 of places: model must link a dag-cbor block"),
            ("from = 0", "from = 9", "Row 2 of places: It has another fork than the row before"),
            ("[[places]]", "[[place]]", "Expected a single [properties] table"),
            ("[[places]]", "[places]", "Expected a single [properties] table"),
            ("[[places]]", "[[places]", "Invalid TOML in line 1"),
        ] {
            let text = begin.replace(old, new);
            assert_ne!(text, begin);
            let more = if old == "from = 0" && new == "from = 9" { end } else { "" };
            let err = read(&(text + more)).unwrap_err().text;
            assert!(err.contains(why), "{new}: {err}");
        }
        let err = read(&format!("{begin}{begin}")).unwrap_err().text;
        assert_eq!(
            err,
            "Invalid places in the file. Row 2 of places: It is not in order, or the same one is there twice"
        );
        assert!(places(&world.folder.path().join("absent.toml")).is_err());
    }

    #[test]
    fn local_tracking() {
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let read = || fs::read_to_string(&path).unwrap();
        fs::write(&path, format!("# chosen locally\n[properties]\nfirst = \"{}\"\n", first())).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o640)).unwrap();
        edit(&path, DOMAIN, "second", &first(), None, false).unwrap();
        let saved = read();
        assert!(edit(&path, DOMAIN, "second", &next(), None, false).is_err());
        assert!(edit(&path, "other.org", "second", &next(), None, true).is_err());
        assert!(edit(&path, DOMAIN, "first", &next(), None, true).is_err());
        assert_eq!(read(), saved);
        edit(&path, DOMAIN, "second", &next(), None, true).unwrap();
        assert!(read().starts_with("# chosen locally\n"));
        assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o640);
        let expected = (map([("first", &first()), ("second", &next())]), map([("second", DOMAIN)]));
        assert_eq!(local(&path).unwrap(), expected);
        // Only the file itself is left, and only its owner can read a new one.
        assert_eq!(fs::read_dir(world.folder.path()).unwrap().count(), 1);
        // A choice can also come from a fixed root.
        let fixed = cid(b"root", Codec::Raw);
        edit(&path, &fixed, "third", &first(), None, false).unwrap();
        assert_eq!(local(&path).unwrap().1["third"], fixed);
        // Beside rules of the project's own and contracts, a published one is still a saved choice.
        world.file("Mine.lean", "");
        world.file("token.hex", "00");
        let contract = "\n[contracts.token]\ncode = \"token.hex\"\n";
        fs::write(&path, format!("[properties]\nmine = \"Mine.lean\"\n{contract}")).unwrap();
        assert_eq!(super::saved(&path).unwrap(), Local::default());
        edit(&path, DOMAIN, "exit", &first(), None, false).unwrap();
        edit(&path, DOMAIN, "exit", &next(), None, true).unwrap();
        let line = format!("exit = {{ cid = \"{}\", source = \"{DOMAIN}\" }}\n", next());
        assert_eq!(read(), format!("[properties]\nmine = \"Mine.lean\"\n{line}{contract}"));
        assert_eq!(super::saved(&path).unwrap(), (map([("exit", &next())]), map([("exit", DOMAIN)])));
        // Its words and names are there for ethotype show, and those of the project's own rules do not get in the way.
        let (names, words) = (cid(b"names", Codec::Raw), "summary = \"Leave?\"");
        let more = line.replace(" }", &format!(", names = \"{names}\", {words} }}"));
        let mine = format!("mine = {{ file = \"Mine.lean\", {words} }}");
        fs::write(&path, format!("[properties]\n{mine}\n{more}{contract}")).unwrap();
        assert_eq!((chosen(&path, "mine").unwrap(), chosen(&path, "exit").unwrap()), (None, Some(next())));
        assert_eq!((library::names(&next()), library::about(&next()).unwrap().0), (Some(names), FILE.into()));
        for (label, reason) in [("mine", "mine already exists"), ("token", "Cannot safely edit")] {
            assert!(edit(&path, DOMAIN, label, &first(), None, false).unwrap_err().text.starts_with(reason));
        }
        let new = world.folder.path().join("new.toml");
        edit(&new, DOMAIN, "exit", &first(), None, false).unwrap();
        assert_eq!(fs::metadata(&new).unwrap().permissions().mode() & 0o777, 0o600);
        let link = world.folder.path().join("link.toml");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        assert!(edit(&link, DOMAIN, "third", &first(), None, false).is_err());
    }

    #[test]
    fn entries_that_cannot_be_edited_stay_as_they_are() {
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        // The same choice in another notation, and a table that would swallow a new line.
        for (text, update, reason) in [
            (format!("[properties.exit]\ncid = \"{}\"\nsource = \"{DOMAIN}\"\n", first()), true, "Cannot safely edit"),
            (format!("properties.first = \"{}\"\n", first()), false, "Cannot safely edit"),
        ] {
            fs::write(&path, &text).unwrap();
            let err = edit(&path, DOMAIN, "exit", &next(), None, update).unwrap_err();
            assert!(err.text.starts_with(reason), "{err}");
            assert_eq!(fs::read_to_string(&path).unwrap(), text);
        }
    }

    #[test]
    fn budgets() {
        let (exact, over) = (many(limits::ENTRIES), many(limits::ENTRIES + 1));
        assert!(validate(&exact).is_ok());
        assert!(validate(&over).unwrap_err().text.contains("at most 8192 rules"));
        // A catalog of version 0.3 is never longer than this.
        assert!(decode(&plain(many(200)).raw()).is_ok());
        assert!(decode(&plain(exact.clone()).raw()).unwrap_err().text.contains("at most 32768 bytes"));
        let toml = |entries: &BTreeMap<String, String>| -> String {
            entries.keys().fold("[properties]\n".into(), |text, name| text + name + " = \"Rule.lean\"\n")
        };
        assert_eq!(table(&toml(&exact)).unwrap().len(), limits::ENTRIES);
        assert!(table(&toml(&over)).unwrap_err().text.contains("at most 8192 rules"));

        let exact = many(1000);
        let world = Fake::new();
        let path = world.folder.path().join(FILE);
        let line = |name: &String| format!("{name} = {{ cid = \"{}\", source = \"{DOMAIN}\" }}\n", first());
        let text = exact.keys().fold("[properties]\n".to_string(), |text, name| text + &line(name));
        fs::write(&path, &text).unwrap();
        let sources = exact.keys().map(|name| (name.clone(), DOMAIN.to_string())).collect();
        assert_eq!(local(&path).unwrap(), (exact, sources));
        // A choice that has no room leaves the file as it is.
        let near = format!("{text}#{}\n", " ".repeat(LOCAL_LIMIT - text.len() - 20));
        fs::write(&path, &near).unwrap();
        assert!(edit(&path, DOMAIN, "extra", &first(), None, false).unwrap_err().text.contains("256 KiB"));
        assert_eq!(fs::read_to_string(&path).unwrap(), near);
        fs::write(&path, format!("#{}", " ".repeat(LOCAL_LIMIT))).unwrap();
        assert!(local(&path).unwrap_err().text.contains("256 KiB"));
    }
}
