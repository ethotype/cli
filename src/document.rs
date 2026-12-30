//! The document of a publisher, `ethotype-document-v1`: one block with everything that a publisher can change. It says which rules
//! there are, what replaces a rule, which chain a model describes, what a model is called and where proofs are. Everything that it links is fixed.
//!
//! A document is read as a whole or not at all, so that nobody acts on half of what a publisher says. What it repeats of
//! a rule or a proof is only a copy, and whoever has the block compares the two. Nothing here reads from a network.
use crate::{
    catalog,
    cbor::{self, Value},
    composition,
    content::{self, Codec, binary, cid, hex, unhex, valid},
    display,
    error::{Error, Result},
    gateway, http, invalid, limits, need,
    notices::{self, utc},
    property_dag::Get,
};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    mem,
};

pub const FORMAT: &str = "ethotype-document-v1";
/// The format of a page, which has the older proofs of a document.
pub const PAGE: &str = "ethotype-page-v1";
/// Proofs in one list for the same rule and contract. Whoever checks tries one after the other.
pub const TRIES: usize = 4;
const PAGES: usize = 16;
const INDEXERS: usize = 8;
/// Bytes of the address of an indexer.
const ADDRESS: usize = 255;
/// A document with more bytes than this gives away its blocks and then its proofs, because every check reads all of it.
const FULL: usize = 262_144;
/// The kind of a replacement that lets a verdict stand.
pub const OUTDATED: &str = "outdated";
/// A chain whose forks are named as EIP-2124 does it. The number of the chain follows.
pub const ETHEREUM: &str = "eip155:";
/// What every reader calls the model without parts. No document gives this name to a model.
pub const CODE_ALONE: &str = "code-alone";
/// What a publisher says about a model, in characters: what it describes, what it leaves out, and more about it.
pub const ABOUT: [(&str, usize); 3] = [("summary", 160), ("gaps", 160), ("details", 1200)];

/// The entries that this version does not know. A reader ignores them. Whoever publishes a new document for the same name
/// keeps them.
pub type Others = BTreeMap<String, Value>;

/// Everything that a publisher says. The rows of a list are in order, and an empty list stands for none.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Document {
    pub rules: Vec<Rule>,
    pub replaced: Vec<Replaced>,
    pub places: Vec<Place>,
    pub models: Vec<Model>,
    pub proofs: Vec<Proof>,
    /// The CIDs of pages, in the order in which they are read.
    pub older: Vec<String>,
    /// The addresses of services that know more proofs, in the order in which they are asked.
    pub indexers: Vec<String>,
    /// Blocks that a reader would ask for next. They count only for a link with their hash.
    pub blocks: Vec<Vec<u8>>,
    pub others: Others,
}

/// Proofs for which a document has no room any more.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Page {
    pub proofs: Vec<Proof>,
    pub others: Others,
}

/// A rule under the name that its publisher gives it.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Rule {
    pub name: String,
    /// The CID of the rule.
    pub rule: String,
    /// A copy of the model that the rule links.
    pub model: String,
    /// What the publisher says about the rule. Nobody verifies it.
    pub summary: Option<String>,
    pub fail: Option<String>,
    pub details: Option<String>,
    /// The CID of the names of its definitions, types and variables.
    pub names: Option<String>,
    pub others: Others,
}

/// Something that should not be used any more.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Replaced {
    /// The CID of a rule or a model, or a program with its version, such as `lean:4.37.1`.
    pub old: String,
    /// The CID of the rule or model to use in its place.
    pub by: Option<String>,
    pub kind: String,
    pub reason: String,
    pub others: Others,
}

/// From when on a model describes a chain. It ends where the next row for this chain begins.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Place {
    /// The chain as in CAIP-2, such as `eip155:1`.
    pub chain: String,
    /// The Unix time of the first block.
    pub from: u64,
    /// The fork that begins then, as a node reports it.
    pub fork: Option<String>,
    /// None if nobody has described the chain from then on.
    pub model: Option<String>,
    pub reason: Option<String>,
    pub others: Others,
}

/// What a publisher calls a model and says about it. Each publisher speaks for itself, and nobody verifies the words.
/// They never change a verdict.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Model {
    /// The CID of the model.
    pub model: String,
    pub name: String,
    /// What the model describes.
    pub summary: Option<String>,
    /// What it leaves out.
    pub gaps: Option<String>,
    pub details: Option<String>,
    pub others: Others,
}

/// Where a proof is, and which question it is about. What it answers is only in the proof, and only Lean decides
/// whether that is true.
#[derive(Debug, Clone, PartialEq)]
pub struct Proof {
    /// The CID of the rule.
    pub rule: String,
    /// The SHA-256 of the contract in lowercase hex.
    pub contract: String,
    /// The CID of the proof.
    pub proof: String,
    pub library: Option<String>,
    /// The CID of the block with the code of the contract, if the publisher shares it.
    pub code: Option<String>,
    pub others: Others,
}

fn is_digest(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

fn text(value: Value) -> Option<String> {
    if let Value::Text(text) = value { Some(text) } else { None }
}

fn bytes(value: Value) -> Option<Vec<u8>> {
    if let Value::Bytes(data) = value { Some(data) } else { None }
}

fn link(value: Value) -> Option<String> {
    if let Value::Link(cid) = value { Some(content::text(&cid)) } else { None }
}

fn time(value: Value) -> Option<u64> {
    if let Value::Integer(time) = value { time.try_into().ok() } else { None }
}

fn to_text(text: &str) -> Value {
    Value::Text(text.into())
}

/// A link to this CID. Without a valid one there is nothing to link, and no block has such a link.
fn to_link(key: &str) -> Value {
    Value::Link(binary(key).unwrap_or_default())
}

/// None for an empty list, which a document leaves out.
fn to_list(values: impl IntoIterator<Item = Value>) -> Option<Value> {
    let values: Vec<_> = values.into_iter().collect();
    (!values.is_empty()).then_some(Value::List(values))
}

/// The entries of a map while it is read. Each known one is taken out, so the others are left at the end.
pub(crate) struct Entries(Others);

impl Entries {
    fn new(value: Value) -> Result<Self> {
        if let Value::Map(entries) = value { Ok(Self(entries)) } else { Err(invalid!("Expected a map with its keys")) }
    }

    fn maybe<T>(&mut self, name: &str, read: impl Fn(Value) -> Option<T>) -> Result<Option<T>> {
        let Some(value) = self.0.remove(name) else { return Ok(None) };
        read(value).map(Some).ok_or_else(|| invalid!("{name} has a value of the wrong type"))
    }

    fn take<T>(&mut self, name: &str, read: impl Fn(Value) -> Option<T>) -> Result<T> {
        self.maybe(name, read)?.ok_or_else(|| invalid!("{name} is missing"))
    }

    fn list<T>(&mut self, name: &str, read: impl Fn(Value) -> Option<T>) -> Result<Vec<T>> {
        let list = |value| if let Value::List(values) = value { Some(values) } else { None };
        let Some(values) = self.maybe(name, list)? else { return Ok(vec![]) };
        need!(!values.is_empty(), "{name} is empty. A list without rows is left out");
        let values: Option<Vec<T>> = values.into_iter().map(read).collect();
        values.ok_or_else(|| invalid!("{name} has a row of the wrong type"))
    }

    fn rows<T: Row>(&mut self) -> Result<Vec<T>> {
        let rows = self.list(T::LIST, Some)?.into_iter().enumerate();
        rows.map(|(at, row)| Self::new(row).and_then(T::read).map_err(|err| in_row::<T>(at, err))).collect()
    }

    fn format(&mut self, expected: &str) -> Result {
        let found = self.take("format", text)?;
        need!(found == expected, "Its format is {} and not {expected}", http::escaped(&found, 40));
        Ok(())
    }
}

/// A map with what this version knows and the others beside it.
fn map<const N: usize>(known: [(&str, Option<Value>); N], others: &Others) -> Result<Value> {
    let mut entries = others.clone();
    for (name, value) in known {
        need!(
            !entries.contains_key(name),
            "{name} is there twice, also among the keys that this version does not know"
        );
        entries.extend(value.map(|value| (name.to_string(), value)));
    }
    Ok(Value::Map(entries))
}

/// A row of a list that is in order.
pub(crate) trait Row: Sized {
    /// The key of the list in a document.
    const LIST: &'static str;
    fn read(entries: Entries) -> Result<Self>;
    fn value(&self) -> Result<Value>;
    fn check(&self) -> Result;
    /// What orders the rows. No two rows of a list are the same in it.
    fn order(&self) -> [Vec<u8>; 3];
}

fn in_row<T: Row>(at: usize, err: Error) -> Error {
    Error { text: format!("Row {} of {}: {}", at + 1, T::LIST, err.text), ..err }
}

fn values<T: Row>(rows: &[T]) -> Result<Option<Value>> {
    let values = rows.iter().enumerate().map(|(at, row)| row.value().map_err(|err| in_row::<T>(at, err)));
    Ok(to_list(values.collect::<Result<Vec<_>>>()?))
}

fn few(name: &str, count: usize, most: usize, what: &str) -> Result {
    need!(count <= most, "{name} is too long. {}", display::above(count as u64, most as u64, what));
    Ok(())
}

/// Check each row and their order.
fn check_rows<T: Row>(rows: &[T]) -> Result {
    few(T::LIST, rows.len(), limits::ENTRIES, "rows")?;
    let mut before = None;
    for (at, row) in rows.iter().enumerate() {
        row.check().map_err(|err| in_row::<T>(at, err))?;
        let order = Some(row.order());
        need!(before < order, "{}", in_row::<T>(at, invalid!("It is not in order, or the same one is there twice")));
        before = order;
    }
    Ok(())
}

fn check_link(name: &str, key: Option<&str>, codec: Codec) -> Result {
    need!(
        key.is_none_or(|key| valid(key, codec)),
        "{name} must link a {} block with a CID of version 1 and SHA-256",
        codec.name()
    );
    Ok(())
}

fn check_line(name: &str, line: Option<&str>, most: usize) -> Result {
    need!(
        line.is_none_or(|line| notices::one_line(line, most)),
        "{name} must be one line of 1 to {most} printable characters"
    );
    Ok(())
}

fn different<T: Ord>(values: &[T]) -> bool {
    values.iter().collect::<BTreeSet<_>>().len() == values.len()
}

impl Row for Rule {
    const LIST: &'static str = "rules";

    fn read(mut entries: Entries) -> Result<Self> {
        Ok(Self {
            name: entries.take("name", text)?,
            rule: entries.take("rule", link)?,
            model: entries.take("model", link)?,
            summary: entries.maybe("summary", text)?,
            fail: entries.maybe("fail", text)?,
            details: entries.maybe("details", text)?,
            names: entries.maybe("names", link)?,
            others: entries.0,
        })
    }

    fn value(&self) -> Result<Value> {
        let known = [
            ("name", Some(to_text(&self.name))),
            ("rule", Some(to_link(&self.rule))),
            ("model", Some(to_link(&self.model))),
            ("summary", self.summary.as_deref().map(to_text)),
            ("fail", self.fail.as_deref().map(to_text)),
            ("details", self.details.as_deref().map(to_text)),
            ("names", self.names.as_deref().map(to_link)),
        ];
        map(known, &self.others)
    }

    fn check(&self) -> Result {
        content::validate_name(&self.name)?;
        check_link("rule", Some(&self.rule), Codec::Dag)?;
        check_link("model", Some(&self.model), Codec::Dag)?;
        check_link("names", self.names.as_deref(), Codec::Raw)?;
        for (name, most) in catalog::TEXT {
            let line = match name {
                "summary" => &self.summary,
                "fail" => &self.fail,
                _ => &self.details,
            };
            check_line(name, line.as_deref(), most)?;
        }
        Ok(())
    }

    fn order(&self) -> [Vec<u8>; 3] {
        [self.name.clone().into(), vec![], vec![]]
    }
}

/// 1 to `most` small letters, digits, dots and hyphens.
fn is_plain(text: &str, most: usize) -> bool {
    (1..=most).contains(&text.len())
        && text.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || b".-".contains(&c))
}

/// A program that checks proofs and its version, such as `lean:4.37.1`.
fn is_program(text: &str) -> bool {
    text.split_once(':').is_some_and(|(name, version)| {
        is_plain(version, 64) && (1..=16).contains(&name.len()) && name.bytes().all(|c| c.is_ascii_lowercase())
    })
}

impl Row for Replaced {
    const LIST: &'static str = "replaced";

    fn read(mut entries: Entries) -> Result<Self> {
        Ok(Self {
            old: entries.take("old", text)?,
            by: entries.maybe("by", link)?,
            kind: entries.take("kind", text)?,
            reason: entries.take("reason", text)?,
            others: entries.0,
        })
    }

    fn value(&self) -> Result<Value> {
        let known = [
            ("old", Some(to_text(&self.old))),
            ("by", self.by.as_deref().map(to_link)),
            ("kind", Some(to_text(&self.kind))),
            ("reason", Some(to_text(&self.reason))),
        ];
        map(known, &self.others)
    }

    fn check(&self) -> Result {
        let program = is_program(&self.old);
        need!(
            program || valid(&self.old, Codec::Dag),
            "old must be the CID of a rule or a model, or a program with its version, like lean:4.37.1"
        );
        need!(!program || self.by.is_none(), "by is only for a rule or a model, and {} is a program", self.old);
        check_link("by", self.by.as_deref(), Codec::Dag)?;
        need!(
            content::slug(&self.kind) && self.kind.len() <= notices::KIND,
            "kind must be a word of at most {} characters, like wrong or outdated",
            notices::KIND
        );
        check_line("reason", Some(&self.reason), notices::REASON)
    }

    fn order(&self) -> [Vec<u8>; 3] {
        [self.old.clone().into(), vec![], vec![]]
    }
}

/// A namespace and a reference, as CAIP-2 writes them. The number of an Ethereum chain has one spelling.
fn is_chain(text: &str) -> bool {
    let number = |name: &str| !name.starts_with('0') && name.bytes().all(|c| c.is_ascii_digit());
    text.strip_prefix(ETHEREUM).is_none_or(number)
        && text.split_once(':').is_some_and(|(space, name)| {
            (3..=8).contains(&space.len())
                && space.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
                && (1..=32).contains(&name.len())
                && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-' || c == b'_')
        })
}

/// The number of a fork ID such as `0x07c9462e`, if it is written like that.
fn fork_number(text: &str) -> Option<u32> {
    let digits = text.strip_prefix("0x").filter(|digits| digits.len() == 8)?;
    let lower = digits.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'));
    u32::from_str_radix(digits, 16).ok().filter(|_| lower)
}

impl Row for Place {
    const LIST: &'static str = "places";

    fn read(mut entries: Entries) -> Result<Self> {
        Ok(Self {
            chain: entries.take("chain", text)?,
            from: entries.take("from", time)?,
            fork: entries.maybe("fork", text)?,
            model: entries.maybe("model", link)?,
            reason: entries.maybe("reason", text)?,
            others: entries.0,
        })
    }

    fn value(&self) -> Result<Value> {
        let known = [
            ("chain", Some(to_text(&self.chain))),
            ("from", Some(Value::Integer(self.from.into()))),
            ("fork", self.fork.as_deref().map(to_text)),
            ("model", self.model.as_deref().map(to_link)),
            ("reason", self.reason.as_deref().map(to_text)),
        ];
        map(known, &self.others)
    }

    fn check(&self) -> Result {
        need!(is_chain(&self.chain), "chain must be written as in CAIP-2, like eip155:1");
        need!(self.from <= notices::LAST_TIME, "from must be a Unix time before the year 10000");
        if let Some(fork) = &self.fork {
            let ethereum = self.chain.starts_with(ETHEREUM);
            need!(!ethereum || fork_number(fork).is_some(), "fork must be a fork ID like 0x07c9462e");
            need!(is_plain(fork, 32), "fork must be a word of 1 to 32 small letters, digits, dots and hyphens");
        }
        check_link("model", self.model.as_deref(), Codec::Dag)?;
        check_line("reason", self.reason.as_deref(), notices::REASON)
    }

    /// A row without a model comes first, because it has no bytes there.
    fn order(&self) -> [Vec<u8>; 3] {
        let model = self.model.as_deref().and_then(binary);
        [self.chain.clone().into(), self.from.to_be_bytes().into(), model.unwrap_or_default()]
    }
}

pub fn check_places(places: &[Place]) -> Result {
    check_rows(places)?;
    for (at, pair) in places.windows(2).enumerate() {
        need!(
            !pair[0].same_time(&pair[1]) || pair[0].fork == pair[1].fork,
            "{}",
            in_row::<Place>(at + 1, invalid!("It has another fork than the row before for the same chain and time"))
        );
    }
    Ok(())
}

impl Model {
    /// The texts by their keys, with the most characters that each can have.
    pub fn texts(&self) -> impl Iterator<Item = (&'static str, usize, Option<&str>)> {
        let texts = [&self.summary, &self.gaps, &self.details];
        ABOUT.into_iter().zip(texts).map(|((name, most), text)| (name, most, text.as_deref()))
    }

    /// Check the name and the texts. A row in a local file can do without the CID of its model.
    pub fn check_words(&self) -> Result {
        need!(content::validate_name(&self.name).is_ok(), "name must be a lowercase name like evm-osaka");
        // Otherwise somebody could give that name to a model with a machine.
        need!(
            self.name != CODE_ALONE,
            "name must not be {CODE_ALONE}, which every reader calls the model without parts"
        );
        self.texts().try_for_each(|(name, most, text)| check_line(name, text, most))
    }

    /// The name and the texts as a catalog keeps them.
    pub fn note(&self) -> catalog::Note {
        let texts = self.texts().filter_map(|(name, _, text)| Some((name.to_string(), text?.to_string())));
        texts.chain([("name".to_string(), self.name.clone())]).collect()
    }
}

impl Row for Model {
    const LIST: &'static str = "models";

    fn read(mut entries: Entries) -> Result<Self> {
        Ok(Self {
            model: entries.take("model", link)?,
            name: entries.take("name", text)?,
            summary: entries.maybe("summary", text)?,
            gaps: entries.maybe("gaps", text)?,
            details: entries.maybe("details", text)?,
            others: entries.0,
        })
    }

    fn value(&self) -> Result<Value> {
        let known = [
            ("model", Some(to_link(&self.model))),
            ("name", Some(to_text(&self.name))),
            ("summary", self.summary.as_deref().map(to_text)),
            ("gaps", self.gaps.as_deref().map(to_text)),
            ("details", self.details.as_deref().map(to_text)),
        ];
        map(known, &self.others)
    }

    fn check(&self) -> Result {
        check_link("model", Some(&self.model), Codec::Dag)?;
        self.check_words()
    }

    /// A document has one row for a model, so it cannot say two things about it.
    fn order(&self) -> [Vec<u8>; 3] {
        [binary(&self.model).unwrap_or_default(), vec![], vec![]]
    }
}

impl Row for Proof {
    const LIST: &'static str = "proofs";

    fn read(mut entries: Entries) -> Result<Self> {
        Ok(Self {
            rule: entries.take("rule", link)?,
            contract: entries.take("contract", |value| bytes(value).map(|digest| hex(&digest)))?,
            proof: entries.take("proof", link)?,
            library: entries.maybe("library", link)?,
            code: entries.maybe("code", link)?,
            others: entries.0,
        })
    }

    fn value(&self) -> Result<Value> {
        let known = [
            ("rule", Some(to_link(&self.rule))),
            ("contract", Some(Value::Bytes(unhex(self.contract.as_bytes()).unwrap_or_default()))),
            ("proof", Some(to_link(&self.proof))),
            ("library", self.library.as_deref().map(to_link)),
            ("code", self.code.as_deref().map(to_link)),
        ];
        map(known, &self.others)
    }

    fn check(&self) -> Result {
        check_link("rule", Some(&self.rule), Codec::Dag)?;
        need!(is_digest(&self.contract), "contract must be the SHA-256 of a contract");
        check_link("proof", Some(&self.proof), Codec::Raw)?;
        check_link("library", self.library.as_deref(), Codec::Dag)?;
        check_link("code", self.code.as_deref(), Codec::Raw)?;
        // The block with the code of a contract has the SHA-256 of the contract in its CID.
        let digest = self.code.as_deref().and_then(binary).map(|key| hex(&key[4..]));
        need!(digest.is_none_or(|digest| digest == self.contract), "code links something else than the contract");
        Ok(())
    }

    fn order(&self) -> [Vec<u8>; 3] {
        let [rule, proof] = [&self.rule, &self.proof].map(|key| binary(key).unwrap_or_default());
        [rule, self.contract.clone().into(), proof]
    }
}

fn check_proofs(proofs: &[Proof]) -> Result {
    check_rows(proofs)?;
    for (at, rows) in proofs.windows(TRIES + 1).enumerate() {
        let [first, last] = [&rows[0], &rows[TRIES]];
        need!(
            !last.is_about(&first.rule, &first.contract),
            "{}",
            in_row::<Proof>(at + TRIES, invalid!("There are more than {TRIES} proofs for this rule and contract"))
        );
    }
    Ok(())
}

fn check_size(raw: Vec<u8>) -> Result<Vec<u8>> {
    let most = limits::BLOCK;
    need!(
        raw.len() <= most,
        "It is too large for one block. {}",
        display::above(raw.len() as u64, most as u64, "bytes")
    );
    Ok(raw)
}

/// The error for a document that nobody may read or publish.
fn no_document(err: Error) -> Error {
    Error { text: format!("Invalid publisher document. {}", err.text), ..err }
}

fn no_page(err: Error) -> Error {
    Error { text: format!("Invalid page of proofs. {}", err.text), ..err }
}

/// Whether a block says that it is a document, right or wrong.
pub fn is_one(raw: &[u8]) -> bool {
    format(raw).as_deref() == Some(FORMAT)
}

/// The format that a DAG-CBOR block names.
pub fn format(raw: &[u8]) -> Option<String> {
    Entries::new(cbor::decode(raw).ok()?).ok()?.0.remove("format").and_then(text)
}

impl Document {
    /// Read a block. One wrong field makes the whole document wrong.
    pub fn decode(raw: &[u8]) -> Result<Self> {
        let read = || {
            few("The block", raw.len(), limits::BLOCK, "bytes")?;
            let document = Self::read(Entries::new(cbor::decode(raw)?)?)?;
            document.check()?;
            Ok(document)
        };
        read().map_err(no_document)
    }

    /// The block, if every reader accepts it.
    pub fn raw(&self) -> Result<Vec<u8>> {
        self.check().and_then(|()| check_size(self.encoded()?)).map_err(no_document)
    }

    fn read(mut entries: Entries) -> Result<Self> {
        entries.format(FORMAT)?;
        Ok(Self {
            rules: entries.rows()?,
            replaced: entries.rows()?,
            places: entries.rows()?,
            models: entries.rows()?,
            proofs: entries.rows()?,
            older: entries.list("older", link)?,
            indexers: entries.list("indexers", text)?,
            blocks: entries.list("blocks", bytes)?,
            others: entries.0,
        })
    }

    fn encoded(&self) -> Result<Vec<u8>> {
        let known = [
            ("format", Some(Value::Text(FORMAT.into()))),
            (Rule::LIST, values(&self.rules)?),
            (Replaced::LIST, values(&self.replaced)?),
            (Place::LIST, values(&self.places)?),
            (Model::LIST, values(&self.models)?),
            (Proof::LIST, values(&self.proofs)?),
            ("older", to_list(self.older.iter().map(|page| to_link(page)))),
            ("indexers", to_list(self.indexers.iter().map(|address| to_text(address)))),
            ("blocks", to_list(self.blocks.iter().cloned().map(Value::Bytes))),
        ];
        cbor::encode(&map(known, &self.others)?)
    }

    fn check(&self) -> Result {
        check_rows(&self.rules)?;
        check_rows(&self.replaced)?;
        check_places(&self.places)?;
        check_rows(&self.models)?;
        check_proofs(&self.proofs)?;
        few("older", self.older.len(), PAGES, "pages")?;
        self.older.iter().try_for_each(|page| check_link("older", Some(page), Codec::Dag))?;
        need!(different(&self.older), "older links the same page twice");
        few("indexers", self.indexers.len(), INDEXERS, "addresses")?;
        need!(
            self.indexers.iter().all(|address| is_address(address)),
            "indexers must be HTTPS addresses in small letters without a path, like https://index.example.org"
        );
        need!(different(&self.indexers), "indexers has the same address twice");
        few("blocks", self.blocks.len(), limits::ENTRIES, "rows")?;
        need!(self.blocks.iter().all(|block| !block.is_empty()), "blocks has an empty block");
        Ok(())
    }

    /// Put the rows of every list into their order.
    pub fn sort(&mut self) {
        self.rules.sort_by_cached_key(Row::order);
        self.replaced.sort_by_cached_key(Row::order);
        self.places.sort_by_cached_key(Row::order);
        self.models.sort_by_cached_key(Row::order);
        self.proofs.sort_by_cached_key(Row::order);
    }

    /// The block with this CID, if the document has one with this hash.
    pub fn block(&self, key: &str) -> Option<&[u8]> {
        let codec = [Codec::Raw, Codec::Dag].into_iter().find(|codec| valid(key, *codec))?;
        self.blocks.iter().find(|block| cid(block, codec) == key).map(Vec::as_slice)
    }

    /// Make room in a document that has become too large. First it gives away its blocks, the largest first and of
    /// equal ones the later one, and only as many as necessary. Then all proofs move into a new page, which is read
    /// before the older ones. Returns the document and the pages that have to be published with it. `get` reads the
    /// pages that the document has already, and nobody asks it before there are too many.
    pub fn shrink(mut self, get: Get) -> Result<(Self, Vec<Page>)> {
        self.leave_out_blocks();
        let mut pages = vec![];
        if !self.proofs.is_empty() && self.is_full() {
            let page = Page { proofs: mem::take(&mut self.proofs), ..Page::default() };
            pages = self.add_page(page, get)?;
        }
        self.raw()?;
        Ok((self, pages))
    }

    /// Whether the document should be smaller. One that has no encoding is wrong in another way, and `raw` says how.
    fn is_full(&self) -> bool {
        self.encoded().is_ok_and(|raw| raw.len() > FULL)
    }

    fn leave_out_blocks(&mut self) {
        let mut order: Vec<usize> = (0..self.blocks.len()).collect();
        order.sort_by_key(|&at| Reverse((self.blocks[at].len(), at)));
        // Without the first so many of them. The others stay where they are.
        let without = |count: usize| {
            let gone: BTreeSet<_> = order[..count].iter().collect();
            let kept = self.blocks.iter().enumerate().filter(|(at, _)| !gone.contains(at));
            Self { blocks: kept.map(|(_, block)| block.clone()).collect(), ..self.clone() }
        };
        let counts: Vec<usize> = (0..self.blocks.len()).collect();
        *self = without(counts.partition_point(|&count| without(count).is_full()));
    }

    /// Put a page before the others. If there are too many then, the two smallest of all become one, in the place of
    /// the first of them.
    fn add_page(&mut self, page: Page, get: Get) -> Result<Vec<Page>> {
        let raw = page.raw()?;
        let mut pages = vec![(cid(&raw, Codec::Dag), raw.len(), page)];
        if self.older.contains(&pages[0].0) {
            return Ok(vec![]);
        }
        if self.older.len() < PAGES {
            self.older.insert(0, pages[0].0.clone());
            return Ok(pages.into_iter().map(|(.., page)| page).collect());
        }
        for key in &self.older {
            let raw = get(key, limits::BLOCK)?;
            pages.push((key.clone(), raw.len(), Page::decode(&raw)?));
        }
        let mut order: Vec<usize> = (0..pages.len()).collect();
        order.sort_by_key(|&at| pages[at].1);
        let (first, second) = (order[0].min(order[1]), order[0].max(order[1]));
        let (.., other) = pages.remove(second);
        let page = mem::take(&mut pages[first].2).with(other);
        let raw = page.raw().map_err(|err| {
            invalid!("The document has {PAGES} older pages, and the two smallest cannot become one. {}", err.text)
        })?;
        pages[first] = (cid(&raw, Codec::Dag), raw.len(), page);
        // One page can have had everything that the other one has. Then it is one of those that are there already.
        let known = mem::take(&mut self.older);
        let mut new = vec![];
        for (key, _, page) in pages {
            if self.older.contains(&key) {
                continue;
            }
            if !known.contains(&key) {
                new.push(page);
            }
            self.older.push(key);
        }
        Ok(new)
    }
}

/// An HTTPS address without a path. Capital letters and a port that begins with 0 would be a second spelling of the same
/// one.
pub fn is_address(text: &str) -> bool {
    let hosts = gateway::origins(text).unwrap_or_default();
    text.len() <= ADDRESS
        && !text.bytes().any(|c| c.is_ascii_uppercase())
        && !text.rsplit(':').next().is_some_and(|port| port.starts_with('0'))
        && matches!(&hosts[..], [host] if text.strip_prefix("https://") == Some(host))
}

impl Page {
    /// Read a block. One wrong field makes the whole page wrong.
    pub fn decode(raw: &[u8]) -> Result<Self> {
        let read = || {
            few("The block", raw.len(), limits::BLOCK, "bytes")?;
            let mut entries = Entries::new(cbor::decode(raw)?)?;
            entries.format(PAGE)?;
            let page = Self { proofs: entries.rows()?, others: entries.0 };
            page.check()?;
            Ok(page)
        };
        read().map_err(no_page)
    }

    /// The block, if every reader accepts it.
    pub fn raw(&self) -> Result<Vec<u8>> {
        self.check().and_then(|()| check_size(self.encoded()?)).map_err(no_page)
    }

    fn encoded(&self) -> Result<Vec<u8>> {
        let known = [("format", Some(Value::Text(PAGE.into()))), (Proof::LIST, values(&self.proofs)?)];
        cbor::encode(&map(known, &self.others)?)
    }

    fn check(&self) -> Result {
        need!(!self.proofs.is_empty(), "It has no proofs");
        check_proofs(&self.proofs)
    }

    /// The proofs of both pages. What both have is taken from this one, which is read first.
    fn with(mut self, other: Self) -> Self {
        let known: BTreeSet<_> = self.proofs.iter().map(Row::order).collect();
        self.proofs.extend(other.proofs.into_iter().filter(|proof| !known.contains(&proof.order())));
        self.proofs.sort_by_cached_key(Row::order);
        self.others = other.others.into_iter().chain(self.others).collect();
        self
    }
}

#[cfg(test)]
impl Rule {
    /// Compare the copy with the block of the rule itself. A check reads the model from that block and never from here.
    pub fn agrees(&self, block: &[u8]) -> Result {
        let Self { name, rule, model, .. } = self;
        need!(cid(block, Codec::Dag) == *rule, "This is not the block of the rule {rule}");
        let (linked, _) = crate::property_dag::links(block)?;
        need!(
            linked == *model,
            "The document of the publisher contradicts the rule {name}. The rule is on the model {linked} and not on {model}"
        );
        Ok(())
    }
}

impl Proof {
    /// Whether the row says that the proof is about this rule and the contract with this SHA-256.
    pub fn is_about(&self, rule: &str, contract: &str) -> bool {
        self.rule == rule && self.contract == contract
    }

    /// The row of the proof in this block, with what its first line says.
    pub fn of(block: &[u8]) -> Result<Self> {
        let key = cid(block, Codec::Raw);
        let about = composition::about(&composition::unpack(block)?);
        let about = about.ok_or_else(|| invalid!("The block {key} is no proof"))?;
        need!(about.claim.is_some(), "The proof {key} makes a claim that this version does not know");
        let row = Self {
            rule: about.rule,
            contract: about.digest,
            proof: key,
            library: about.library,
            code: None,
            others: Others::new(),
        };
        row.check()?;
        Ok(row)
    }

    /// Compare the copies with the first line of the proof itself. A check reads these facts there and never from here.
    #[cfg(test)]
    pub fn agrees(&self, block: &[u8]) -> Result {
        let proof = &self.proof;
        need!(cid(block, Codec::Raw) == *proof, "This is not the block of the proof {proof}");
        let about = composition::about(&composition::unpack(block)?);
        let about = about.ok_or_else(|| invalid!("The block {proof} is no proof"))?;
        for (what, same) in [
            ("rule", about.rule == self.rule),
            ("contract", about.digest == self.contract),
            ("library", about.library == self.library),
        ] {
            need!(same, "The document of the publisher contradicts the proof {proof}, which names another {what}");
        }
        Ok(())
    }
}

/// Something that a check uses and that can be replaced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Used<'a> {
    /// The CID of the rule.
    Rule(&'a str),
    /// The CID of its model.
    Model(&'a str),
    /// A program that has checked, such as `lean:4.37.1`.
    Program(&'a str),
}

impl Replaced {
    /// Whether a verdict that rests on it does not count. A kind from a later version counts against it too.
    pub fn is_wrong(&self) -> bool {
        self.kind != OUTDATED
    }
}

/// What the lists say about something that a check uses, or None if it is current. `author` has the lists of the domains
/// that the rule was taken from, and `home` is the one of ethotype.eth. Not everybody can speak about everything:
///
/// | Used | Whose rows count |
/// |---|---|
/// | a rule | only its author |
/// | a model | its author and ethotype.eth |
/// | a program | only ethotype.eth |
///
/// So nobody else can take the rule of an author away. If several rows count, one that says wrong comes first.
pub fn replaced<'a>(used: Used, author: &[&'a [Replaced]], home: &'a [Replaced]) -> Option<&'a Replaced> {
    let (old, author, home) = match used {
        Used::Rule(old) => (old, author, None),
        Used::Model(old) => (old, author, Some(home)),
        Used::Program(old) => (old, &[][..], Some(home)),
    };
    let rows = author.iter().copied().chain(home).flatten().filter(|row| row.old == old);
    rows.min_by_key(|row| !row.is_wrong())
}

/// Everything on the way from this CID to the current one, with both. A list that leads back to where it was is an error.
pub fn current<'a>(rows: &'a [Replaced], old: &'a str) -> Result<Vec<&'a str>> {
    let mut next: BTreeMap<&str, &str> =
        rows.iter().filter_map(|row| Some((row.old.as_str(), row.by.as_deref()?))).collect();
    let (mut path, mut last) = (vec![old], old);
    // Each row is used once, so this ends.
    while let Some(by) = next.remove(last) {
        path.push(by);
        last = by;
    }
    need!(different(&path), "The replacements of this publisher go round in a circle and lead back to {last}");
    Ok(path)
}

/// Whether a model describes a chain now.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Described {
    /// It does. `confirmed` says whether every list names the fork that a service has reported, and not only the time.
    Yes { confirmed: bool },
    /// It does not, or nobody says so, for this reason.
    No(String),
}

impl Place {
    pub(crate) fn names(&self, model: &str) -> bool {
        self.model.as_deref() == Some(model)
    }

    pub(crate) fn same_time(&self, other: &Self) -> bool {
        self.chain == other.chain && self.from == other.from
    }

    /// The places that somebody has written by hand, in the order of a document. An error names the row as it was
    /// written, unless the row is only wrong beside another one.
    pub fn sorted(mut places: Vec<Self>) -> Result<Vec<Self>> {
        for (at, place) in places.iter().enumerate() {
            place.check().map_err(|err| in_row::<Self>(at, err))?;
        }
        places.sort_by_cached_key(Row::order);
        check_places(&places)?;
        Ok(places)
    }
}

/// Whether this model describes this chain now. `time` is that of the latest block, and `fork` what a service reports
/// if there is one. Each list is judged by its own latest rows. All that know the model on this chain must agree and at
/// least one must know it, so each can withhold a verdict and none can overrule another.
pub fn describes(lists: &[&[Place]], model: &str, chain: &str, time: u64, fork: Option<&str>) -> Described {
    let (mut known, mut confirmed) = (false, true);
    for list in lists {
        match in_list(list, model, chain, time, fork) {
            None => continue,
            Some(Described::Yes { confirmed: here }) => confirmed &= here,
            Some(no) => return no,
        }
        known = true;
    }
    if known {
        Described::Yes { confirmed }
    } else {
        Described::No(format!("No list says that the model describes {chain}."))
    }
}

/// What one list says, or None if it does not know the model on this chain.
fn in_list(list: &[Place], model: &str, chain: &str, time: u64, fork: Option<&str>) -> Option<Described> {
    let rows = || list.iter().filter(|row| row.chain == chain);
    rows().find(|row| row.names(model))?;
    let no = |why: String, reason: Option<&String>| {
        let reason = reason.map_or(String::new(), |reason| format!(" {reason}"));
        Some(Described::No(why + &reason))
    };
    let Some(from) = rows().map(|row| row.from).filter(|from| *from <= time).max() else {
        return no(format!("The model describes {chain} only from a later time on."), None);
    };
    let latest = || rows().filter(|row| row.from == from);
    let Some(row) = latest().find(|row| row.names(model)) else {
        let reason = latest().find_map(|row| row.reason.as_ref());
        return no(format!("The model does not describe {chain} as it is since {}.", utc(from)), reason);
    };
    match (&row.fork, fork) {
        (Some(expected), Some(found)) if expected != found => {
            let found = http::escaped(found, 40);
            let why =
                format!("{chain} runs the fork {found}, and the model is listed for the fork {expected} at this time.");
            no(why, row.reason.as_ref())
        }
        (expected, found) => Some(Described::Yes { confirmed: expected.is_some() && found.is_some() }),
    }
}

/// A model that no longer describes a chain from this time on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ended<'a> {
    pub model: &'a str,
    pub chain: &'a str,
    pub from: u64,
}

/// The models that end because a later row for their chain names others, or none. Whoever publishes the list should see
/// them. A model goes on if it has a row for the same time too. The rows are in the order of a document.
pub fn ended(places: &[Place]) -> Vec<Ended<'_>> {
    let times: Vec<&[Place]> = places.chunk_by(Place::same_time).collect();
    let mut found = vec![];
    for pair in times.windows(2) {
        let (before, now) = (pair[0], pair[1]);
        let Place { chain, from, .. } = &now[0];
        if before[0].chain == *chain {
            let models = before.iter().filter_map(|row| row.model.as_deref());
            let gone = models.filter(|model| !now.iter().any(|row| row.names(model)));
            found.extend(gone.map(|model| Ended { model, chain, from: *from }));
        }
    }
    found
}

/// The ID of the fork that begins at this time after the fork with this ID. As in EIP-2124, it is the CRC-32 of all
/// earlier forks, continued with the time as eight bytes, the highest first.
pub fn next_fork(fork: &str, from: u64) -> Result<String> {
    let before = fork_number(fork).ok_or_else(|| invalid!("Expected a fork ID like 0x07c9462e"))?;
    let mut sum = !before;
    for byte in from.to_be_bytes() {
        sum ^= u32::from(byte);
        for _ in 0..8 {
            sum = if sum & 1 == 1 { sum >> 1 ^ 0xedb8_8320 } else { sum >> 1 };
        }
    }
    Ok(format!("0x{:08x}", !sum))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{composition::Header, identity, models};
    use serde_json::json;
    use std::{cell::Cell, fs, slice, thread};

    const DOCUMENTS: [&str; 5] =
        ["dex.winterlock.app", "ethotype.eth", "johba37.eth", "lending.winterlock.app", "wallet.winterlock.app"];
    const CHAIN: &str = "eip155:1";
    /// The model of the EVM that the lending rules are on.
    const EVM: &str = "bafyreifhdkahmzehxnn4v3pdmvdwxt5u5yowvinhyqpi45z33wwvvlclla";
    const DAI: &str = "5ce810033426a017721777f241665c27bdd4663ca8a1c27558b4b372a1731f4e";
    /// A time between the last fork that is described and the next one, and these two forks.
    const NOW: u64 = 1_798_400_000;
    const AMSTERDAM: u64 = 1_800_974_423;
    const BEFORE: &str = "0x07c9462e";
    const AFTER: &str = "0xb58019c7";

    fn folder() -> String {
        format!("{}/tests/data/documents", env!("CARGO_MANIFEST_DIR"))
    }

    fn file(name: &str) -> Vec<u8> {
        fs::read(format!("{}/{name}.cbor", folder())).unwrap()
    }

    fn live(name: &str) -> Document {
        Document::decode(&file(name)).unwrap()
    }

    fn lending() -> Document {
        live("lending.winterlock.app")
    }

    fn home() -> Document {
        live("ethotype.eth")
    }

    fn dag(name: &str) -> String {
        cid(name.as_bytes(), Codec::Dag)
    }

    fn raw(name: &str) -> String {
        cid(name.as_bytes(), Codec::Raw)
    }

    fn digest(name: &str) -> String {
        hex(&content::sha256(name.as_bytes()))
    }

    /// Entries that no version knows, with every kind of value.
    fn unknown() -> Others {
        let version_0 = [&[0x12, 0x20][..], &[7; 32]].concat();
        let sha512 = [&[1, 0x71, 0x13, 0x40][..], &[7; 64]].concat();
        let values = vec![
            Value::Null,
            Value::Bool(true),
            Value::Integer(-(1 << 64)),
            Value::Integer((1 << 64) - 1),
            Value::Float(1.5),
            Value::Bytes(vec![0, 255]),
            Value::Link(version_0),
            Value::Link(sha512),
        ];
        [("later".into(), Value::List(values)), ("".into(), Value::Map(Others::new()))].into()
    }

    fn proof(rule: &str, contract: &str, name: &str) -> Proof {
        Proof {
            rule: dag(rule),
            contract: digest(contract),
            proof: raw(name),
            library: None,
            code: None,
            others: Others::new(),
        }
    }

    fn place(chain: &str, from: u64, model: Option<&str>) -> Place {
        Place { chain: chain.into(), from, model: model.map(dag), ..Place::default() }
    }

    fn model(of: &str, name: &str) -> Model {
        Model { model: dag(of), name: name.into(), ..Model::default() }
    }

    fn replacement(old: &str, by: Option<&str>, kind: &str) -> Replaced {
        Replaced {
            old: old.into(),
            by: by.map(String::from),
            kind: kind.into(),
            reason: "x".into(),
            others: Others::new(),
        }
    }

    /// A small document with every field.
    fn whole() -> Document {
        let rule = |name: &str| Rule { name: name.into(), rule: dag(name), model: dag("model"), ..Rule::default() };
        let mut document = Document {
            rules: vec![
                Rule {
                    summary: Some("Does it hold?".into()),
                    fail: Some("It does not hold.".into()),
                    details: Some("It is about …".into()),
                    names: Some(raw("names")),
                    others: unknown(),
                    ..rule("first")
                },
                rule("second"),
            ],
            replaced: vec![
                Replaced { others: unknown(), ..replacement(&dag("old"), Some(&dag("first")), "outdated") },
                replacement("lean:4.37.1", None, "wrong"),
            ],
            places: vec![
                Place { fork: Some(BEFORE.into()), others: unknown(), ..place(CHAIN, 7, Some("model")) },
                Place { fork: Some(AFTER.into()), reason: Some("A fork.".into()), ..place(CHAIN, 8, None) },
            ],
            models: vec![
                Model {
                    summary: Some("A machine with two instructions.".into()),
                    gaps: Some("It has no gas.".into()),
                    details: Some("It is about …".into()),
                    others: unknown(),
                    ..model("model", "small-evm")
                },
                model("other", "other-evm"),
            ],
            proofs: vec![
                Proof {
                    library: Some(dag("library")),
                    code: Some(raw("code")),
                    others: unknown(),
                    ..proof("first", "code", "proof")
                },
                proof("second", "code", "other"),
            ],
            older: vec![dag("page"), dag("another page")],
            indexers: vec!["https://index.example.org".into(), "https://a.example:8443".into()],
            blocks: vec![b"x".to_vec(), vec![0]],
            others: unknown(),
        };
        document.sort();
        document
    }

    /// The document with this change is refused for this reason, by whoever writes it and by whoever reads it.
    fn refused(why: &str, change: impl FnOnce(&mut Document)) {
        let mut document = whole();
        change(&mut document);
        let error = document.raw().unwrap_err().text;
        assert!(error.starts_with("Invalid publisher document. ") && error.contains(why), "{error}");
        assert_eq!(Document::decode(&document.encoded().unwrap()).unwrap_err().text, error);
    }

    fn accepted(change: impl FnOnce(&mut Document)) {
        let mut document = whole();
        change(&mut document);
        assert_eq!(Document::decode(&document.raw().unwrap()).unwrap(), document);
    }

    /// The error for a document whose entries have this change, which this version would never write.
    fn misread(change: impl FnOnce(&mut Others)) -> String {
        let Value::Map(mut entries) = cbor::decode(&whole().raw().unwrap()).unwrap() else { panic!("no map") };
        change(&mut entries);
        Document::decode(&cbor::encode(&Value::Map(entries)).unwrap()).unwrap_err().text
    }

    fn describe(lists: &[&Document], model: &str, chain: &str, time: u64, fork: Option<&str>) -> Described {
        let lists: Vec<_> = lists.iter().map(|document| &document.places[..]).collect();
        describes(&lists, model, chain, time, fork)
    }

    fn yes(confirmed: bool) -> Described {
        Described::Yes { confirmed }
    }

    fn why(described: Described) -> String {
        if let Described::No(why) = described { why } else { panic!("{described:?}") }
    }

    /// The same file is a test of the readers in the explorer and in the indexer. So all three accept the same documents.
    #[test]
    fn every_reader_gives_the_same_answers() {
        let raw = fs::read(folder() + "/vectors.json").unwrap();
        let rows: Vec<serde_json::Value> = serde_json::from_slice(&raw).unwrap();
        let wrong = rows.iter().filter_map(|row| {
            let raw = unhex(row["hex"].as_str()?.as_bytes())?;
            let read = if row["page"] == true { Page::decode(&raw).err() } else { Document::decode(&raw).err() };
            (row["ok"].as_bool()? != read.is_none()).then(|| format!("{}: {read:?}", row["what"]))
        });
        let wrong: Vec<_> = wrong.collect();
        assert!(rows.len() > 200 && wrong.is_empty(), "{wrong:#?}");
    }

    #[test]
    fn one_document_leads_from_the_name_of_a_rule_to_its_proof() {
        let document = lending();
        let rule = document.rules.iter().find(|rule| rule.name == "exact-transfer").unwrap();
        rule.agrees(document.block(&rule.rule).unwrap()).unwrap();
        let found: Vec<_> = document.proofs.iter().filter(|proof| proof.is_about(&rule.rule, DAI)).collect();
        assert_eq!(found.len(), 1);
        found[0].agrees(document.block(&found[0].proof).unwrap()).unwrap();
    }

    #[test]
    fn five_publishers_as_documents() {
        for name in DOCUMENTS {
            let raw = file(name);
            let document = Document::decode(&raw).unwrap();
            assert_eq!(document.raw().unwrap(), raw, "{name}");
            // Each row says the same as its block.
            for rule in &document.rules {
                rule.agrees(document.block(&rule.rule).unwrap()).unwrap();
            }
            for proof in &document.proofs {
                proof.agrees(document.block(&proof.proof).unwrap()).unwrap();
            }
        }
    }

    /// `read.json` has what a separate reader in Python read from the same files, with the SHA-256 of each block.
    #[test]
    fn another_reader_reads_the_same() {
        let json = |document: Document| {
            let mut all = serde_json::Map::new();
            let mut add = |name: &str, rows: Vec<serde_json::Value>| {
                if !rows.is_empty() {
                    all.insert(name.into(), rows.into());
                }
            };
            let row = |fields: serde_json::Value| -> serde_json::Value {
                let serde_json::Value::Object(fields) = fields else { panic!("no object") };
                fields.into_iter().filter(|(_, value)| !value.is_null()).collect::<serde_json::Map<_, _>>().into()
            };
            let rules = document.rules.iter().map(|rule| {
                assert!(rule.others.is_empty());
                row(json!({"name": rule.name, "rule": rule.rule, "model": rule.model, "summary": rule.summary,
                    "fail": rule.fail, "details": rule.details, "names": rule.names}))
            });
            add("rules", rules.collect());
            let places = document.places.iter().map(|place| {
                assert!(place.others.is_empty());
                row(json!({"chain": place.chain, "from": place.from, "fork": place.fork, "model": place.model,
                    "reason": place.reason}))
            });
            add("places", places.collect());
            let proofs = document.proofs.iter().map(|proof| {
                assert!(proof.others.is_empty());
                row(json!({"rule": proof.rule, "contract": proof.contract, "proof": proof.proof,
                    "library": proof.library, "code": proof.code}))
            });
            add("proofs", proofs.collect());
            add("blocks", document.blocks.iter().map(|block| hex(&content::sha256(block)).into()).collect());
            // None of the five has these.
            assert!(document.replaced.is_empty() && document.older.is_empty() && document.indexers.is_empty());
            assert!(document.models.is_empty() && document.others.is_empty());
            serde_json::Value::Object(all)
        };
        let expected = fs::read(format!("{}/read.json", folder())).unwrap();
        let expected: BTreeMap<String, serde_json::Value> = serde_json::from_slice(&expected).unwrap();
        assert_eq!(expected.len(), DOCUMENTS.len());
        for name in DOCUMENTS {
            assert_eq!(json(live(name)), expected[&format!("{name}.cbor")], "{name}");
        }
    }

    #[test]
    fn a_false_copy_ends_its_row_and_no_other_one() {
        let mut document = lending();
        document.rules[0].model = document.rules[0].rule.clone();
        document.proofs[0].library = Some(dag("other"));
        let document = Document::decode(&document.raw().unwrap()).unwrap();
        let rule = |at: usize| document.rules[at].agrees(document.block(&document.rules[at].rule).unwrap());
        let proof = |at: usize| document.proofs[at].agrees(document.block(&document.proofs[at].proof).unwrap());
        assert!(rule(0).unwrap_err().text.contains("contradicts the rule"));
        assert!(proof(0).unwrap_err().text.contains("names another library"));
        assert!(rule(1).is_ok() && proof(1).is_ok());
    }

    #[test]
    fn a_row_is_compared_with_the_block_itself() {
        let (model, library) = (dag("model"), dag("library"));
        let block = identity::root(&model, &raw("table"));
        let rule = Rule { name: "a".into(), rule: cid(&block, Codec::Dag), model, ..Rule::default() };
        assert!(rule.agrees(&block).is_ok());
        assert!(rule.agrees(&[&block[..], b"x"].concat()).unwrap_err().text.contains("not the block of the rule"));
        let other = Rule { model: dag("other"), ..rule.clone() }.agrees(&block).unwrap_err().text;
        assert!(other.contains(&format!("is on the model {} and not on {}", rule.model, dag("other"))), "{other}");
        // Something that is no rule is wrong in its own row.
        let other = Rule { rule: cid(b"other", Codec::Dag), ..rule };
        assert!(other.agrees(b"other").unwrap_err().text.contains("Invalid property"));

        let header = Header { library: Some(library.clone()), ..Header::new(composition::Claim::If) };
        let line = header.line(&dag("rule"), b"code");
        let block = models::deflate(format!("{line}\nc True\n").as_bytes(), 6);
        let good = Proof { library: Some(library), proof: cid(&block, Codec::Raw), ..proof("rule", "code", "") };
        good.agrees(&block).unwrap();
        for (bad, what) in [
            (Proof { rule: dag("other"), ..good.clone() }, "names another rule"),
            (Proof { contract: digest("other"), ..good.clone() }, "names another contract"),
            (Proof { library: Some(dag("other")), ..good.clone() }, "names another library"),
            (Proof { library: None, ..good.clone() }, "names another library"),
            (Proof { proof: raw("other"), ..good.clone() }, "not the block of the proof"),
        ] {
            assert!(bad.agrees(&block).unwrap_err().text.contains(what), "{what}");
        }
        // Nobody publishes a proof with a claim that no version knows.
        let later = models::deflate((line.replace(" IF ", " EVAL ") + "\n").as_bytes(), 6);
        assert!(Proof::of(&later).unwrap_err().text.contains("makes a claim that this version does not know"));
        for (block, what) in [
            (models::deflate(line.replace(" IF ", " EVAL ").as_bytes(), 6), "is no proof"),
            (models::deflate(b"other\n", 6), "is no proof"),
            (line.into_bytes(), "oversized proof stream"),
        ] {
            let bad = Proof { proof: cid(&block, Codec::Raw), ..good.clone() };
            let error = bad.agrees(&block).unwrap_err().text;
            assert!(error.contains(what), "{what} {error}");
        }
    }

    #[test]
    fn a_block_inside_counts_only_with_its_hash() {
        let mut document = lending();
        let keys: Vec<_> = document.rules.iter().map(|rule| rule.rule.clone()).collect();
        assert!(keys.iter().all(|key| document.block(key).is_some_and(|block| cid(block, Codec::Dag) == *key)));
        for block in &mut document.blocks {
            *block.last_mut().unwrap() ^= 1;
        }
        let document = Document::decode(&document.raw().unwrap()).unwrap();
        assert!(keys.iter().all(|key| document.block(key).is_none()));
        // The codec is only in the CID, and something that is no CID finds nothing.
        let document = Document { blocks: vec![b"x".to_vec()], ..Document::default() };
        for key in [raw("x"), dag("x")] {
            assert_eq!(document.block(&key), Some(&b"x"[..]));
        }
        for key in ["", "x", &raw("y"), &raw("x").to_uppercase(), &digest("x")] {
            assert_eq!(document.block(key), None);
        }
    }

    #[test]
    fn a_document_is_read_as_it_was_written() {
        for document in [whole(), Document::default(), home()] {
            let raw = document.raw().unwrap();
            assert_eq!(Document::decode(&raw).unwrap(), document);
            assert_eq!(Document::decode(&raw).unwrap().raw().unwrap(), raw);
        }
        assert_eq!(Document::default().raw().unwrap(), b"\xa1\x66format\x74ethotype-document-v1");
        let page = Page { proofs: whole().proofs, others: unknown() };
        assert_eq!(Page::decode(&page.raw().unwrap()).unwrap(), page);
    }

    #[test]
    fn unknown_keys_may_hold_any_value_and_come_back_unchanged() {
        let before = lending().raw().unwrap();
        for value in ["f5", "f6", "20", "fb3ff8000000000000", "1bffffffffffffffff", "3bffffffffffffffff", "a16161f6"] {
            let news = cbor::decode(&unhex(value.as_bytes()).unwrap()).unwrap();
            let Value::Map(mut entries) = cbor::decode(&before).unwrap() else { panic!("no map") };
            entries.insert("news".into(), news.clone());
            let Some(Value::List(rules)) = entries.get_mut("rules") else { panic!("no rules") };
            let Value::Map(rule) = &mut rules[0] else { panic!("no row") };
            rule.insert("price".into(), news.clone());
            let raw = cbor::encode(&Value::Map(entries)).unwrap();
            let document = Document::decode(&raw).unwrap();
            assert_eq!((&document.others["news"], &document.rules[0].others["price"]), (&news, &news));
            assert_eq!(document.raw().unwrap(), raw);
        }
    }

    #[test]
    fn unknown_keys_have_limits_too() {
        let nested = |lists: usize| (0..lists).fold(Value::Null, |value, _| Value::List(vec![value]));
        // The document is at level 0, a row at level 2, and what they hold one level below.
        accepted(|document| drop(document.others.insert("deep".into(), nested(cbor::DEPTH - 1))));
        accepted(|document| drop(document.rules[0].others.insert("deep".into(), nested(cbor::DEPTH - 3))));
        for change in [
            |document: &mut Document, value| document.others.insert("deep".into(), value),
            |document: &mut Document, value| document.rules[0].others.insert("deep".into(), value),
        ] {
            let mut document = whole();
            change(&mut document, nested(cbor::DEPTH));
            assert!(document.raw().unwrap_err().text.contains("more than 16 levels deep"));
        }
        let deep = [&b"\xa1\x64deep"[..], &[0x81; 40], b"\0"].concat();
        assert!(Document::decode(&deep).unwrap_err().text.contains("more than 16 levels deep"));
        // What this version knows is none of the others, also where the document does not have it.
        let mut document = whole();
        document.others.insert("format".into(), Value::Null);
        assert!(document.raw().unwrap_err().text.contains("format is there twice"));
        let mut document = whole();
        document.rules[1].others.insert("summary".into(), Value::Null);
        assert!(document.raw().unwrap_err().text.contains("Row 2 of rules: summary is there twice"));
        let mut document = whole();
        document.others.insert("news".into(), Value::Float(f64::NAN));
        assert!(document.raw().is_err());
    }

    #[test]
    fn a_field_with_another_type_refuses_the_document() {
        for name in ["rules", "replaced", "places", "models", "proofs", "older", "indexers", "blocks"] {
            let set = |value: Value| misread(|entries| drop(entries.insert(name.into(), value)));
            assert!(set(Value::List(vec![])).contains(&format!("{name} is empty")));
            assert!(set(Value::Null).contains(&format!("{name} has a value of the wrong type")));
            assert!(set(Value::Map(Others::new())).contains(&format!("{name} has a value of the wrong type")));
            let row = set(Value::List(vec![Value::Null]));
            assert!(row.contains("wrong type") || row.contains(&format!("Row 1 of {name}: Expected a map")), "{row}");
        }
        for (list, required, optional) in [
            ("rules", &["name", "rule", "model"][..], &["summary", "fail", "details", "names"][..]),
            ("replaced", &["old", "kind", "reason"], &["by"]),
            ("places", &["chain", "from"], &["fork", "model", "reason"]),
            ("models", &["model", "name"], &["summary", "gaps", "details"]),
            ("proofs", &["rule", "contract", "proof"], &["library", "code"]),
        ] {
            let edit = |name: &str, value: Option<Value>| {
                misread(|entries| {
                    let Some(Value::List(rows)) = entries.get_mut(list) else { panic!("no {list}") };
                    let Value::Map(row) = &mut rows[0] else { panic!("no row") };
                    row.remove(name);
                    row.extend(value.map(|value| (name.to_string(), value)));
                })
            };
            for name in required {
                assert!(edit(name, None).contains(&format!("Row 1 of {list}: {name} is missing")));
            }
            for name in required.iter().chain(optional) {
                for value in [Value::Null, Value::Bool(true), Value::Float(7.0), Value::List(vec![])] {
                    let error = edit(name, Some(value));
                    assert!(
                        error.contains(&format!("Row 1 of {list}: {name} has a value of the wrong type")),
                        "{error}"
                    );
                }
            }
        }
        // A time before 1970 or above 64 bits, and a CID as a text.
        let place = |from: Value| {
            let row = [("chain".into(), Value::Text(CHAIN.into())), ("from".into(), from)].into();
            misread(|entries| drop(entries.insert("places".into(), Value::List(vec![Value::Map(row)]))))
        };
        assert!(place(Value::Integer(-1)).contains("from has a value of the wrong type"));
        assert!(
            misread(|entries| drop(entries.insert("older".into(), Value::List(vec![Value::Text(dag("page"))]))))
                .contains("older has a row of the wrong type")
        );
    }

    #[test]
    fn another_format_is_refused() {
        let other = |format: &str| misread(|entries| drop(entries.insert("format".into(), Value::Text(format.into()))));
        assert_eq!(
            other("ethotype-document-v2"),
            "Invalid publisher document. Its format is ethotype-document-v2 and not ethotype-document-v1"
        );
        assert!(other("a\nb").contains("Its format is a\\nb and not"));
        assert!(misread(|entries| drop(entries.remove("format"))).contains("format is missing"));
        assert!(misread(|entries| drop(entries.insert("format".into(), Value::Null))).contains("wrong type"));
        let page = Page { proofs: whole().proofs, ..Page::default() }.raw().unwrap();
        assert!(Document::decode(&page).unwrap_err().text.contains("Its format is ethotype-page-v1"));
        let error = Page::decode(&whole().raw().unwrap()).unwrap_err().text;
        assert_eq!(error, "Invalid page of proofs. Its format is ethotype-document-v1 and not ethotype-page-v1");
        for bad in [&b""[..], b"\x80", b"\xf6", b"{\"format\":\"ethotype-document-v1\"}", b"\xa0"] {
            assert!(Document::decode(bad).is_err() && Page::decode(bad).is_err());
        }
        assert!(Document::decode(&[&whole().raw().unwrap()[..], b"\0"].concat()).is_err());
    }

    #[test]
    fn rows_are_in_order_and_different() {
        let order = "It is not in order, or the same one is there twice";
        refused(&format!("Row 2 of rules: {order}"), |document| document.rules.reverse());
        refused(&format!("Row 2 of rules: {order}"), |document| document.rules[1].name = "first".into());
        refused(&format!("Row 2 of replaced: {order}"), |document| document.replaced.reverse());
        refused(&format!("Row 2 of replaced: {order}"), |document| {
            document.replaced[1] = replacement(&document.replaced[0].old, None, "wrong");
        });
        refused(&format!("Row 2 of proofs: {order}"), |document| document.proofs.reverse());
        refused(&format!("Row 2 of proofs: {order}"), |document| {
            document.proofs[1] = Proof { library: None, ..document.proofs[0].clone() };
        });
        refused(&format!("Row 2 of models: {order}"), |document| document.models.reverse());
        refused(&format!("Row 2 of models: {order}"), |document| {
            document.models[1] = model("x", "twice");
            document.models[0] = model("x", "once");
        });
        refused(&format!("Row 2 of places: {order}"), |document| document.places.reverse());
        refused(&format!("Row 3 of places: {order}"), |document| {
            document.places = vec![place(CHAIN, 7, None), place(CHAIN, 7, Some("a")), place(CHAIN, 7, Some("a"))];
        });
        // The chain counts before the time, the time is a number, and a row without a model is the first one.
        let [low, high] = {
            let mut models = ["a", "b"];
            models.sort_by_key(|name| binary(&dag(name)));
            models
        };
        let places = vec![
            place("eip155:1", 256, None),
            place("eip155:1", 256, Some(low)),
            place("eip155:1", 256, Some(high)),
            place("eip155:1", 1 << 32, None),
            place("eip155:10", 9, None),
            place("eip155:10", 255, None),
            place("eip155:2", 0, None),
        ];
        accepted(|document| document.places = places.clone());
        for at in 1..places.len() {
            refused(&format!("Row {} of places: {order}", at + 1), |document| {
                document.places = places.clone();
                document.places.swap(at - 1, at);
            });
        }
    }

    /// In a CID the letters stand for smaller numbers than the digits. In a text the digits come first.
    #[test]
    fn links_are_compared_as_bytes_and_old_ids_as_text() {
        let names: Vec<_> = (0..50).map(|name| name.to_string()).collect();
        let mut pairs =
            names.iter().flat_map(|first| names.iter().map(move |second| [first.as_str(), second.as_str()]));
        let differ = |[first, second]: &[&str; 2]| {
            let [first, second] = [dag(first), dag(second)];
            binary(&first) < binary(&second) && first > second
        };
        let [low, high] = pairs.find(differ).unwrap();
        let proofs = |names: [&str; 2]| names.map(|name| proof(name, "x", "x")).to_vec();
        accepted(|document| document.proofs = proofs([low, high]));
        refused("Row 2 of proofs", |document| document.proofs = proofs([high, low]));
        let replaced = |names: [&str; 2]| names.map(|name| replacement(&dag(name), None, "wrong")).to_vec();
        accepted(|document| document.replaced = replaced([high, low]));
        refused("Row 2 of replaced", |document| document.replaced = replaced([low, high]));
        let mut document = whole();
        (document.proofs, document.replaced) = (proofs([high, low]), replaced([low, high]));
        document.sort();
        assert_eq!((&document.proofs, &document.replaced), (&proofs([low, high]), &replaced([high, low])));
        assert!(document.raw().is_ok());
    }

    #[test]
    fn a_list_has_a_limited_number_of_rows() {
        let most = limits::ENTRIES;
        let rule = |at: usize| Rule { name: format!("r{at:04}"), rule: dag("r"), model: dag("m"), ..Rule::default() };
        let place = |at: usize| place(CHAIN, at as u64, None);
        let block = |at: usize| (at as u32).to_be_bytes().to_vec();
        let old = |at: usize| replacement(&format!("a:{at:04}"), None, "wrong");
        let models = |count: usize| {
            let mut document =
                Document { models: (0..count).map(|at| model(&at.to_string(), "m")).collect(), ..Document::default() };
            document.sort();
            document
        };
        let documents = |count: usize| {
            [
                ("models", models(count)),
                ("rules", Document { rules: (0..count).map(rule).collect(), ..Document::default() }),
                ("replaced", Document { replaced: (0..count).map(old).collect(), ..Document::default() }),
                ("places", Document { places: (0..count).map(place).collect(), ..Document::default() }),
                ("blocks", Document { blocks: (0..count).map(block).collect(), ..Document::default() }),
            ]
        };
        for (_, document) in documents(most) {
            assert!(Document::decode(&document.raw().unwrap()).unwrap() == document);
        }
        for (name, document) in documents(most + 1) {
            let text = format!("{name} is too long. It has 8,193 rows and the limit is 8,192, so it is 1 above");
            assert!(document.raw().unwrap_err().text.contains(&text));
            assert!(Document::decode(&document.encoded().unwrap()).unwrap_err().text.contains(&text));
        }
        // So many proofs do not fit into one block, but the same rule is there for them.
        let proofs = vec![proof("a", "x", "x"); most + 1];
        assert!(Page { proofs, ..Page::default() }.raw().unwrap_err().text.contains("proofs is too long"));
    }

    #[test]
    fn a_document_fits_into_one_block() {
        let long = |size: usize| Document {
            others: [("long".into(), Value::Bytes(vec![7; size]))].into(),
            ..Document::default()
        };
        let size = limits::BLOCK - (long(limits::BLOCK).encoded().unwrap().len() - limits::BLOCK);
        let raw = long(size).raw().unwrap();
        assert_eq!(raw.len(), limits::BLOCK);
        assert_eq!(Document::decode(&raw).unwrap(), long(size));
        let over = long(size + 1);
        let text = "It has 1,048,577 bytes and the limit is 1,048,576, so it is 1 above";
        assert!(over.raw().unwrap_err().text.contains(text));
        assert!(Document::decode(&over.encoded().unwrap()).unwrap_err().text.contains(text));
        let page = Page { proofs: whole().proofs, others: long(limits::BLOCK).others };
        assert!(page.raw().unwrap_err().text.starts_with("Invalid page of proofs. It is too large for one block."));
        assert!(Page::decode(&page.encoded().unwrap()).unwrap_err().text.contains("so it is"));
    }

    #[test]
    fn the_form_of_a_rule() {
        accepted(|document| document.rules[1].name = "x".repeat(63));
        for name in ["", "Upper", "a--b", "a b", "1a", &"x".repeat(64), &dag("rule")] {
            refused("Row 2 of rules: Invalid property name", |document| document.rules[1].name = name.into());
        }
        refused("rule must link a dag-cbor block", |document| document.rules[0].rule = raw("rule"));
        refused("model must link a dag-cbor block", |document| document.rules[0].model = raw("model"));
        refused("names must link a raw block", |document| document.rules[0].names = Some(dag("names")));
        type Field = fn(&mut Rule) -> &mut Option<String>;
        let fields: [(&str, usize, Field); 3] = [
            ("summary", 160, |rule| &mut rule.summary),
            ("fail", 160, |rule| &mut rule.fail),
            ("details", 1200, |rule| &mut rule.details),
        ];
        for (name, most, field) in fields {
            // Characters count and not bytes.
            for good in ["x".repeat(most), "é".repeat(most), "🙂".repeat(most), "x".into()] {
                accepted(|document| *field(&mut document.rules[0]) = Some(good));
            }
            let text = format!("Row 1 of rules: {name} must be one line of 1 to {most} printable characters");
            for bad in ["x".repeat(most + 1), String::new(), "a\nb".into(), "a\u{202e}b".into(), "a\u{1b}[2J".into()] {
                refused(&text, |document| *field(&mut document.rules[0]) = Some(bad));
            }
        }
    }

    /// Links with another codec, another hash or another version, which a CID as a text cannot have by accident.
    #[test]
    fn the_form_of_a_model() {
        accepted(|document| document.models[1].name = "x".repeat(63));
        // A name is a word of the publisher and no ID, so two models can have the same one.
        accepted(|document| document.models[1].name = document.models[0].name.clone());
        for name in ["", "Upper", "a--b", "a b", "1a", &"x".repeat(64), &dag("model")] {
            refused("Row 2 of models: name must be a lowercase name like evm-osaka", |document| {
                document.models[1].name = name.into();
            });
        }
        // The readers have a name of their own for the model without parts, and only that exact one.
        refused(
            "Row 2 of models: name must not be code-alone, which every reader calls the model without parts",
            |document| {
                document.models[1].name = CODE_ALONE.into();
            },
        );
        accepted(|document| document.models[1].name = format!("{CODE_ALONE}-2"));
        refused("Row 1 of models: model must link a dag-cbor block", |document| {
            document.models[0].model = raw("model");
        });
        type Field = fn(&mut Model) -> &mut Option<String>;
        let fields: [(&str, usize, Field); 3] = [
            ("summary", 160, |model| &mut model.summary),
            ("gaps", 160, |model| &mut model.gaps),
            ("details", 1200, |model| &mut model.details),
        ];
        for (name, most, field) in fields {
            for good in ["x".repeat(most), "é".repeat(most), "x".into()] {
                accepted(|document| *field(&mut document.models[0]) = Some(good));
            }
            let text = format!("Row 1 of models: {name} must be one line of 1 to {most} printable characters");
            for bad in ["x".repeat(most + 1), String::new(), "a\nb".into(), "a\u{1b}[2J".into()] {
                refused(&text, |document| *field(&mut document.models[0]) = Some(bad));
            }
        }
        // A catalog keeps the name beside the texts that the row has.
        let said = whole().models.iter().find(|row| row.name == "small-evm").unwrap().note();
        assert_eq!(said.len(), 4);
        assert_eq!((&*said["name"], &*said["gaps"]), ("small-evm", "It has no gas."));
        assert_eq!(model("other", "other-evm").note(), [("name".to_string(), "other-evm".to_string())].into());
    }

    #[test]
    fn a_known_link_has_version_1_and_sha_256() {
        let digest = [7; 32];
        for (prefix, good) in [
            (&[1, 0x71, 0x12, 0x20][..], true),
            (&[1, 0x55, 0x12, 0x20], false),
            (&[1, 0x70, 0x12, 0x20], false),
            // Keccak-256 is as long as SHA-256.
            (&[1, 0x71, 0x1b, 0x20], false),
            (&[0x12, 0x20], false),
        ] {
            let link = Value::Link([prefix, &digest].concat());
            let entries = [("format".into(), Value::Text(FORMAT.into())), ("older".into(), Value::List(vec![link]))];
            let read = Document::decode(&cbor::encode(&Value::Map(entries.into())).unwrap());
            assert_eq!(read.is_ok(), good, "{prefix:?}");
        }
    }

    #[test]
    fn the_form_of_a_replacement() {
        let long = |name: usize, version: usize| format!("{}:{}", "a".repeat(name), "1".repeat(version));
        for old in ["lean:4.37.1", "checker:3d42af42ff2d", "a:-", &long(16, 64), &dag("old")] {
            accepted(|document| document.replaced = vec![replacement(old, None, "wrong")]);
        }
        let spelled = |last: char| format!("{}{last}", &dag("old")[..58]);
        let other = ('a'..='z').map(spelled).find(|old| !valid(old, Codec::Dag)).unwrap();
        for old in [
            "",
            "lean",
            "lean:",
            ":4.37.1",
            "Lean:4.37.1",
            "lean4:4.37.1",
            "lean:4.37.1:1",
            "lean:4.37.1 ",
            "lean:V4",
            "lean:4_37",
            &long(17, 1),
            &long(1, 65),
            &raw("old"),
            &dag("old").to_uppercase(),
            &dag("old")[..58],
            &other,
        ] {
            refused("Row 1 of replaced: old must be the CID of a rule or a model", |document| {
                document.replaced = vec![replacement(old, None, "wrong")];
            });
        }
        refused("by is only for a rule or a model, and lean:4.37.1 is a program", |document| {
            document.replaced = vec![replacement("lean:4.37.1", Some(&dag("new")), "outdated")];
        });
        refused("by must link a dag-cbor block", |document| {
            document.replaced = vec![replacement(&dag("old"), Some(&raw("new")), "outdated")];
        });
        for kind in ["wrong", "outdated", "a-later-kind", &"a".repeat(32)] {
            accepted(|document| document.replaced[0].kind = kind.into());
        }
        for kind in ["", "Wrong", "a b", "a_b", &"a".repeat(33)] {
            refused("Row 1 of replaced: kind must be a word", |document| document.replaced[0].kind = kind.into());
        }
        accepted(|document| document.replaced[0].reason = "ä".repeat(160));
        for reason in ["", &"a".repeat(161), "a\tb"] {
            refused("Row 1 of replaced: reason must be one line of 1 to 160", |document| {
                document.replaced[0].reason = reason.into();
            });
        }
    }

    #[test]
    fn the_form_of_a_place() {
        let only = |place: Place| move |document: &mut Document| document.places = vec![place];
        for chain in ["eip155:1", "abc:-", "a-1:Aa_-9", "abcdefgh:1", &format!("abc:{}", "x".repeat(32))] {
            accepted(only(place(chain, 0, None)));
        }
        for chain in ["", "eip155", "eip155:", ":1", "ab:1", "abcdefghi:1", "Abc:1", "abc:1:2", "abc:a b", "a_c:1"] {
            refused("Row 1 of places: chain must be written as in CAIP-2", only(place(chain, 0, None)));
        }
        refused("chain must be written", only(place(&format!("abc:{}", "x".repeat(33)), 0, None)));
        accepted(only(place(CHAIN, notices::LAST_TIME, None)));
        for from in [notices::LAST_TIME + 1, u64::MAX] {
            refused("from must be a Unix time before the year 10000", only(place(CHAIN, from, None)));
        }
        let fork = |chain: &str, fork: &str| only(Place { fork: Some(fork.into()), ..place(chain, 0, Some("m")) });
        for bad in ["", "0x07C9462E", "0X07c9462e", "07c9462e", "0x7c9462e", "0x007c9462e", "0x+7c9462e", "cancun"] {
            refused("fork must be a fork ID like 0x07c9462e", fork(CHAIN, bad));
        }
        for good in ["cancun", "v1.2-3", "7", &"a".repeat(32)] {
            accepted(fork("solana:x", good));
        }
        for bad in ["", "Cancun", "a b", "a:b", &"a".repeat(33)] {
            refused("fork must be a word of 1 to 32", fork("solana:x", bad));
        }
        refused("model must link a dag-cbor block", |document| document.places[0].model = Some(raw("model")));
        accepted(|document| document.places[1].reason = Some("a".repeat(160)));
        for reason in ["", &"a".repeat(161), "a\u{2028}b"] {
            refused("Row 2 of places: reason must be one line", |document| {
                document.places[1].reason = Some(reason.into());
            });
        }
        // Rows for the same chain and time have the same fork, or none has one. Another chain can have another one.
        let two = |first: Option<&str>, second: Option<&str>, chain: &str| {
            let fork = |fork: Option<&str>, place: Place| Place { fork: fork.map(String::from), ..place };
            let places = vec![fork(first, place(CHAIN, 7, None)), fork(second, place(chain, 7, Some("model")))];
            move |document: &mut Document| document.places = places
        };
        accepted(two(Some(BEFORE), Some(BEFORE), CHAIN));
        accepted(two(None, None, CHAIN));
        accepted(two(Some(BEFORE), Some(AFTER), "eip155:10"));
        for (first, second) in [(Some(BEFORE), Some(AFTER)), (Some(BEFORE), None), (None, Some(AFTER))] {
            refused("Row 2 of places: It has another fork than the row before", two(first, second, CHAIN));
        }
    }

    #[test]
    fn the_form_of_a_proof() {
        // What a proof answers is only in the proof. A row that says it all the same has an unknown key, with any value.
        for claim in [Value::Text("MAYBE".into()), Value::Null] {
            accepted(|document| drop(document.proofs[0].others.insert("claim".into(), claim)));
        }
        refused("rule must link a dag-cbor block", |document| document.proofs[0].rule = raw("rule"));
        refused("proof must link a raw block", |document| document.proofs[0].proof = dag("proof"));
        refused("library must link a dag-cbor block", |document| document.proofs[0].library = Some(raw("library")));
        refused("code must link a raw block", |document| document.proofs[0].code = Some(dag("code")));
        refused("code links something else than the contract", |document| document.proofs[0].code = Some(raw("other")));
        let long = format!("{}00", digest("code"));
        for contract in ["", &digest("code")[2..], &long] {
            refused("contract must be the SHA-256 of a contract", |document| {
                document.proofs[0] = Proof { contract: contract.into(), code: None, ..document.proofs[0].clone() };
            });
        }
        // Nobody can write it in another way.
        let mut document = whole();
        document.proofs[0].contract = digest("code").to_uppercase();
        assert!(document.raw().is_err());
    }

    #[test]
    fn up_to_four_proofs_for_one_question_in_a_document_and_in_each_page() {
        let four = |rule: &str, count: usize| -> Vec<Proof> {
            (0..count).map(|name| proof(rule, "code", &name.to_string())).collect()
        };
        let sorted = |mut proofs: Vec<Proof>| {
            proofs.sort_by_cached_key(Row::order);
            proofs
        };
        accepted(|document| document.proofs = sorted(four("a", 4)));
        // Another rule or another contract is another question.
        let other = (0..4).map(|name| proof("a", "other", &name.to_string())).collect();
        accepted(|document| document.proofs = sorted([four("a", 4), four("b", 4), other].concat()));
        refused("There are more than 4 proofs for this rule and contract", |document| {
            document.proofs = sorted(four("a", 5));
        });
        let page = |count| Page { proofs: sorted(four("a", count)), ..Page::default() };
        assert!(page(5).raw().unwrap_err().text.contains("more than 4 proofs"));
        assert!(Page::decode(&page(5).encoded().unwrap()).unwrap_err().text.contains("more than 4 proofs"));
        let raw = page(4).raw().unwrap();
        assert_eq!(Page::decode(&raw).unwrap(), page(4));
        // A page without proofs is none.
        assert_eq!(page(0).raw().unwrap_err().text, "Invalid page of proofs. It has no proofs");
        assert!(Page::decode(b"\xa1\x66format\x70ethotype-page-v1").unwrap_err().text.contains("It has no proofs"));
        // Together they can have more.
        let (document, page) = (Document { proofs: sorted(four("a", 4)), ..Document::default() }, page(1));
        let all = document.proofs.iter().chain(&page.proofs);
        assert_eq!(all.filter(|proof| proof.is_about(&dag("a"), &digest("code"))).count(), 5);
    }

    #[test]
    fn older_pages_and_addresses() {
        let pages = |count: usize| (0..count).map(|name| dag(&name.to_string())).collect::<Vec<_>>();
        accepted(|document| document.older = pages(16));
        refused("older is too long. It has 17 pages", |document| document.older = pages(17));
        refused("older links the same page twice", |document| document.older = vec![dag("a"), dag("b"), dag("a")]);
        refused("older must link a dag-cbor block", |document| document.older = vec![raw("page")]);

        let set = |addresses: &[&str]| {
            let addresses = addresses.iter().map(|address| address.to_string()).collect();
            move |document: &mut Document| document.indexers = addresses
        };
        let numbered: Vec<_> = (0..9).map(|name| format!("https://{name}.example")).collect();
        let numbered: Vec<_> = numbered.iter().map(String::as_str).collect();
        accepted(set(&numbered[..8]));
        refused("indexers is too long. It has 9 addresses", set(&numbered));
        let long = |size: usize| format!("https://{}", "a".repeat(size - 8));
        accepted(set(&["https://one.example", "https://two.example:8443", "https://two.example:65535", &long(255)]));
        for bad in [
            "",
            "https://",
            "one.example",
            "http://one.example",
            "https://one.example/",
            "https://one.example/path",
            "https://one.example?a",
            "https://me@one.example",
            "https://One.example",
            "HTTPS://one.example",
            "https://one.example:",
            "https://one.example:0",
            "https://one.example:65536",
            "https://one.example,https://two.example",
            "https://one.example,https://one.example",
            "none",
            &long(256),
        ] {
            refused("indexers must be HTTPS addresses", set(&[bad]));
        }
        refused("the same address twice", set(&["https://one.example", "https://one.example"]));
        refused("blocks has an empty block", |document| document.blocks[1].clear());
    }

    #[test]
    fn a_broken_file_is_an_error_and_never_a_panic() {
        // Every place of the small files, and some hundred places all over each large one.
        let check = |name: &str| {
            let good = file(name);
            let step = if good.len() < 1000 { 1 } else { good.len() / 700 };
            let mut changed = good.clone();
            for at in (0..good.len()).step_by(step) {
                assert!(Document::decode(&good[..at]).is_err() && Page::decode(&good[..at]).is_err(), "{name} {at}");
                // Another byte gives an error or another document, which has the bytes that were read.
                for mask in [1, 0x20, 0x80, 0xff] {
                    changed[at] = good[at] ^ mask;
                    if let Ok(document) = Document::decode(&changed) {
                        assert!(document.raw().unwrap() == changed, "{name} {at} {mask}");
                    }
                }
                changed[at] = good[at];
            }
        };
        thread::scope(|scope| DOCUMENTS.iter().for_each(|name| drop(scope.spawn(move || check(name)))));
    }

    #[test]
    fn who_may_say_what() {
        let (rule, model) = (dag("rule"), dag("model"));
        let programs = ["lean:4.37.1", "checker:3d42af42ff2d"];
        let says = |old: &str| vec![replacement(old, None, "wrong")];
        let none: &[Replaced] = &[];
        let speaks = |used: Used, old: &str| {
            let rows = says(old);
            (replaced(used, &[none, &rows], none).is_some(), replaced(used, &[], &rows).is_some())
        };
        assert_eq!(speaks(Used::Rule(&rule), &rule), (true, false));
        assert_eq!(speaks(Used::Model(&model), &model), (true, true));
        for program in programs {
            assert_eq!(speaks(Used::Program(program), program), (false, true));
        }
        // A word that is about another program or another version says nothing here.
        for other in ["lean:4.38.0", "other:1.0", &rule] {
            assert_eq!(speaks(Used::Program("lean:4.37.1"), other), (false, false));
        }
        assert_eq!(replaced(Used::Rule(&rule), &[], none), None);
    }

    #[test]
    fn a_replacement_that_is_not_outdated_is_wrong() {
        let old = dag("old");
        let row = |kind: &str| vec![replacement(&old, Some(&dag(kind)), kind)];
        for (kind, wrong) in [("outdated", false), ("wrong", true), ("a-later-kind", true)] {
            let rows = row(kind);
            let found = replaced(Used::Rule(&old), &[&rows], &[]).unwrap();
            assert_eq!((found, found.is_wrong()), (&rows[0], wrong));
        }
        // Of several lists the one that says wrong counts, and else the first one.
        let (outdated, wrong, later) = (row("outdated"), row("wrong"), row("a-later-kind"));
        assert_eq!(replaced(Used::Model(&old), &[&outdated, &wrong], &later), Some(&wrong[0]));
        assert_eq!(replaced(Used::Model(&old), &[&outdated], &later), Some(&later[0]));
        assert_eq!(replaced(Used::Model(&old), &[&later, &wrong], &outdated), Some(&later[0]));
        assert_eq!(replaced(Used::Rule(&old), &[&outdated], &later), Some(&outdated[0]));
    }

    #[test]
    fn a_row_leads_to_the_current_rule() {
        let [a, b, c, d] = ["a", "b", "c", "d"].map(dag);
        let rows = |pairs: &[(&str, Option<&str>)]| -> Vec<Replaced> {
            pairs.iter().map(|(old, by)| replacement(old, *by, "outdated")).collect()
        };
        let list = rows(&[(&a, Some(&b)), (&b, Some(&c)), (&d, None), ("lean:4.37.1", None)]);
        assert_eq!(current(&list, &a).unwrap(), [&a, &b, &c]);
        assert_eq!(current(&list, &b).unwrap(), [&b, &c]);
        // Without a row it is the current one, and a row without a successor leads nowhere.
        for last in [&c, &d, "lean:4.37.1"] {
            assert_eq!(current(&list, last).unwrap(), [last]);
        }
        // Every start that leads into the circle is an error, and no other one.
        let circle = rows(&[(&a, Some(&b)), (&b, Some(&c)), (&c, Some(&b))]);
        for start in [&a, &b, &c] {
            assert!(current(&circle, start).unwrap_err().text.contains("go round in a circle"));
        }
        assert_eq!(current(&circle, &d).unwrap(), [&d]);
        assert!(current(&rows(&[(&a, Some(&a))]), &a).is_err());
    }

    #[test]
    fn a_fork_has_only_a_start() {
        let (lending, home) = (lending(), home());
        let lists = [&lending, &home];
        assert_eq!(describe(&lists, EVM, CHAIN, NOW, Some(BEFORE)), yes(true));
        assert_eq!(describe(&lists, EVM, CHAIN, AMSTERDAM - 1, Some(BEFORE)), yes(true));
        assert_eq!(
            why(describe(&lists, EVM, CHAIN, AMSTERDAM, None)),
            "The model does not describe eip155:1 as it is since 2027-01-26T14:40:23Z. Amsterdam changes the EVM."
        );
        // Before the first row nobody has said anything.
        let first = lending.places[0].from;
        assert_eq!(describe(&lists, EVM, CHAIN, first, None), yes(false));
        assert!(why(describe(&lists, EVM, CHAIN, first - 1, None)).contains("only from a later time on"));
    }

    #[test]
    fn a_fork_that_a_service_reports_must_be_the_one_in_the_list() {
        let lending = lending();
        assert_eq!(
            why(describe(&[&lending], EVM, CHAIN, NOW, Some("0x11111111"))),
            "eip155:1 runs the fork 0x11111111, and the model is listed for the fork 0x07c9462e at this time."
        );
        // Also if only the clock is wrong. What the service says can hold anything.
        assert!(matches!(describe(&[&lending, &home()], EVM, CHAIN, AMSTERDAM - 1, Some(AFTER)), Described::No(_)));
        assert!(why(describe(&[&lending], EVM, CHAIN, NOW, Some("\u{1b}[2J"))).contains("\\x1b[2J"));
        // Without a report, or without a fork in one of the lists, the time counts alone.
        assert_eq!(describe(&[&lending], EVM, CHAIN, NOW, None), yes(false));
        let mut plain = lending.clone();
        plain.places = vec![Place { model: Some(EVM.into()), ..place(CHAIN, 0, None) }];
        for lists in [[&plain, &lending], [&lending, &plain], [&plain, &plain]] {
            assert_eq!(describe(&lists, EVM, CHAIN, NOW, Some(BEFORE)), yes(false));
        }
    }

    #[test]
    fn every_list_that_knows_the_model_has_to_agree() {
        let (home, mut later) = (home(), lending());
        let last = later.places.last_mut().unwrap();
        (last.model, last.reason) = (Some(EVM.into()), None);
        assert_eq!(describe(&[&later], EVM, CHAIN, AMSTERDAM, Some(AFTER)), yes(true));
        for lists in [[&later, &home], [&home, &later]] {
            assert!(why(describe(&lists, EVM, CHAIN, AMSTERDAM, Some(AFTER))).contains("Amsterdam changes the EVM."));
        }
        // A list that does not know the model on this chain says nothing about it.
        let own = Document { places: vec![place(CHAIN, 0, Some("own"))], ..Document::default() };
        assert_eq!(describe(&[&own, &home], &dag("own"), CHAIN, NOW, Some(BEFORE)), yes(false));
        // Another chain, another model and no list at all.
        for lists in [&[&home][..], &[&home, &own], &[]] {
            let other = why(describe(lists, EVM, "eip155:10", NOW, None));
            assert_eq!(other, "No list says that the model describes eip155:10.");
            assert!(why(describe(lists, &dag("other"), CHAIN, NOW, None)).starts_with("No list says"));
        }
    }

    #[test]
    fn a_new_model_ends_the_others() {
        let rows = |rows: &[(u64, Option<&str>)]| -> Vec<Place> {
            rows.iter().map(|(from, model)| place(CHAIN, *from, *model)).collect()
        };
        let list = rows(&[(0, Some("a")), (9, Some("b"))]);
        let here = |model: &str, time: u64| describes(&[&list], &dag(model), CHAIN, time, None);
        assert_eq!((here("a", 8), here("b", 9)), (yes(false), yes(false)));
        assert!(why(here("a", 9)).contains("does not describe eip155:1 as it is since 1970-01-01T00:00:09Z."));
        assert!(why(here("b", 8)).contains("does not describe eip155:1 as it is since 1970-01-01T00:00:00Z."));
        let gone = |list: &[Place]| -> Vec<(String, u64)> {
            ended(list).iter().map(|end| (end.model.to_string(), end.from)).collect()
        };
        assert_eq!(gone(&list), [(dag("a"), 9)]);
        // A row for the same time lets a model go on, and a time without a model ends all.
        assert_eq!(gone(&rows(&[(0, Some("a")), (9, Some("a")), (9, Some("b"))])), []);
        let all = rows(&[(0, Some("a")), (0, Some("b")), (9, None), (10, Some("a"))]);
        assert_eq!(gone(&all), [(dag("a"), 9), (dag("b"), 9)]);
        // Each chain is alone.
        let two = [rows(&[(0, Some("a"))]), vec![place("eip155:2", 5, Some("b"))]].concat();
        assert_eq!(gone(&two), []);
        let places = lending().places;
        assert_eq!(ended(&places), [Ended { model: EVM, chain: CHAIN, from: AMSTERDAM }]);
    }

    #[test]
    fn fork_ids_continue_each_other() {
        let places = lending().places;
        assert_eq!(places.len(), 5);
        for pair in places.windows(2) {
            assert_eq!(
                next_fork(pair[0].fork.as_ref().unwrap(), pair[1].from).unwrap(),
                *pair[1].fork.as_ref().unwrap()
            );
        }
        // A fork that is missing shows.
        assert_ne!(next_fork(places[0].fork.as_ref().unwrap(), places[2].from).unwrap(), "0xcba2a1c0");
        // The CRC-32 of eight zeros, and of the text 12345678.
        assert_eq!(next_fork("0x00000000", 0).unwrap(), "0x6522df69");
        assert_eq!(next_fork("0x00000000", u64::from_be_bytes(*b"12345678")).unwrap(), "0x9ae0daaf");
        for bad in ["", "07c9462e", "0x07C9462E", "0x7c9462e"] {
            assert!(next_fork(bad, 0).unwrap_err().text.contains("Expected a fork ID"));
        }
    }

    #[test]
    fn the_end_in_one_list_does_not_end_another_model() {
        let until = |model: &str, chain: &str, end: u64, reason: &str| {
            vec![place(chain, 0, Some(model)), Place { reason: Some(reason.into()), ..place(chain, end, None) }]
        };
        let one = until("a", CHAIN, 1000, "A ends");
        let two = until("b", CHAIN, 5000, "B ends");
        let three = until("a", "eip155:5", 9000, "Later");
        let lists: [&[Place]; 3] = [&one, &two, &three];
        for (time, expected) in [(500, [true, true]), (2000, [false, true]), (6000, [false, false])] {
            let found = ["a", "b"].map(|model| describes(&lists, &dag(model), CHAIN, time, None) == yes(false));
            assert_eq!(found, expected, "{time}");
        }
        assert!(why(describes(&lists, &dag("a"), CHAIN, 2000, None)).ends_with("A ends"));
        assert_eq!(describes(&lists, &dag("a"), "eip155:5", 2000, None), yes(false));
        // Of two lists about the same model and chain the earlier end counts.
        let late = until("a", CHAIN, 5000, "Late");
        assert!(why(describes(&[&late, &one], &dag("a"), CHAIN, 2000, None)).ends_with("A ends"));
    }

    /// Nobody may ask for a page.
    fn nothing(_: &str, _: usize) -> Result<Vec<u8>> {
        panic!("no page is needed")
    }

    /// Something that takes so many bytes in a document or a page.
    fn weight(size: usize) -> Others {
        [("weight".into(), Value::Bytes(vec![7; size]))].into()
    }

    /// A document with these blocks that has exactly so many bytes.
    fn heavy(size: usize, blocks: Vec<Vec<u8>>) -> Document {
        let mut document = Document { blocks, others: weight(size / 2), ..whole() };
        let rest = size - document.encoded().unwrap().len();
        document.others = weight(size / 2 + rest);
        assert_eq!(document.raw().unwrap().len(), size);
        document
    }

    #[test]
    fn a_large_document_gives_away_its_largest_blocks_first() {
        let block = |letter: u8, size: usize| vec![letter; size];
        let blocks = vec![block(b'a', 100), block(b'b', 300), block(b'c', 200), block(b'd', 200), block(b'e', 300)];
        let left = |above: usize| {
            let before = heavy(FULL + above, blocks.clone());
            let (after, pages) = before.clone().shrink(&nothing).unwrap();
            assert_eq!((pages.len(), &after), (0, &Document { blocks: after.blocks.clone(), ..before }));
            assert!(after.raw().unwrap().len() <= FULL);
            String::from_utf8(after.blocks.iter().map(|block| block[0]).collect()).unwrap()
        };
        assert_eq!(left(0), "abcde");
        // A block takes three bytes more than it has, or two if it is short.
        assert_eq!((left(1), left(303)), ("abcd".into(), "abcd".into()));
        assert_eq!((left(304), left(606)), ("acd".into(), "acd".into()));
        assert_eq!((left(607), left(808)), ("ac".into(), "ac".into()));
        assert_eq!((left(809), left(1010)), ("a".into(), "a".into()));
        assert_eq!(left(1011), "");
    }

    #[test]
    fn proofs_move_into_a_page_when_no_block_is_left() {
        // The list of blocks takes eight bytes and this block 102.
        let before = heavy(FULL + 110, vec![vec![7; 100]]);
        let (after, pages) = before.clone().shrink(&nothing).unwrap();
        assert_eq!((pages.len(), after.raw().unwrap().len()), (0, FULL));
        assert_eq!((&after.proofs, after.blocks.len()), (&before.proofs, 0));

        let before = heavy(FULL + 111, vec![vec![7; 100]]);
        let (after, pages) = before.clone().shrink(&nothing).unwrap();
        let page = Page { proofs: before.proofs.clone(), ..Page::default() };
        assert_eq!(pages, slice::from_ref(&page));
        // The new page is read before the older ones, and nothing else changes.
        let key = cid(&page.raw().unwrap(), Codec::Dag);
        let older = [slice::from_ref(&key), &before.older].concat();
        assert_eq!(after, Document { proofs: vec![], blocks: vec![], older, ..before.clone() });
        // The same proofs again are already there.
        let again = Document { proofs: before.proofs.clone(), ..after.clone() };
        assert_eq!(again.shrink(&nothing).unwrap(), (after.clone(), vec![]));
        // A document that is still large has nothing more to give, up to the size of a block.
        let large = heavy(limits::BLOCK, vec![]);
        let (after, _) = large.shrink(&nothing).unwrap();
        assert!(after.proofs.is_empty() && after.raw().unwrap().len() > FULL);
        assert_eq!(after.clone().shrink(&nothing).unwrap(), (after, vec![]));
        let wide = Document { others: weight(limits::BLOCK), ..whole() };
        assert!(wide.shrink(&nothing).unwrap_err().text.contains("too large for one block"));
    }

    /// A page with one proof, and so many bytes beside it.
    fn single(name: &str, size: usize) -> Page {
        Page { proofs: vec![Proof { others: weight(size), ..proof(name, "x", "x") }], ..Page::default() }
    }

    /// A document with these older pages that has to move its own proof into a new one.
    fn with_pages(own: Proof, pages: &[Page]) -> (Document, BTreeMap<String, Vec<u8>>) {
        let blocks: Vec<_> = pages.iter().map(|page| page.raw().unwrap()).collect();
        let older: Vec<_> = blocks.iter().map(|block| cid(block, Codec::Dag)).collect();
        let document =
            Document { proofs: vec![own], older: older.clone(), others: weight(FULL), ..Document::default() };
        (document, older.into_iter().zip(blocks).collect())
    }

    #[test]
    fn the_two_smallest_of_too_many_pages_become_one() {
        let pages: Vec<_> = (0..16).map(|at| single(&at.to_string(), 100 * (16 - at))).collect();
        let key = |page: &Page| cid(&page.raw().unwrap(), Codec::Dag);
        let own = proof("own", "x", "x");
        // With the new one these are 16.
        let (document, _) = with_pages(own.clone(), &pages[..15]);
        let (after, new) = document.shrink(&nothing).unwrap();
        assert_eq!((after.older.len(), new.len()), (16, 1));

        // The new page is the smallest one here, so it goes together with the last one, in its own place.
        let (document, blocks) = with_pages(own.clone(), &pages);
        let asked = Cell::new(0);
        let get = |key: &str, limit: usize| {
            assert_eq!(limit, limits::BLOCK);
            asked.set(asked.get() + 1);
            Ok(blocks[key].clone())
        };
        let (after, new) = document.shrink(&get).unwrap();
        let mut proofs = vec![own.clone(), pages[15].proofs[0].clone()];
        proofs.sort_by_cached_key(Row::order);
        assert_eq!((asked.get(), &new), (16, &vec![Page { proofs, ..Page::default() }]));
        let older: Vec<_> = new.iter().chain(&pages[..15]).map(key).collect();
        assert_eq!(after.older, older);

        // Here two others are smaller. The new page is published beside the one that they become.
        let own = Proof { others: weight(5000), ..own };
        let (document, blocks) = with_pages(own.clone(), &pages);
        let (after, new) = document.shrink(&|key, _| Ok(blocks[key].clone())).unwrap();
        let mut proofs = [pages[14].proofs.clone(), pages[15].proofs.clone()].concat();
        proofs.sort_by_cached_key(Row::order);
        let expected = [Page { proofs: vec![own], ..Page::default() }, Page { proofs, ..Page::default() }];
        assert_eq!(new, expected);
        let older: Vec<_> = new[..1].iter().chain(&pages[..14]).chain(&new[1..]).map(key).collect();
        assert_eq!(after.older, older);
        assert_eq!(after.older.len(), 16);
    }

    #[test]
    fn a_page_that_has_everything_of_another_one_stays() {
        let mut pages: Vec<_> = (0..16).map(|at| single(&at.to_string(), 3000)).collect();
        let (small, own) = (proof("0", "x", "x"), proof("own", "x", "x"));
        pages[4] = Page { proofs: vec![small.clone(), own.clone()], others: unknown() };
        pages[4].proofs.sort_by_cached_key(Row::order);
        let (document, blocks) = with_pages(own.clone(), &pages);
        let known = document.older.clone();
        let (after, new) = document.shrink(&|key, _| Ok(blocks[key].clone())).unwrap();
        assert_eq!((new, after.older.len()), (vec![], 16));
        assert_eq!(after.older[0], known[4]);
        // Of the same proof in two pages the row of the first one stays, and so do the unknown keys of both.
        let first = Page { proofs: vec![Proof { library: Some(dag("library")), ..own.clone() }], others: weight(1) };
        let both = first.clone().with(pages[4].clone());
        assert_eq!(both.proofs.iter().find(|proof| proof.rule == own.rule), Some(&first.proofs[0]));
        assert_eq!(both.proofs.len(), 2);
        assert_eq!(both.others.len(), unknown().len() + 1);
    }

    #[test]
    fn publishing_fails_if_there_is_no_room() {
        // The page with all proofs is too large for one block.
        let proofs = vec![Proof { others: weight(limits::BLOCK), ..proof("a", "x", "x") }];
        let document = Document { proofs, ..Document::default() };
        let error = document.shrink(&nothing).unwrap_err().text;
        assert!(error.starts_with("Invalid page of proofs. It is too large for one block."), "{error}");
        // The two smallest pages are too large for one.
        let pages: Vec<_> = (0..16).map(|at| single(&at.to_string(), limits::BLOCK / 2)).collect();
        let own = Proof { others: weight(limits::BLOCK / 2), ..proof("own", "x", "x") };
        let (document, blocks) = with_pages(own, &pages);
        let get = |key: &str, _: usize| Ok(blocks[key].clone());
        let error = document.shrink(&get).unwrap_err().text;
        assert!(error.starts_with("The document has 16 older pages, and the two smallest cannot become one."));
        assert!(error.contains("too large for one block"), "{error}");
        // Together they have a fifth proof for one question.
        let mut pages: Vec<_> = (0..16).map(|at| single(&at.to_string(), 3000)).collect();
        let mut four: Vec<_> = (0..4).map(|name| proof("own", "x", &name.to_string())).collect();
        four.sort_by_cached_key(Row::order);
        pages[9] = Page { proofs: four, ..Page::default() };
        let (document, blocks) = with_pages(proof("own", "x", "x"), &pages);
        let error = document.shrink(&|key, _| Ok(blocks[key].clone())).unwrap_err().text;
        assert!(error.contains("cannot become one") && error.contains("more than 4 proofs"), "{error}");
        // A page that cannot be read is an error too.
        let (document, _) = with_pages(proof("own", "x", "x"), &pages);
        assert!(document.clone().shrink(&|_, _| Err(invalid!("no block"))).unwrap_err().text.contains("no block"));
        assert!(document.shrink(&|_, _| Ok(b"other".to_vec())).unwrap_err().text.contains("Invalid page of proofs"));
    }
}
