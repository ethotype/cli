//! The root, `pcc-root-v1`: the one block that a domain names. It says where the rules, the notices and the proofs of a
//! publisher are. A later version can add another type, which this one ignores.
use crate::{
    catalog,
    content::{self, Codec, cid, valid},
    document::{self, Document},
    error::Result,
    gateway, invalid, ipfs, json, limits, need, notices,
    world::World,
};
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;

pub const FORMAT: &str = "pcc-root-v1";
pub const LIMIT: usize = 4096;
pub const MAX_PROOFS: usize = 4;
/// The types that this version knows.
const TYPES: [&str; 3] = ["rules", "notices", "proofs"];

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Root {
    /// The CID of a catalog.
    pub rules: Option<String>,
    /// The CID of a list of notices about models.
    pub notices: Option<String>,
    /// Indexes of proofs, each a CID or an IPNS name. Hints, because Lean checks every proof.
    pub proofs: Vec<String>,
    /// Entries of other types. A reader ignores them. Whoever publishes a new root keeps them.
    pub others: BTreeMap<String, Value>,
}

/// Whether a value has one spelling for every reader: its numbers are whole and below 2^64.
fn plain(value: &Value) -> bool {
    match value {
        Value::Number(number) => number.is_u64(),
        Value::Array(values) => values.iter().all(plain),
        Value::Object(values) => values.values().all(plain),
        _ => true,
    }
}

impl Root {
    /// The block, if this is all that a root must be.
    pub fn raw(&self) -> Result<Vec<u8>> {
        let Self { rules, notices, proofs, others } = self;
        let raw = |key: &Option<String>| key.as_ref().is_none_or(|key| valid(key, Codec::Raw));
        need!(raw(rules), "The rules of a root are the CID of a catalog");
        need!(raw(notices), "The notices of a root are the CID of a list of notices");
        need!(
            proofs.len() <= MAX_PROOFS && proofs.iter().all(|index| ipfs::is_index(index)),
            "A root has at most {MAX_PROOFS} indexes of proofs, each a CID or an IPNS name"
        );
        need!(rules.is_some() || notices.is_some() || !proofs.is_empty(), "A root needs rules, notices or proofs");
        let named =
            |name: &String| content::slug(name) && name.len() <= 63 && name != "format" && !TYPES.contains(&&**name);
        need!(
            others.iter().all(|(name, value)| named(name) && plain(value)),
            "A type in a root has a name of small letters, digits and hyphens, and its numbers are whole"
        );
        let mut whole: Map<String, Value> = others.clone().into_iter().collect();
        whole.insert("format".into(), json!(FORMAT));
        whole.extend(rules.iter().map(|key| ("rules".into(), json!(key))));
        whole.extend(notices.iter().map(|key| ("notices".into(), json!(key))));
        if !proofs.is_empty() {
            whole.insert("proofs".into(), json!(proofs));
        }
        let raw = json::canonical(&Value::Object(whole)).into_bytes();
        need!(raw.len() <= LIMIT, "A root has at most {LIMIT} bytes");
        Ok(raw)
    }

    /// Put what a command has published into this root, and leave everything else as it is. Also says what became of
    /// each type.
    pub fn with(&self, new: Part) -> (Self, String) {
        let mut root = self.clone();
        let mut said = vec![];
        let mut say = |name: &str, old: bool, new: Option<(bool, bool)>| {
            let word = match new {
                None if old => "kept",
                None => return,
                Some((true, _)) => "as before",
                Some((_, true)) if old => "replaced",
                Some((_, true)) => "new",
                Some(_) => "removed",
            };
            said.push(format!("{name} {word}"));
        };
        say("rules", self.rules.is_some(), new.rules.as_ref().map(|key| (self.rules.as_ref() == Some(key), true)));
        say(
            "notices",
            self.notices.is_some(),
            new.notices.as_ref().map(|key| (self.notices.as_ref() == Some(key), true)),
        );
        let proofs = new.proofs.as_ref().filter(|proofs| !(proofs.is_empty() && self.proofs.is_empty()));
        say("proofs", !self.proofs.is_empty(), proofs.map(|proofs| (*proofs == self.proofs, !proofs.is_empty())));
        self.others.keys().for_each(|name| say(&format!("{name}, which this version does not know,"), true, None));
        root.rules = new.rules.or(root.rules);
        root.notices = new.notices.or(root.notices);
        root.proofs = new.proofs.unwrap_or(root.proofs);
        (root, said.join(", "))
    }

    /// The types that this root has and that a new one has not or has otherwise, apart from what the command with the
    /// new one has published itself.
    pub fn lost(&self, new: &Self, part: &Part) -> Vec<String> {
        let known = [
            ("rules", part.rules.is_none() && self.rules.is_some() && self.rules != new.rules),
            ("notices", part.notices.is_none() && self.notices.is_some() && self.notices != new.notices),
            ("proofs", part.proofs.is_none() && !self.proofs.is_empty() && self.proofs != new.proofs),
        ];
        let known = known.into_iter().filter(|(_, lost)| *lost).map(|(name, _)| name.to_string());
        let others = self.others.iter().filter(|(name, value)| new.others.get(*name) != Some(value));
        known.chain(others.map(|(name, _)| name.clone())).collect()
    }
}

/// What one command publishes for a domain. None leaves this type of the present root as it is.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Part {
    pub rules: Option<String>,
    pub notices: Option<String>,
    /// An empty list takes the proofs away.
    pub proofs: Option<Vec<String>>,
}

impl Part {
    /// A root with this part and nothing else.
    pub fn root(&self) -> Root {
        Root::default().with(self.clone()).0
    }

    /// The CID of that root.
    pub fn key(&self) -> Result<String> {
        Ok(cid(&self.root().raw()?, Codec::Raw))
    }
}

pub fn decode(raw: &[u8]) -> Result<Root> {
    let wrong = || invalid!("Expected a canonical Ethotype root in the format {FORMAT}");
    let Ok(Value::Object(mut whole)) = json::parse(raw) else { return Err(wrong()) };
    let advice = "Use the CID of the root that names it, which ethotype build and ethotype publish print";
    match whole.remove("format").as_ref().and_then(Value::as_str) {
        Some(FORMAT) => {}
        Some(catalog::FORMAT) => return Err(invalid!("This is the CID of a catalog. {advice}")),
        Some(notices::FORMAT) => return Err(invalid!("This is the CID of a list of notices. {advice}")),
        _ => return Err(wrong()),
    }
    // A known type with a value that it cannot have makes the whole block wrong.
    let mut key = |name: &str| match whole.remove(name) {
        None => Ok(None),
        Some(Value::String(key)) => Ok(Some(key)),
        Some(_) => Err(wrong()),
    };
    let (rules, notices) = (key("rules")?, key("notices")?);
    let text = |value: &Value| value.as_str().map(String::from).ok_or_else(wrong);
    let proofs = match whole.remove("proofs") {
        None => vec![],
        Some(Value::Array(indexes)) => indexes.iter().map(text).collect::<Result<_>>()?,
        Some(_) => return Err(wrong()),
    };
    let root = Root { rules, notices, proofs, others: whole.into_iter().collect() };
    // This also refuses an empty list of proofs.
    need!(root.raw()? == raw, "{}", wrong());
    Ok(root)
}

/// What the record of a domain names, or somebody who gives the CID in its place.
#[derive(Debug, Clone, PartialEq)]
pub enum Publisher {
    Document(Box<Document>),
    /// A root of version 0.3 and earlier.
    Root(Root),
}

impl Publisher {
    /// The CID says which of the two a block is: a document is DAG-CBOR, and a root is a raw block.
    pub fn decode(key: &str, raw: &[u8]) -> Result<Self> {
        if valid(key, Codec::Dag) {
            return Ok(Self::Document(Box::new(Document::decode(raw)?)));
        }
        decode(raw).map(Self::Root)
    }
}

/// Whether a record can name this CID.
pub fn is_key(text: &str) -> bool {
    valid(text, Codec::Raw) || valid(text, Codec::Dag)
}

/// Read the block of a root, or say what it is if it is another list of this program.
pub fn get(get: &dyn Fn(&str, usize) -> Result<Vec<u8>>, key: &str) -> Result<Root> {
    decode(&get(key, catalog::LIMIT)?)
}

/// Whether this can only name a publisher and all of its rules: a domain, or the CID of a root.
pub fn is_reference(text: &str) -> bool {
    valid(text, Codec::Raw) || text.contains('.') && !text.contains('/')
}

/// The same, also for the CID of a document. A rule has a CID of the same kind, so its block is read.
pub fn is_publisher(world: &dyn World, text: &str) -> bool {
    let document = || world.get(text, limits::BLOCK).is_ok_and(|raw| document::is_one(&raw));
    is_reference(text) || valid(text, Codec::Dag) && document()
}

/// What a publisher says, with the block that says it.
#[derive(Debug, Clone, PartialEq)]
pub struct Found {
    pub key: String,
    pub raw: Vec<u8>,
    pub publisher: Publisher,
}

impl Found {
    /// Where the proofs of this publisher are. A document lists its own, so that is the document itself.
    pub fn proofs(&self) -> Vec<String> {
        match &self.publisher {
            Publisher::Document(document) if document.proofs.is_empty() && document.older.is_empty() => vec![],
            Publisher::Document(_) => vec![self.key.clone()],
            Publisher::Root(root) => root.proofs.clone(),
        }
    }
}

/// What a domain says now, or what the block with this CID says.
pub fn load(world: &dyn World, source: &str, browse: bool) -> Result<Found> {
    let key = if is_key(source) { source.into() } else { world.domain(source, browse)? };
    let raw = world.get(&key, if valid(&key, Codec::Dag) { limits::BLOCK } else { catalog::LIMIT })?;
    let publisher = Publisher::decode(&key, &raw)?;
    if let Publisher::Document(document) = &publisher {
        gateway::bring(&document.blocks);
    }
    Ok(Found { key, raw, publisher })
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_cid_says_which_format_a_publisher_uses() {
        let document = Document { indexers: vec!["https://example.org".into()], ..Document::default() };
        let root = Root { rules: Some(cid(b"rules", Codec::Raw)), ..Root::default() };
        let (new, old) = (document.raw().unwrap(), root.raw().unwrap());
        let read = |raw: &[u8], codec| Publisher::decode(&cid(raw, codec), raw);
        assert_eq!(read(&new, Codec::Dag).unwrap(), Publisher::Document(Box::new(document)));
        assert_eq!(read(&old, Codec::Raw).unwrap(), Publisher::Root(root));
        assert!(read(&new, Codec::Raw).is_err() && read(&old, Codec::Dag).is_err());
        assert!(is_key(&cid(&new, Codec::Dag)) && is_key(&cid(&old, Codec::Raw)) && !is_key("example.org"));
    }

    use super::*;

    fn raw(text: &str) -> String {
        cid(text.as_bytes(), Codec::Raw)
    }

    fn index(text: &str) -> String {
        cid(text.as_bytes(), Codec::Dag)
    }

    #[test]
    fn a_root_is_read_as_it_was_written() {
        let (rules, notices, proofs) = (raw("rules"), raw("notices"), index("proofs"));
        let name = format!("k51{}", "a".repeat(59));
        let whole = Root {
            rules: Some(rules.clone()),
            notices: Some(notices.clone()),
            proofs: vec![proofs.clone(), name.clone()],
            others: [("attestations".into(), json!({"chain": 1, "schemas": ["x"]}))].into(),
        };
        let text = String::from_utf8(whole.raw().unwrap()).unwrap();
        assert_eq!(
            text,
            format!(
                "{{\"attestations\":{{\"chain\":1,\"schemas\":[\"x\"]}},\"format\":\"pcc-root-v1\",\
                 \"notices\":\"{notices}\",\"proofs\":[\"{proofs}\",\"{name}\"],\"rules\":\"{rules}\"}}"
            )
        );
        assert_eq!(decode(text.as_bytes()).unwrap(), whole);
        for root in [
            Root { rules: Some(rules.clone()), ..Root::default() },
            Root { notices: Some(notices.clone()), ..Root::default() },
            Root { proofs: vec![proofs.clone(); MAX_PROOFS], ..Root::default() },
        ] {
            assert_eq!(decode(&root.raw().unwrap()).unwrap(), root);
        }
        for (old, new) in [
            ("pcc-root-v1", "pcc-root-v2"),
            ("\"format\":\"pcc-root-v1\",", ""),
            ("{\"chain\"", "{ \"chain\""),
            ("\"chain\":1", "\"chain\":1.5"),
            ("\"chain\":1", "\"chain\":-1"),
            ("attestations", "Attestations"),
            ("attestations", "at\\u0065stations"),
            (&*rules, &*proofs),
            (&*notices, &*proofs),
            (&*format!("\"{rules}\""), "null"),
            (&*format!("\"{notices}\""), "[]"),
            (&*format!("[\"{proofs}\",\"{name}\"]"), "[]"),
            (&*format!("[\"{proofs}\",\"{name}\"]"), "null"),
            (&*format!("\"{name}\""), "1"),
            (&*name, &*rules),
            (&*name, "example.org"),
        ] {
            assert!(text.contains(old), "{old}");
            assert!(decode(text.replace(old, new).as_bytes()).is_err(), "{old} {new}");
        }
        for bad in [format!("{text}\n"), "{}".into(), "[]".into(), "x".into(), "{\"format\":\"pcc-root-v1\"}".into()] {
            assert!(decode(bad.as_bytes()).is_err(), "{bad}");
        }
    }

    #[test]
    fn a_root_has_strict_limits() {
        assert!(Root::default().raw().is_err());
        // What this version does not know is no reason to publish or to read a root.
        let others = |value: Value| Root { others: [("later".into(), value)].into(), ..Root::default() };
        assert!(others(json!("x")).raw().unwrap_err().text.contains("needs rules, notices or proofs"));
        let long = |size: usize| Root { rules: Some(raw("rules")), ..others(json!("x".repeat(size))) };
        let least = long(0).raw().unwrap().len();
        assert_eq!(long(LIMIT - least).raw().unwrap().len(), LIMIT);
        assert!(long(LIMIT - least + 1).raw().unwrap_err().text.contains("at most 4096 bytes"));
        let many = Root { proofs: vec![index("x"); MAX_PROOFS + 1], ..Root::default() };
        assert!(many.raw().unwrap_err().text.contains("at most 4 indexes"));
        for (name, value) in
            [("format", json!("x")), ("rules", json!("x")), ("Later", json!("x")), ("later", json!(-1))]
        {
            let root = Root { rules: Some(raw("rules")), others: [(name.into(), value)].into(), ..Root::default() };
            assert!(root.raw().is_err(), "{name}");
        }
    }

    #[test]
    fn another_list_says_what_it_is() {
        for (block, what) in [
            (format!("{{\"format\":\"{}\",\"properties\":{{}}}}", catalog::FORMAT), "the CID of a catalog"),
            (format!("{{\"format\":\"{}\",\"models\":{{}}}}", notices::FORMAT), "the CID of a list of notices"),
        ] {
            let err = decode(block.as_bytes()).unwrap_err().text;
            assert!(err.contains(what) && err.contains("ethotype publish"), "{err}");
        }
        assert!(decode(b"{\"format\":\"x\"}").unwrap_err().text.contains(FORMAT));
    }

    #[test]
    fn a_command_replaces_only_what_it_publishes() {
        let old = Root {
            rules: Some(raw("rules")),
            notices: Some(raw("notices")),
            proofs: vec![index("proofs")],
            others: [("later".into(), json!(["x"]))].into(),
        };
        let later = "later, which this version does not know, kept";
        let new = Part { rules: Some(raw("new")), proofs: Some(vec![index("new")]), ..Part::default() };
        let (root, said) = old.with(new.clone());
        assert_eq!(root, Root { rules: Some(raw("new")), proofs: vec![index("new")], ..old.clone() });
        assert_eq!(said, format!("rules replaced, notices kept, proofs replaced, {later}"));
        assert_eq!(
            root.with(new.clone()),
            (root.clone(), format!("rules as before, notices kept, proofs as before, {later}"))
        );
        let (root, said) = old.with(Part { notices: Some(raw("new")), ..Part::default() });
        assert_eq!(root, Root { notices: Some(raw("new")), ..old.clone() });
        assert_eq!(said, format!("rules kept, notices replaced, proofs kept, {later}"));
        let (root, said) = old.with(Part { proofs: Some(vec![]), ..Part::default() });
        assert_eq!(root, Root { proofs: vec![], ..old });
        assert_eq!(said, format!("rules kept, notices kept, proofs removed, {later}"));
        assert_eq!(Root::default().with(new).1, "rules new, proofs new");
        let none = Part { rules: Some(raw("new")), proofs: Some(vec![]), ..Part::default() };
        assert_eq!(Root::default().with(none).1, "rules new");
    }
}
