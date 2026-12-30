//! Offline hints from what publishers say: the names and descriptions of rules, and where proofs are. Never use them to
//! resolve a property.
use crate::{
    bundle, cache,
    catalog::{self, Catalog, Note},
    content::{Codec, cid, hex, sha256},
    document::Document,
    domains,
    error::{Error, Result},
    limits,
    publisher::{self, Found},
    sys,
};
use serde_json::{Value, json};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    ffi::OsStr,
    fs,
    os::unix::ffi::OsStrExt,
    path::{Path, PathBuf},
};

/// What a source says: its rules, and where its proofs are.
type Said = (Catalog, Vec<String>);

thread_local! {
    /// What this command has read, the last one at the end. A command runs in one thread.
    static SEEN: RefCell<Vec<(String, Said)>> = const { RefCell::new(vec![]) };
    /// The services that this command asks if nobody else has a proof.
    static INDEXERS: RefCell<Vec<String>> = const { RefCell::new(vec![]) };
    /// What could not be read of them: the service, and its own list or a page of it.
    static MISSED: RefCell<Vec<(String, String)>> = const { RefCell::new(vec![]) };
}

/// Remember which services to ask if nobody else has a proof. The user has not chosen them.
pub fn ask_too(indexers: Vec<String>) {
    INDEXERS.set(indexers);
    MISSED.with_borrow_mut(Vec::clear);
}

/// Whether a search goes on as if there were no such list, because this source is one of these services. part is the
/// source or a page of it. The answer names the service in the end.
pub fn does_without(source: &str, part: &str) -> bool {
    let optional = INDEXERS.with_borrow(|indexers| indexers.iter().any(|indexer| indexer == source));
    if optional {
        MISSED.with_borrow_mut(|missed| missed.push((source.into(), part.into())));
    }
    optional
}

/// Whether this part of a service could not be read before. Nobody waits for it again until the next ask_too.
pub fn is_missed(source: &str, part: &str) -> bool {
    MISSED.with_borrow(|missed| missed.iter().any(|known| known.0 == source && known.1 == part))
}

/// The services with something that could not be read, and whether that is all of it.
pub fn missed() -> BTreeMap<String, bool> {
    let all = |source: &String| (source.clone(), is_missed(source, source));
    MISSED.with_borrow(|missed| missed.iter().map(|(source, _)| all(source)).collect())
}

/// Remember what this command has read from a source. Without a catalog nobody has asked for its rules.
pub fn saw(source: &str, catalog: Option<&Catalog>, proofs: &[String]) {
    SEEN.with_borrow_mut(|seen| {
        let at = seen.iter().position(|(known, _)| known == source).unwrap_or_else(|| {
            seen.push((source.into(), Said::default()));
            seen.len() - 1
        });
        let said = &mut seen[at].1;
        said.1 = proofs.to_vec();
        if let Some(catalog) = catalog {
            said.0 = catalog.clone();
        }
    });
}

/// Who describes this rule, and how. The words come from a catalog and nobody verifies them.
pub fn about(key: &str) -> Option<(String, Note)> {
    said(key, |known, label| known.notes.get(label).cloned()).map(by_name)
}

/// What a catalog with this rule calls the model of the rule, and what it says about it. Whoever names the rule speaks,
/// and nobody else: anybody can write something about the model of others.
pub fn model(key: &str, model: &str) -> Option<(String, Note)> {
    said(key, |known, _| known.models.get(model).cloned()).map(by_name)
}

/// A document without a domain has no name that a user would know.
fn by_name((source, note): (String, Note)) -> (String, Note) {
    (if publisher::is_key(&source) { "the document".into() } else { source }, note)
}

/// The CID of the names that a catalog has for this rule.
pub fn names(key: &str) -> Option<String> {
    said(key, |known, label| known.names.get(label).cloned()).map(|(_, names)| names)
}

/// What the last catalog with a word about this rule says, and which one that is. `part` reads it for a name that the
/// catalog gives to the rule.
fn said<T>(key: &str, part: impl Fn(&Catalog, &str) -> Option<T>) -> Option<(String, T)> {
    let find = |source: &String, known: &Catalog| {
        let mut labels = known.entries.iter().filter(|(_, cid)| *cid == key);
        labels.find_map(|(label, _)| Some((source.clone(), part(known, label)?)))
    };
    let seen = SEEN.with_borrow(|seen| seen.iter().rev().find_map(|(source, (known, _))| find(source, known)));
    seen.or_else(|| remembered().iter().find_map(|(source, (known, _))| find(source, known)))
}

/// Who can know proofs. None of them comes with the program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Sources {
    /// Those of the publishers that this command has read.
    pub named: Vec<String>,
    /// Those of other publishers, from an earlier command.
    pub known: Vec<String>,
    /// Services that collect proofs of everybody.
    pub indexers: Vec<String>,
}

pub fn sources() -> Sources {
    Sources {
        named: SEEN.with_borrow(|seen| seen.iter().rev().flat_map(|(_, (_, proofs))| proofs.clone()).collect()),
        known: remembered().into_values().flat_map(|(_, proofs)| proofs).collect(),
        indexers: INDEXERS.with_borrow(Clone::clone),
    }
}

#[cfg(not(test))]
fn directory() -> Option<PathBuf> {
    cache::directory("library")
}

/// Tests never touch the real one. start chooses another, or none.
#[cfg(test)]
pub use tests::{directory, start};

/// A read-only cache must not break browsing or saving.
fn write(filename: &str, data: &[u8]) {
    let Some(root) = directory() else { return };
    let target = root.join(filename);
    let known = filename.ends_with(".path")
        && sys::regular(&target)
        && sys::read_limited(&target, data.len()).is_ok_and(|saved| saved.as_deref() == Some(data));
    if !known {
        let _ = cache::write(&root, filename, data);
    }
}

/// Keep the document of a domain.
pub fn remember(domain: &str, document: &[u8]) -> Result {
    domains::name(domain)?;
    write(&format!("{domain}.document"), document);
    Ok(())
}

pub fn remember_copy(path: &Path) -> Result {
    let path = if path.as_os_str().is_empty() { Path::new(".") } else { path };
    let absolute = fs::canonicalize(path).map_err(|err| Error::file(path, err))?;
    let data = absolute.as_os_str().as_bytes();
    write(&format!("{}.path", hex(&sha256(data))), data);
    Ok(())
}

/// A directory from ethotype fetch.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Saved {
    pub path: PathBuf,
    pub name: String,
    pub cid: String,
}

/// None if the copy has moved or is no longer complete.
fn copy(data: &[u8]) -> Option<Saved> {
    let path = Path::new(OsStr::from_bytes(data));
    let files = ["ethotype.toml", "predicate.expr", "property.cbor", "definitions.ndjson"];
    if !path.is_absolute() || path.is_symlink() || !files.iter().all(|name| sys::regular(&path.join(name))) {
        return None;
    }
    let text = catalog::read_text(&path.join(catalog::FILE)).ok().filter(|text| bundle::marked(text))?;
    let (entries, sources) = catalog::parse(&text).ok()?;
    let (name, cid) = entries.first_key_value().filter(|_| entries.len() == 1 && sources.is_empty())?;
    Some(Saved { path: path.into(), name: name.clone(), cid: cid.clone() })
}

/// The usable records. Stale paths and malformed files are ignored one by one.
fn records() -> (BTreeMap<String, Said>, Vec<Saved>) {
    let (mut domains, mut copies) = (BTreeMap::<String, Said>::new(), vec![]);
    let entries = directory().and_then(|root| fs::read_dir(root).ok());
    for path in entries.into_iter().flatten().flatten().map(|entry| entry.path()) {
        let (Some(stem), Some(kind)) = (path.file_stem().and_then(OsStr::to_str), path.extension()) else { continue };
        if !["document", "path"].iter().any(|known| kind == *known) || !sys::regular(&path) {
            continue;
        }
        let Ok(Some(raw)) = sys::read_limited(&path, limits::BLOCK) else { continue };
        if kind == "path" {
            copies.extend(copy(&raw).filter(|_| hex(&sha256(&raw)) == stem));
        } else if domains::name(stem).is_ok()
            && let Ok(document) = Document::decode(&raw)
        {
            let found = Found { key: cid(&raw, Codec::Dag), raw, document };
            domains.insert(stem.into(), (Catalog::of(&found.document), found.proofs()));
        }
    }
    copies.sort();
    (domains, copies)
}

/// The blocks that came inside the last document of each domain, by both CIDs that their bytes can have.
pub fn blocks() -> BTreeMap<String, Vec<u8>> {
    let mut found = BTreeMap::new();
    let entries = directory().and_then(|root| fs::read_dir(root).ok());
    for path in entries.into_iter().flatten().flatten().map(|entry| entry.path()) {
        if path.extension().is_some_and(|kind| kind == "document")
            && sys::regular(&path)
            && let Ok(Some(raw)) = sys::read_limited(&path, limits::BLOCK)
            && let Ok(document) = Document::decode(&raw)
        {
            let both = |block: Vec<u8>| [Codec::Raw, Codec::Dag].map(|codec| (cid(&block, codec), block.clone()));
            found.extend(document.blocks.into_iter().flat_map(both));
        }
    }
    found
}

/// What was last seen of each domain.
fn remembered() -> BTreeMap<String, Said> {
    records().0
}

pub struct Overview {
    /// The names in each remembered catalog, by domain. Nothing is known before the user reads a catalog.
    pub catalogs: BTreeMap<String, BTreeMap<String, String>>,
    pub fetched: Vec<Saved>,
}

/// Summarize local metadata without DNS, IPFS, RPC or running Lean.
pub fn overview() -> Overview {
    let (domains, fetched) = records();
    let rules = domains.into_iter().map(|(domain, (known, _))| (domain, known.entries));
    Overview { catalogs: rules.filter(|(_, entries)| !entries.is_empty()).collect(), fetched }
}

impl Overview {
    pub fn json(&self) -> Value {
        // The cache is the only source. The field stays, because scripts may read it.
        let catalogs: BTreeMap<_, _> = self
            .catalogs
            .iter()
            .map(|(domain, properties)| (domain, json!({"source": "cached", "properties": properties})))
            .collect();
        let fetched: Vec<_> = self
            .fetched
            .iter()
            .map(|copy| json!({"path": copy.path.to_string_lossy(), "name": copy.name, "cid": copy.cid}))
            .collect();
        json!({"catalogs": catalogs, "fetched": fetched})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{identity, json, models::Rule, sys::TempDir, world::fake::Fake};
    use std::os::unix::fs::{PermissionsExt, symlink};

    const RULE: &[u8] = b"ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";

    thread_local! {
        static ROOT: RefCell<Option<PathBuf>> = const { RefCell::new(None) };
    }

    pub fn directory() -> Option<PathBuf> {
        ROOT.with_borrow(Clone::clone)
    }

    /// Like a new command with this cache.
    pub fn start(root: Option<PathBuf>) {
        SEEN.with_borrow_mut(Vec::clear);
        ROOT.set(root);
    }

    fn cache() -> (TempDir, PathBuf) {
        let folder = TempDir::new().unwrap();
        let root = folder.path().join("library");
        start(Some(root.clone()));
        (folder, root)
    }

    fn key() -> String {
        identity::property_id(&Rule::plain(RULE)).unwrap()
    }

    /// The document of a publisher with this rule and these older pages of proofs.
    fn document(rules: &Catalog, older: &[String]) -> Vec<u8> {
        let world = Fake::default();
        let key = world.document(rules, older);
        world.blocks.take().remove(&key).unwrap()
    }

    fn plain(label: &str) -> Catalog {
        Catalog { entries: [(label.into(), key())].into(), ..Catalog::default() }
    }

    #[test]
    fn nothing_is_known_before_the_user_reads_it() {
        let (_folder, root) = cache();
        let info = overview();
        assert!(info.catalogs.is_empty() && info.fetched.is_empty());
        assert_eq!(json::canonical(&info.json()), r#"{"catalogs":{},"fetched":[]}"#);
        assert_eq!(sources(), Sources::default());
        assert_eq!(about(&key()), None);
        assert!(!root.exists());
    }

    #[test]
    fn remembered_catalogs_replace_older_ones() {
        let (_folder, root) = cache();
        for domain in ["example.org", "alice.eth"] {
            remember(domain, &document(&plain("rule"), &[])).unwrap();
        }
        remember("example.org", &document(&plain("new"), &[])).unwrap();
        let info = overview();
        assert_eq!(info.catalogs.keys().collect::<Vec<_>>(), ["alice.eth", "example.org"]);
        assert_eq!(info.catalogs["example.org"], plain("new").entries);
        let expected = json!({"source": "cached", "properties": plain("new").entries});
        assert_eq!(info.json()["catalogs"]["example.org"], expected);
        assert_eq!(fs::metadata(&root).unwrap().permissions().mode() & 0o077, 0);
        assert!(remember("../escape", &document(&plain("rule"), &[])).is_err());
    }

    #[test]
    fn bad_records_are_ignored() {
        let (_folder, root) = cache();
        let raw = document(&plain("rule"), &[]);
        remember("test.eth", &raw).unwrap();
        fs::write(root.join("oops.org.document"), "no document").unwrap();
        fs::write(root.join("invalid.document"), &raw).unwrap();
        fs::write(root.join("large.org.document"), vec![b' '; limits::BLOCK + 1]).unwrap();
        fs::write(root.join("other.org.rules"), &raw).unwrap();
        symlink(root.join("test.eth.document"), root.join("link.eth.document")).unwrap();
        assert_eq!(overview().catalogs.keys().collect::<Vec<_>>(), ["test.eth"]);
        start(None);
        remember("disabled.eth", &raw).unwrap();
        assert!(overview().catalogs.is_empty());
    }

    #[test]
    fn fetched_paths_renames_and_deletion() {
        let world = Fake::new();
        let (_folder, _) = cache();
        let (first, second) = (world.folder.path().join("my copy"), world.folder.path().join("renamed"));
        bundle::save(&first, "test", &key(), &Rule::plain(RULE), "text").unwrap();
        remember_copy(&first).unwrap();
        let first = fs::canonicalize(first).unwrap();
        assert_eq!(overview().fetched, [Saved { path: first.clone(), name: "test".into(), cid: key() }]);
        fs::rename(&first, &second).unwrap();
        assert!(overview().fetched.is_empty());
        remember_copy(&second).unwrap();
        remember_copy(&second).unwrap();
        let second = fs::canonicalize(second).unwrap();
        assert_eq!(overview().fetched, [Saved { path: second.clone(), name: "test".into(), cid: key() }]);
        fs::remove_file(second.join("property.cbor")).unwrap();
        assert!(overview().fetched.is_empty());
    }

    #[test]
    fn descriptions_and_indexes_come_from_the_last_source() {
        let (_folder, root) = cache();
        let index = cid(b"index", Codec::Dag);
        let note = |text: &str| Note::from([("summary".to_string(), text.to_string())]);
        let mut known = plain("exit");
        known.notes.insert("exit".into(), note("Old?"));
        saw("old.org", Some(&known), &[]);
        known.notes.insert("exit".into(), note("New?"));
        saw("example.org", Some(&known), &[]);
        // To read the document again says where proofs are now, and takes no description away.
        saw("example.org", None, std::slice::from_ref(&index));
        assert_eq!(about(&key()), Some(("example.org".into(), note("New?"))));
        assert_eq!(about("other"), None);
        assert_eq!(sources().named, std::slice::from_ref(&index));
        // A later command finds the remembered copy.
        let raw = document(&known, std::slice::from_ref(&index));
        for raw in [document(&plain("before"), &[]), raw.clone()] {
            remember("example.org", &raw).unwrap();
        }
        start(Some(root));
        assert_eq!(about(&key()), Some(("example.org".into(), note("New?"))));
        assert_eq!((sources().named, sources().known), (vec![], vec![cid(&raw, Codec::Dag)]));
        ask_too(vec!["https://index.example.org".into()]);
        assert_eq!(sources().indexers, ["https://index.example.org"]);
    }

    #[test]
    fn only_who_names_a_rule_speaks_about_its_model() {
        let (_folder, root) = cache();
        let machine = cid(b"model", Codec::Dag);
        let words = |name: &str| Note::from([("name".to_string(), name.to_string())]);
        let mut known = plain("exit");
        known.models.insert(machine.clone(), words("small-evm"));
        saw("example.org", Some(&known), &[]);
        // Somebody else describes the model too and has another rule. Its words are not about this rule.
        let mut other = Catalog { entries: [("other".into(), cid(b"other", Codec::Dag))].into(), ..Catalog::default() };
        other.models.insert(machine.clone(), words("their-evm"));
        saw("other.org", Some(&other), &[]);
        assert_eq!(model(&key(), &machine), Some(("example.org".into(), words("small-evm"))));
        assert_eq!(model(&cid(b"other", Codec::Dag), &machine).unwrap().0, "other.org");
        assert_eq!((model(&key(), &cid(b"unknown", Codec::Dag)), model("unknown", &machine)), (None, None));
        // A document without a domain has no name, and a later command finds the remembered copy.
        saw(&cid(b"document", Codec::Dag), Some(&known), &[]);
        assert_eq!(model(&key(), &machine).unwrap().0, "the document");
        remember("example.org", &document(&known, &[])).unwrap();
        start(Some(root));
        assert_eq!(model(&key(), &machine), Some(("example.org".into(), words("small-evm"))));
    }

    #[test]
    fn a_kept_document_has_rules_and_proofs() {
        let (_folder, root) = cache();
        let raw = include_bytes!("../tests/data/documents/wallet.winterlock.app.cbor");
        let key = cid(raw, Codec::Dag);
        let document = Document::decode(raw).unwrap();
        remember("example.org", raw).unwrap();
        start(Some(root.clone()));
        let names: Vec<_> = overview().catalogs.remove("example.org").unwrap().into_iter().collect();
        assert_eq!(names, document.rules.iter().map(|rule| (rule.name.clone(), rule.rule.clone())).collect::<Vec<_>>());
        assert_eq!(sources().known, [key]);
        // What came inside it needs no request, also in a later command.
        assert!(!document.blocks.is_empty());
        for block in &document.blocks {
            assert!([Codec::Raw, Codec::Dag].iter().all(|codec| blocks().get(&cid(block, *codec)) == Some(block)));
        }
        let rule = &document.rules[0];
        let (source, note) = about(&rule.rule).unwrap();
        assert_eq!((&*source, note.get("summary")), ("example.org", rule.summary.as_ref()));
        // A broken one hides nothing else.
        remember("other.org", raw).unwrap();
        fs::write(root.join("example.org.document"), b"broken").unwrap();
        assert_eq!(
            (sources().known.len(), overview().catalogs.into_keys().collect()),
            (1, vec!["other.org".to_string()])
        );
    }
}
