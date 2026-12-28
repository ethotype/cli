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
    root::{self, Found, Publisher},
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

/// Remember what this command has read from a source. Without a catalog only its root was read.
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
    let (source, note) = said(key, |known| &known.notes)?;
    Some((if root::is_key(&source) { "the document".into() } else { source }, note))
}

/// The CID of the names that a catalog has for this rule.
pub fn names(key: &str) -> Option<String> {
    said(key, |known| &known.names).map(|(_, names)| names)
}

/// What the last catalog with a word about this rule says there, and which one that is.
fn said<T: Clone>(key: &str, part: impl Fn(&Catalog) -> &BTreeMap<String, T>) -> Option<(String, T)> {
    let find = |source: &String, known: &Catalog| {
        let (_, found) =
            part(known).iter().find(|(label, _)| known.entries.get(*label).is_some_and(|cid| cid == key))?;
        Some((source.clone(), found.clone()))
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

/// Keep what a domain says. A document is one file. A root of version 0.3 is one, and its catalog another one if that was
/// read too. These two are hints on their own, so nothing breaks if one of them is older.
pub fn remember(domain: &str, found: &Found, catalog: Option<&Catalog>) -> Result {
    domains::name(domain)?;
    if let Publisher::Document(_) = found.publisher {
        write(&format!("{domain}.document"), &found.raw);
        return Ok(());
    }
    write(&format!("{domain}.root"), &found.raw);
    if let Some(catalog) = catalog {
        write(&format!("{domain}.rules"), &catalog.raw());
    }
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
    let mut documents = BTreeMap::new();
    let entries = directory().and_then(|root| fs::read_dir(root).ok());
    for path in entries.into_iter().flatten().flatten().map(|entry| entry.path()) {
        let (Some(stem), Some(kind)) = (path.file_stem().and_then(OsStr::to_str), path.extension()) else { continue };
        if !["document", "path", "root", "rules"].iter().any(|known| kind == *known) || !sys::regular(&path) {
            continue;
        }
        let limit = if kind == "document" { limits::BLOCK } else { catalog::LIMIT };
        let Ok(Some(raw)) = sys::read_limited(&path, limit) else { continue };
        if kind == "path" {
            copies.extend(copy(&raw).filter(|_| hex(&sha256(&raw)) == stem));
        } else if domains::name(stem).is_err() {
            continue;
        } else if kind == "document" {
            if let Ok(document) = Document::decode(&raw) {
                let rules = Catalog::of(&document);
                let key = cid(&raw, Codec::Dag);
                let found = Found { key, raw, publisher: Publisher::Document(Box::new(document)) };
                documents.insert(stem.to_string(), (rules, found.proofs()));
            }
        } else if kind == "root"
            && let Ok(root) = root::decode(&raw)
        {
            domains.entry(stem.into()).or_default().1 = root.proofs;
        } else if kind == "rules"
            && let Ok(known) = catalog::decode(&raw)
        {
            domains.entry(stem.into()).or_default().0 = known;
        }
    }
    copies.sort();
    // Who has a document had a root before, and never again.
    domains.extend(documents);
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

    /// What a domain with a root of version 0.3 says.
    fn old(raw: &[u8]) -> Found {
        Found { key: cid(raw, Codec::Raw), raw: raw.to_vec(), publisher: Publisher::Root(root::Root::default()) }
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
            remember(domain, &old(b"{}"), Some(&plain("rule"))).unwrap();
        }
        remember("example.org", &old(b"{}"), Some(&plain("new"))).unwrap();
        let info = overview();
        assert_eq!(info.catalogs.keys().collect::<Vec<_>>(), ["alice.eth", "example.org"]);
        assert_eq!(info.catalogs["example.org"], plain("new").entries);
        let expected = json!({"source": "cached", "properties": plain("new").entries});
        assert_eq!(info.json()["catalogs"]["example.org"], expected);
        assert_eq!(fs::metadata(&root).unwrap().permissions().mode() & 0o077, 0);
        assert!(remember("../escape", &old(b"{}"), None).is_err());
    }

    #[test]
    fn bad_records_are_ignored() {
        let (_folder, root) = cache();
        let raw = plain("rule").raw();
        remember("test.eth", &old(b"no root"), Some(&plain("rule"))).unwrap();
        fs::write(root.join("oops.org.rules"), "not JSON").unwrap();
        fs::write(root.join("invalid.rules"), &raw).unwrap();
        fs::write(root.join("large.org.rules"), vec![b' '; catalog::LIMIT + 1]).unwrap();
        symlink(root.join("test.eth.rules"), root.join("link.eth.rules")).unwrap();
        assert_eq!(overview().catalogs.keys().collect::<Vec<_>>(), ["test.eth"]);
        start(None);
        remember("disabled.eth", &old(b"{}"), Some(&plain("rule"))).unwrap();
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
        // To read the root again says where proofs are now, and takes no description away.
        saw("example.org", None, std::slice::from_ref(&index));
        assert_eq!(about(&key()), Some(("example.org".into(), note("New?"))));
        assert_eq!(about("other"), None);
        assert_eq!(sources().named, std::slice::from_ref(&index));
        let named =
            |index: &str| old(&root::Root { proofs: vec![index.into()], ..root::Root::default() }.raw().unwrap());
        remember("example.org", &named(&cid(b"older", Codec::Dag)), Some(&known)).unwrap();
        remember("example.org", &named(&index), None).unwrap();
        // A later command finds the remembered copy.
        start(Some(root));
        assert_eq!(about(&key()), Some(("example.org".into(), note("New?"))));
        assert_eq!((sources().named, sources().known), (vec![], vec![index]));
        ask_too(vec!["https://index.example.org".into()]);
        assert_eq!(sources().indexers, ["https://index.example.org"]);
    }

    #[test]
    fn a_kept_document_has_rules_and_proofs() {
        let (_folder, root) = cache();
        let raw = include_bytes!("../tests/data/documents/wallet.winterlock.app.cbor");
        let key = cid(raw, Codec::Dag);
        let publisher = Publisher::decode(&key, raw).unwrap();
        let found = Found { key: key.clone(), raw: raw.to_vec(), publisher };
        // What the domain had before, in the format of version 0.3.
        let before = root::Root { proofs: vec![cid(b"index", Codec::Dag)], ..root::Root::default() };
        remember("example.org", &old(&before.raw().unwrap()), Some(&plain("before"))).unwrap();
        remember("example.org", &found, None).unwrap();
        start(Some(root.clone()));
        let names: Vec<_> = overview().catalogs.remove("example.org").unwrap().into_iter().collect();
        let Publisher::Document(document) = &found.publisher else { panic!("a document") };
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
        fs::write(root.join("example.org.document"), b"broken").unwrap();
        assert_eq!(sources().known, before.proofs);
    }
}
