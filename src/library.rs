//! Offline hints from what publishers say: the names and descriptions of rules, and where proofs are. Never use them to
//! resolve a property.
use crate::{
    bundle, cache,
    catalog::{self, Catalog, Note},
    content::{Codec, hex, sha256, valid},
    domains,
    error::{Error, Result},
    root, sys,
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

/// What a source says: its rules, and the indexes of proofs that it names.
type Said = (Catalog, Vec<String>);

thread_local! {
    /// What this command has read, the last one at the end. A command runs in one thread.
    static SEEN: RefCell<Vec<(String, Said)>> = const { RefCell::new(vec![]) };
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
    Some((if valid(&source, Codec::Raw) { "the root".into() } else { source }, note))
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

/// Indexes of proofs from the sources read by this command, then the remembered ones. None comes with the program.
pub fn indexes() -> (Vec<String>, Vec<String>) {
    let named = SEEN.with_borrow(|seen| seen.iter().rev().flat_map(|(_, (_, proofs))| proofs.clone()).collect());
    (named, remembered().into_values().flat_map(|(_, proofs)| proofs).collect())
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

/// Keep the root of a domain, and its catalog if that was read too. The two are hints on their own, so nothing breaks if
/// one of them is older.
pub fn remember(domain: &str, root: &[u8], catalog: Option<&[u8]>) -> Result {
    domains::name(domain)?;
    write(&format!("{domain}.root"), root);
    if let Some(catalog) = catalog {
        write(&format!("{domain}.rules"), catalog);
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
    let entries = directory().and_then(|root| fs::read_dir(root).ok());
    for path in entries.into_iter().flatten().flatten().map(|entry| entry.path()) {
        let (Some(stem), Some(kind)) = (path.file_stem().and_then(OsStr::to_str), path.extension()) else { continue };
        if !["path", "root", "rules"].iter().any(|known| kind == *known) || !sys::regular(&path) {
            continue;
        }
        let Ok(Some(raw)) = sys::read_limited(&path, catalog::LIMIT) else { continue };
        if kind == "path" {
            copies.extend(copy(&raw).filter(|_| hex(&sha256(&raw)) == stem));
        } else if domains::name(stem).is_err() {
            continue;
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
    (domains, copies)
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
    use crate::{content::cid, identity, json, models::Rule, sys::TempDir, world::fake::Fake};
    use std::os::unix::fs::{PermissionsExt, symlink};

    const RULE: &[u8] = b"pcc-rule-v1\nc ByteArray\nc True\nl 0 1\n";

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

    fn plain(label: &str) -> Catalog {
        Catalog { entries: [(label.into(), key())].into(), ..Catalog::default() }
    }

    #[test]
    fn nothing_is_known_before_the_user_reads_it() {
        let (_folder, root) = cache();
        let info = overview();
        assert!(info.catalogs.is_empty() && info.fetched.is_empty());
        assert_eq!(json::canonical(&info.json()), r#"{"catalogs":{},"fetched":[]}"#);
        assert_eq!(indexes(), (vec![], vec![]));
        assert_eq!(about(&key()), None);
        assert!(!root.exists());
    }

    #[test]
    fn remembered_catalogs_replace_older_ones() {
        let (_folder, root) = cache();
        for domain in ["example.org", "alice.eth"] {
            remember(domain, b"{}", Some(&plain("rule").raw())).unwrap();
        }
        remember("example.org", b"{}", Some(&plain("new").raw())).unwrap();
        let info = overview();
        assert_eq!(info.catalogs.keys().collect::<Vec<_>>(), ["alice.eth", "example.org"]);
        assert_eq!(info.catalogs["example.org"], plain("new").entries);
        let expected = json!({"source": "cached", "properties": plain("new").entries});
        assert_eq!(info.json()["catalogs"]["example.org"], expected);
        assert_eq!(fs::metadata(&root).unwrap().permissions().mode() & 0o077, 0);
        assert!(remember("../escape", b"{}", None).is_err());
    }

    #[test]
    fn bad_records_are_ignored() {
        let (_folder, root) = cache();
        let raw = plain("rule").raw();
        remember("test.eth", b"no root", Some(&raw)).unwrap();
        fs::write(root.join("oops.org.rules"), "not JSON").unwrap();
        fs::write(root.join("invalid.rules"), &raw).unwrap();
        fs::write(root.join("large.org.rules"), vec![b' '; catalog::LIMIT + 1]).unwrap();
        symlink(root.join("test.eth.rules"), root.join("link.eth.rules")).unwrap();
        assert_eq!(overview().catalogs.keys().collect::<Vec<_>>(), ["test.eth"]);
        start(None);
        remember("disabled.eth", b"{}", Some(&raw)).unwrap();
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
        assert_eq!(indexes().0, std::slice::from_ref(&index));
        let named = |index: &str| root::Root { proofs: vec![index.into()], ..root::Root::default() }.raw().unwrap();
        remember("example.org", &named(&cid(b"older", Codec::Dag)), Some(&known.raw())).unwrap();
        remember("example.org", &named(&index), None).unwrap();
        // A later command finds the remembered copy.
        start(Some(root));
        assert_eq!(about(&key()), Some(("example.org".into(), note("New?"))));
        assert_eq!(indexes(), (vec![], vec![index]));
    }
}
