//! The documents that `publish --domain` has printed a record for and that the domain may not name yet.
//!
//! Two publications in a row would both start from the document that the domain still names. Then the second one lacks
//! what the first one has published, and whoever sets its record drops that. So the second one starts from the first, and
//! the third from the second, whichever of them the domain names by then. DNS can show an older one for a while. A file
//! that is missing or that says something else is no error: then a publication starts from what the domain names.
use crate::{cache, domains, json, root, sys};
use serde_json::{Value, json};
use std::path::Path;

/// More than any file of this kind has.
const LIMIT: usize = 1024;
/// So many documents are remembered for a domain.
const MOST: usize = 8;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pending {
    /// What the domain named when the first of them was published. None if it named nothing.
    present: Option<String>,
    /// The CIDs of what this computer has published since then, the last one at the end.
    documents: Vec<String>,
}

impl Pending {
    pub fn last(&self) -> Option<&str> {
        self.documents.last().map(String::as_str)
    }

    /// Whether a domain that names this one, or none, is just behind. If not, somebody else has changed it.
    pub fn leads_from(&self, named: Option<&str>) -> bool {
        self.present.as_deref() == named || named.is_some_and(|named| self.documents.iter().any(|key| key == named))
    }
}

fn name(domain: &str) -> Option<String> {
    domains::name(domain).is_ok().then(|| format!("{domain}.document"))
}

pub fn load(folder: &Path, domain: &str) -> Option<Pending> {
    let path = folder.join(name(domain)?);
    if !sys::regular(&path) {
        return None;
    }
    let whole = json::parse(&sys::read_limited(&path, LIMIT).ok()??).ok()?;
    let key = |value: &Value| value.as_str().filter(|key| root::is_key(key)).map(String::from);
    let present = match whole.get("present")? {
        Value::Null => None,
        value => Some(key(value)?),
    };
    let documents: Vec<_> = whole.get("documents")?.as_array()?.iter().map(key).collect::<Option<_>>()?;
    Some(Pending { present, documents }).filter(|pending| !pending.documents.is_empty())
}

/// Remember what was published while the domain named `present`. A folder that cannot be written must not break a
/// publication.
pub fn add(folder: &Path, domain: &str, present: Option<&str>, document: &str) {
    let Some(name) = name(domain) else { return };
    let new = || Pending { present: present.map(String::from), documents: vec![] };
    let mut pending = load(folder, domain).filter(|known| known.leads_from(present)).unwrap_or_else(new);
    pending.documents.retain(|known| known != document);
    pending.documents.push(document.into());
    let old = pending.documents.len().saturating_sub(MOST);
    pending.documents.drain(..old);
    let text = json::canonical(&json!({"present": pending.present, "documents": pending.documents}));
    let _ = cache::write(folder, &name, text.as_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        sys::TempDir,
    };
    use std::{fs, os::unix::fs::symlink};

    fn key(text: &str) -> String {
        cid(text.as_bytes(), Codec::Dag)
    }

    #[test]
    fn one_file_for_each_domain() {
        let work = TempDir::new().unwrap();
        let folder = work.path().join("documents");
        // The domain can still name a root of version 0.3.
        let (old, first) = (cid(b"root", Codec::Raw), key("first"));
        assert_eq!(load(&folder, "example.org"), None);
        add(&folder, "example.org", Some(&old), &first);
        add(&folder, "alice.eth", None, &key("alice"));
        let known = load(&folder, "example.org").unwrap();
        assert_eq!((known.last(), known.leads_from(Some(&old)), known.leads_from(None)), (Some(&*first), true, false));
        let known = load(&folder, "alice.eth").unwrap();
        assert_eq!((known.last(), known.leads_from(None)), (Some(&*key("alice")), true));
        add(&folder, "../escape", None, &first);
        assert_eq!(fs::read_dir(work.path()).unwrap().count(), 1);
        assert_eq!(load(&folder, "../escape"), None);
    }

    /// A server can show any of them for a while, or the one from before the first.
    #[test]
    fn a_later_publication_follows_the_last_one() {
        let work = TempDir::new().unwrap();
        let keys: Vec<_> = (0..2 * MOST).map(|at| key(&at.to_string())).collect();
        add(work.path(), "example.org", None, &keys[0]);
        for (at, named) in [None, Some(&keys[0]), Some(&keys[0]), None, Some(&keys[2])].into_iter().enumerate() {
            add(work.path(), "example.org", named.map(|key| &**key), &keys[at + 1]);
            let known = load(work.path(), "example.org").unwrap();
            assert!(known.last() == Some(&*keys[at + 1]) && known.leads_from(None));
            assert!(keys[..at + 2].iter().all(|key| known.leads_from(Some(key))));
        }
        // The same document again is one document, and the last one.
        add(work.path(), "example.org", None, &keys[1]);
        let known = load(work.path(), "example.org").unwrap();
        assert_eq!((known.last(), known.documents.len()), (Some(&*keys[1]), 6));
        // The list has an end.
        keys.iter().for_each(|key| add(work.path(), "example.org", None, key));
        assert_eq!(load(work.path(), "example.org").unwrap().documents, keys[MOST..]);
        // Somebody else has changed the domain. What was published before that is no news any more.
        add(work.path(), "example.org", Some(&key("other")), &keys[3]);
        let known = load(work.path(), "example.org").unwrap();
        assert!(known.leads_from(Some(&key("other"))) && !known.leads_from(None) && !known.leads_from(Some(&keys[9])));
    }

    #[test]
    fn a_file_that_says_something_else_is_no_error() {
        let work = TempDir::new().unwrap();
        let path = work.path().join("example.org.document");
        let good = format!("{{\"documents\":[\"{}\"],\"present\":null}}", key("x"));
        fs::write(&path, &good).unwrap();
        assert!(load(work.path(), "example.org").is_some());
        let empty = "{\"documents\":[],\"present\":null}";
        for bad in
            ["", "x", "[]", "{}", empty, &good.replace("null", "1"), &good.replace("bafy", "k51"), &good.repeat(9)]
        {
            fs::write(&path, bad).unwrap();
            assert_eq!(load(work.path(), "example.org"), None, "{bad}");
        }
        fs::write(work.path().join("real"), &good).unwrap();
        fs::remove_file(&path).unwrap();
        symlink(work.path().join("real"), &path).unwrap();
        assert_eq!(load(work.path(), "example.org"), None);
    }
}
