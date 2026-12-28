//! What `publish --domain` has printed a record for and what the domain may not name yet.
//!
//! Two publications in a row would both start from the document that the domain still names. Then the second one lacks
//! what the first one has published, and whoever sets its record drops that. So the second one starts from the first, and
//! the third from the second, whichever of them the domain names by then. DNS can show an older one for a while. That
//! holds only for documents that the last one is built on. Another one can have a warning that the last one lacks. A file
//! that is missing or that says something else is no error: then a publication starts from what the domain names.
use crate::{cache, domains, json, publisher, sys};
use serde_json::{Value, json};
use std::path::Path;

/// More than any file of this kind has.
const LIMIT: usize = 1024;
/// So many documents are remembered for a domain.
const MOST: usize = 8;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pending {
    /// What the domain named when the last one was published. None if it named nothing.
    present: Option<String>,
    /// The CID of the last one at the end, and before it those that it is built on.
    documents: Vec<String>,
}

impl Pending {
    pub fn last(&self) -> Option<&str> {
        self.documents.last().map(String::as_str)
    }

    /// Whether a domain that names this one, or none, is just behind, so that nothing it says gets lost.
    pub fn leads_from(&self, named: Option<&str>) -> bool {
        let known = |named: &str| self.documents.iter().any(|key| key == named);
        self.present.as_deref() == named || named.is_none_or(known)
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
    let key = |value: &Value| value.as_str().filter(|key| publisher::is_key(key)).map(String::from);
    let present = match whole.get("present")? {
        Value::Null => None,
        value => Some(key(value)?),
    };
    let documents: Vec<_> = whole.get("documents")?.as_array()?.iter().map(key).collect::<Option<_>>()?;
    Some(Pending { present, documents }).filter(|pending| !pending.documents.is_empty())
}

/// Remember a document that was built on `base` while the domain named `present`. A folder that cannot be written must not
/// break a publication.
pub fn add(folder: &Path, domain: &str, present: Option<&str>, base: Option<&str>, document: &str) {
    let Some(name) = name(domain) else { return };
    let mut documents: Vec<String> = base.map(String::from).into_iter().collect();
    // What the base is built on, if it is from here too. A domain that names the base has caught up. If it names an
    // earlier one after that, somebody has gone back on purpose.
    if present != base
        && let Some(known) = load(folder, domain)
        && let Some(at) = known.documents.iter().position(|key| Some(&**key) == base)
    {
        documents = known.documents[..=at].to_vec();
    }
    documents.retain(|known| known != document);
    documents.push(document.into());
    documents.drain(..documents.len().saturating_sub(MOST));
    let text = json::canonical(&json!({"present": present, "documents": documents}));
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
        // The domain can still name something that is no document.
        let (old, first) = (cid(b"something else", Codec::Raw), key("first"));
        assert_eq!(load(&folder, "example.org"), None);
        add(&folder, "example.org", Some(&old), None, &first);
        add(&folder, "alice.eth", None, None, &key("alice"));
        assert_eq!(load(&folder, "example.org").unwrap().last(), Some(&*first));
        assert_eq!(load(&folder, "alice.eth").unwrap().last(), Some(&*key("alice")));
        add(&folder, "../escape", None, None, &first);
        assert_eq!(fs::read_dir(work.path()).unwrap().count(), 1);
        assert_eq!(load(&folder, "../escape"), None);
    }

    /// A server can show any of them for a while, or the one from before the first, or none.
    #[test]
    fn a_later_publication_follows_the_last_one() {
        let work = TempDir::new().unwrap();
        let keys: Vec<_> = (0..2 * MOST).map(|at| key(&at.to_string())).collect();
        let add = |named: Option<usize>, base: usize, new: usize| {
            add(work.path(), "example.org", named.map(|at| &*keys[at]), Some(&keys[base]), &keys[new]);
            load(work.path(), "example.org").unwrap()
        };
        let leads = |known: &Pending| -> Vec<usize> {
            assert!(known.leads_from(None));
            (0..keys.len()).filter(|&at| known.leads_from(Some(&keys[at]))).collect()
        };
        for (at, named) in [Some(0), Some(0), Some(1), None, Some(0)].into_iter().enumerate() {
            let known = add(named, at, at + 1);
            assert_eq!((known.last(), leads(&known)), (Some(&*keys[at + 1]), (0..at + 2).collect()));
        }
        // The same document again is one document.
        assert_eq!(add(Some(0), 5, 5).documents, keys[..6]);
        // One that the user has built on an earlier one lacks what came after that. It counts only as long as the domain
        // names what the user has seen, or what the new one is built on.
        let known = add(Some(3), 1, 9);
        assert_eq!((known.last(), leads(&known)), (Some(&*keys[9]), vec![0, 1, 3, 9]));
        // Somebody else has changed the domain, and this one is built on that.
        let known = add(Some(12), 12, 13);
        assert_eq!((known.last(), leads(&known)), (Some(&*keys[13]), vec![12, 13]));
        // The domain has caught up, so an earlier one is no old answer any more.
        assert_eq!(leads(&add(Some(12), 13, 14)), [12, 13, 14]);
        assert_eq!(leads(&add(Some(14), 14, 15)), [14, 15]);
        // The list has an end.
        (0..keys.len() - 2).for_each(|at| drop(add(None, at, at + 1)));
        assert_eq!(add(None, keys.len() - 2, keys.len() - 1).documents, keys[MOST..]);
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
