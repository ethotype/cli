//! The document that `publish --domain` has printed a record for and that the domain may not name yet.
//!
//! Two publications in a row would both start from the document that the domain still names. Then the second one lacks
//! what the first one has published, and whoever sets its record drops that. So the second one starts from the first. A
//! file that is missing or that says something else is no error: then a publication starts from what the domain names.
use crate::{cache, domains, json, root, sys};
use serde_json::{Value, json};
use std::path::Path;

/// More than any file of this kind has.
const LIMIT: usize = 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pending {
    /// What the domain named when this was published. None if it named nothing.
    pub present: Option<String>,
    /// The CID of the document that was published.
    pub document: String,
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
    Some(Pending { present, document: key(whole.get("document")?)? })
}

/// A folder that cannot be written must not break a publication.
pub fn store(folder: &Path, domain: &str, pending: &Pending) {
    let text = json::canonical(&json!({"present": pending.present, "document": pending.document}));
    if let Some(name) = name(domain) {
        let _ = cache::write(folder, &name, text.as_bytes());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        sys::TempDir,
    };
    use std::{fs, os::unix::fs::symlink};

    #[test]
    fn one_file_for_each_domain() {
        let (work, key) = (TempDir::new().unwrap(), |text: &str| cid(text.as_bytes(), Codec::Dag));
        let folder = work.path().join("documents");
        let first = Pending { present: None, document: key("first") };
        // The domain can still name a root of version 0.3.
        let second = Pending { present: Some(cid(b"root", Codec::Raw)), document: key("second") };
        assert_eq!(load(&folder, "example.org"), None);
        for pending in [&first, &second] {
            store(&folder, "example.org", pending);
            assert_eq!(load(&folder, "example.org").as_ref(), Some(pending));
        }
        store(&folder, "alice.eth", &first);
        assert_eq!((load(&folder, "example.org"), load(&folder, "alice.eth")), (Some(second), Some(first)));
        store(&folder, "../escape", &Pending { present: None, document: key("x") });
        assert_eq!(fs::read_dir(work.path()).unwrap().count(), 1);
        assert_eq!(load(&folder, "../escape"), None);
    }

    #[test]
    fn a_file_that_says_something_else_is_no_error() {
        let work = TempDir::new().unwrap();
        let path = work.path().join("example.org.document");
        let good = format!("{{\"document\":\"{}\",\"present\":null}}", cid(b"x", Codec::Dag));
        fs::write(&path, &good).unwrap();
        assert!(load(work.path(), "example.org").is_some());
        for bad in ["", "x", "[]", "{}", &good.replace("null", "1"), &good.replace("bafy", "k51"), &good.repeat(9)] {
            fs::write(&path, bad).unwrap();
            assert_eq!(load(work.path(), "example.org"), None, "{bad}");
        }
        fs::write(work.path().join("real"), &good).unwrap();
        fs::remove_file(&path).unwrap();
        symlink(work.path().join("real"), &path).unwrap();
        assert_eq!(load(work.path(), "example.org"), None);
    }
}
