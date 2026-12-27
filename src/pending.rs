//! The roots that `publish --domain` has printed a record for and that the domain may not name yet.
//!
//! Two publications in a row can both start from the root that the domain still names. Then the second one lacks what
//! the first one has published, and whoever sets its record drops that. This only leads to a warning. What a command
//! publishes never depends on it, and a file that is missing or that says something else is no error.
use crate::{
    cache,
    content::{Codec, cid},
    domains,
    root::{self, Part, Root},
    sys,
};
use std::path::Path;

/// More than anybody publishes before a domain names one of them.
const MOST: usize = 8;

/// The CID of a root that the domain does not name, and the types of it that the new root lacks.
pub type Lost = (String, Vec<String>);

fn name(domain: &str) -> Option<String> {
    domains::name(domain).is_ok().then(|| format!("{domain}.roots"))
}

/// One root on each line, as it was published, the last one at the end.
fn load(folder: &Path, domain: &str) -> Option<Vec<Root>> {
    let path = folder.join(name(domain)?);
    if !sys::regular(&path) {
        return None;
    }
    let whole = sys::read_limited(&path, MOST * (root::LIMIT + 1)).ok()??;
    let lines = whole.strip_suffix(b"\n")?.split(|byte| *byte == b'\n');
    lines.map(|line| root::decode(line).ok()).collect::<Option<Vec<_>>>().filter(|roots| roots.len() <= MOST)
}

/// A folder that cannot be written must not break a publication.
fn store(folder: &Path, domain: &str, roots: &[Root]) -> Option<()> {
    let last = &roots[roots.len().saturating_sub(MOST)..];
    let lines = last.iter().map(|root| Some([&root.raw().ok()?[..], b"\n"].concat())).collect::<Option<Vec<_>>>()?;
    cache::write(folder, &name(domain)?, &lines.concat()).ok()
}

/// What gets lost if the domain names `new` next. `present` is what it names now, and `part` is what the command has
/// published itself. Remembers the new root.
///
/// If the domain names one of the roots, its owner has set that record, and the others do not matter any more. A root
/// that would lose something stays, so that the owner can set it first and publish again. The new one made meanwhile
/// then does not matter either.
pub fn lost(folder: &Path, domain: &str, present: Option<&str>, new: &Root, part: &Part) -> Vec<Lost> {
    let key = |root: &Root| root.raw().map(|raw| cid(&raw, Codec::Raw)).unwrap_or_default();
    let mut roots = load(folder, domain).unwrap_or_default();
    if roots.iter().any(|root| Some(&*key(root)) == present) {
        roots.clear();
    }
    roots.retain(|root| !root.lost(new, part).is_empty());
    let found = roots.iter().map(|root| (key(root), root.lost(new, part))).collect();
    roots.push(new.clone());
    let _ = store(folder, domain, &roots);
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sys::TempDir;
    use serde_json::json;
    use std::{fs, os::unix::fs::symlink};

    const DOMAIN: &str = "example.org";

    fn raw(text: &str) -> Option<String> {
        Some(cid(text.as_bytes(), Codec::Raw))
    }

    fn key(root: &Root) -> String {
        cid(&root.raw().unwrap(), Codec::Raw)
    }

    fn rules(text: &str) -> Part {
        Part { rules: raw(text), ..Part::default() }
    }

    fn notices(text: &str) -> Part {
        Part { notices: raw(text), ..Part::default() }
    }

    /// Commands one after the other in one folder.
    struct Shell(TempDir);

    impl Shell {
        /// Publish this part while the domain names this root. Returns the new root and what it would lose.
        fn publish(&self, present: Option<&Root>, part: Part) -> (Root, Vec<Lost>) {
            let new = present.cloned().unwrap_or_default().with(part.clone()).0;
            let found = lost(self.0.path(), DOMAIN, present.map(key).as_deref(), &new, &part);
            (new, found)
        }
    }

    fn shell() -> Shell {
        Shell(TempDir::new().unwrap())
    }

    fn types(root: &Root, names: &[&str]) -> Vec<Lost> {
        vec![(key(root), names.iter().map(|name| name.to_string()).collect())]
    }

    /// The domain names an old root, or none, and the record of the first publication is not to be seen.
    #[test]
    fn a_second_publication_from_the_same_root() {
        let later = [("attestations".to_string(), json!(["x"]))];
        let old = Root { others: later.into(), ..rules("old rules").root().with(notices("old notices")).0 };
        for present in [None, Some(&old)] {
            for (one, two, name) in [
                (notices("new notices"), rules("new rules"), "notices"),
                (rules("new rules"), notices("new notices"), "rules"),
            ] {
                let shell = shell();
                let (first, none) = shell.publish(present, one.clone());
                assert_eq!(none, []);
                let (second, found) = shell.publish(present, two.clone());
                assert_eq!(found, types(&first, &[name]));
                // It stays true until the domain names one of the two.
                assert_eq!(shell.publish(present, two.clone()).1, types(&first, &[name]));
                // The owner sets the first record and publishes again, or takes the second one on purpose.
                let copy = fs::read(shell.0.path().join("example.org.roots")).unwrap();
                for seen in [&first, &second] {
                    fs::write(shell.0.path().join("example.org.roots"), &copy).unwrap();
                    let (third, found) = shell.publish(Some(seen), two.clone());
                    assert_eq!(found, []);
                    // Nothing of that is left when the domain shows the older root again. The third one is.
                    let found = shell.publish(present, one.clone()).1;
                    assert_eq!(found, types(&third, &[if name == "rules" { "notices" } else { "rules" }]));
                }
                // The same thing twice loses nothing.
                let shell = self::shell();
                assert_eq!(shell.publish(present, one.clone()).1, []);
                assert_eq!(shell.publish(present, one).1, []);
            }
        }
    }

    #[test]
    fn a_domain_that_was_changed_from_another_computer() {
        let shell = shell();
        let (ours, _) = shell.publish(None, notices("ours"));
        // Somebody has added rules to it, so that nothing of it is lost.
        let more = ours.with(rules("theirs")).0;
        assert_eq!(shell.publish(Some(&more), rules("next")).1, []);
        let shell = self::shell();
        assert_eq!(shell.publish(None, notices("ours")).1, []);
        // Nobody knows whether these came after ours or before. The owner is asked once.
        let other = ours.with(notices("theirs")).0;
        let (next, found) = shell.publish(Some(&other), rules("next"));
        assert_eq!(found, types(&ours, &["notices"]));
        assert_eq!(shell.publish(Some(&next), rules("last")).1, []);
    }

    #[test]
    fn types_that_this_version_does_not_know() {
        let (shell, index) = (shell(), cid(b"index", Codec::Dag));
        let old = Root { others: [("attestations".to_string(), json!(1))].into(), ..rules("old").root() };
        let proofs = Part { proofs: Some(vec![index]), ..rules("new") };
        let (first, _) = shell.publish(Some(&old), proofs);
        // The domain shows a root from before the type was there.
        let before = rules("old").root();
        let (_, found) = shell.publish(Some(&before), notices("new"));
        assert_eq!(found, types(&first, &["rules", "proofs", "attestations"]));
    }

    #[test]
    fn a_file_that_says_something_else_is_no_error() {
        let shell = shell();
        let path = shell.0.path().join("example.org.roots");
        let first = shell.publish(None, notices("first")).0;
        let good = fs::read(&path).unwrap();
        assert_eq!(good, [&first.raw().unwrap()[..], b"\n"].concat());
        let more = [&good[..], &b"x"[..]].concat();
        for bad in [b"" as &[u8], b"\n", b"x\n", &good[1..], &good[..good.len() - 1], &more, &good.repeat(200)] {
            fs::write(&path, bad).unwrap();
            assert_eq!(shell.publish(None, rules("second")).1, [], "{bad:?}");
            assert_eq!(load(shell.0.path(), DOMAIN).unwrap(), [rules("second").root()]);
        }
        fs::remove_file(&path).unwrap();
        symlink("elsewhere", &path).unwrap();
        assert_eq!(shell.publish(None, rules("second")).1, []);
        // Another domain has another file, and a folder that cannot be made changes nothing.
        assert_eq!(load(shell.0.path(), "example.com"), None);
        assert_eq!(store(shell.0.path(), "../escape", std::slice::from_ref(&first)), None);
        assert_eq!(lost(&path.join("below"), DOMAIN, None, &first, &rules("x")), []);
        // Only the last ones stay.
        let many: Vec<_> = (0..20).map(|count| rules(&count.to_string()).root()).collect();
        store(shell.0.path(), DOMAIN, &many).unwrap();
        assert_eq!(load(shell.0.path(), DOMAIN).unwrap(), many[20 - MOST..]);
    }
}
