//! A movable, single-property copy. Only the installed checker interprets predicates.
use crate::{
    catalog,
    content::{Codec, cid},
    error::{Error, Result},
    identity, invalid, limits,
    models::{self, Rule, Text},
    need, property_dag, sys,
};
use std::{
    collections::BTreeMap,
    fs, io,
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
    sync::Arc,
};

/// The first line of ethotype.toml in a copy.
const HEADER: &str = "# Saved by ethotype fetch\n";
/// The list of links of the model. It names the Lean of the model too.
pub const MODEL: &str = "model.cbor";
/// The text of the model, for people and other tools.
const DEFINITIONS: &str = "definitions.ndjson";

/// Whether ethotype.toml belongs to a saved copy.
pub fn marked(text: &str) -> bool {
    text.starts_with(HEADER)
}

/// Whether this folder holds a copy from ethotype fetch.
pub fn saved(path: &Path) -> Result<bool> {
    let manifest = path.join(catalog::FILE);
    Ok(manifest.is_file() && marked(&catalog::read_text(&manifest)?))
}

fn file(path: &Path, limit: usize) -> Result<Vec<u8>> {
    need!(sys::regular(path), "Expected a regular file at {}", path.display());
    sys::read_limited(path, limit)?.ok_or_else(|| invalid!("Oversized {}", path.display()))
}

fn descriptor(key: &str, rule: &Rule) -> Result<Vec<u8>> {
    let data = identity::predicate(rule)?;
    need!(cid(&data, Codec::Dag) == key, "predicate.expr and its model do not match the property CID");
    Ok(data)
}

/// The rule by its name, or None for an ordinary catalog.
pub fn read(path: &Path) -> Result<Option<BTreeMap<String, Rule>>> {
    if !saved(path)? {
        return Ok(None);
    }
    let manifest = path.join(catalog::FILE);
    need!(!manifest.is_symlink(), "Expected a regular file at {}", manifest.display());
    let (entries, sources) = catalog::local(&manifest)?;
    let (Some((name, key)), 1, true) = (entries.first_key_value(), entries.len(), sources.is_empty()) else {
        return Err(invalid!("A saved copy needs one fixed property CID in ethotype.toml"));
    };
    let data = file(&path.join("predicate.expr"), limits::RULE)?;
    let root = file(&path.join("property.cbor"), 128)?;
    need!(cid(&root, Codec::Dag) == *key, "property.cbor does not match the property CID");
    let model = model(path)?;
    let text = file(&path.join(DEFINITIONS), limits::TEXT)?;
    need!(text == model.unpack()?, "{DEFINITIONS} differs from the model of this rule");
    let rule = Rule::new(data, Arc::new(model));
    descriptor(key, &rule)?;
    // statement.txt is a convenience rendering. Always inspect the checked term.
    Ok(Some(BTreeMap::from([(name.clone(), rule)])))
}

/// The model of a copy. Decompression can't be undone reliably, so a copy keeps the blocks that the CID covers. Each
/// part must be the block that model.cbor links.
fn model(path: &Path) -> Result<Text> {
    let listed = property_dag::model(&file(&path.join(MODEL), property_dag::MAX_INDEX)?)?;
    let listed = listed.ok_or_else(|| invalid!("{MODEL} is not the list of the parts of a model"))?;
    let mut blocks = vec![];
    for (at, key) in listed.iter().enumerate() {
        let name = models::file(at);
        let block = file(&path.join(&name), limits::BLOCK)?;
        need!(cid(&block, Codec::Raw) == *key, "{name} does not match its CID in {MODEL}");
        blocks.push(block);
    }
    if blocks.is_empty() { Ok(Text::default()) } else { Text::new(blocks) }
}

/// Write a new directory only after checking all data. The caller renders Lean.
pub fn save(path: &Path, name: &str, key: &str, rule: &Rule, statement: &str) -> Result {
    catalog::validate(&BTreeMap::from([(name.to_string(), key.to_string())]))?;
    let descriptor = descriptor(key, rule)?;
    let (listed, text) = (identity::model(rule.model()), rule.model().unpack()?);
    let statement = format!("{}\n", statement.trim_end());
    let manifest = format!("{HEADER}[properties]\n{name} = \"{key}\"\n");
    let mut files: Vec<(String, &[u8])> = vec![
        ("property.cbor".into(), &descriptor),
        ("predicate.expr".into(), rule),
        (MODEL.into(), &listed),
        (DEFINITIONS.into(), &text),
        ("statement.txt".into(), statement.as_bytes()),
        (catalog::FILE.into(), manifest.as_bytes()),
    ];
    files.extend(rule.model().blocks().iter().enumerate().map(|(at, block)| (models::file(at), &block[..])));
    // The new name must be free. Not even an empty directory or a dangling link may exist there.
    // Renaming the finished copy over our own empty directory makes it appear all at once.
    let parent =
        path.parent().filter(|parent| !parent.as_os_str().is_empty()).map_or(PathBuf::from("."), Path::to_path_buf);
    fs::DirBuilder::new().mode(0o700).create(path).map_err(|err| match err.kind() {
        io::ErrorKind::AlreadyExists => {
            invalid!("Refusing to overwrite {}. Choose a new directory with --out DIR", path.display())
        }
        _ => Error::file(path, err),
    })?;
    let result = sys::TempDir::within(&parent, ".ethotype-").and_then(|staged| {
        for (name, data) in files {
            sys::create_new(&staged.path().join(name), data)?;
        }
        fs::rename(staged.path(), path).map_err(|err| Error::file(path, err))
    });
    if result.is_err() {
        let _ = fs::remove_dir(path); // Only removes an empty directory, which is ours.
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};

    const TERM: &[u8] = b"ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";

    fn plain() -> (Rule, String) {
        let rule = Rule::plain(TERM);
        let key = identity::property_id(&rule).unwrap();
        (rule, key)
    }

    fn terms(name: &str, rule: &Rule) -> Option<BTreeMap<String, Rule>> {
        Some(BTreeMap::from([(name.to_string(), rule.clone())]))
    }

    /// A rule on a model with so many lines, and the text of that model.
    fn own(lines: usize) -> (Rule, String, Vec<u8>) {
        let text: Vec<u8> = (0..lines).flat_map(|i| format!("{i:011}\n").into_bytes()).collect();
        let rule = Rule::new(TERM, Arc::new(Text::cut(&text).unwrap()));
        let key = identity::property_id(&rule).unwrap();
        (rule, key, text)
    }

    #[test]
    fn move_and_read_all_models() {
        let home = sys::TempDir::new().unwrap();
        let ((plain, plain_key), (own, own_key, text)) = (plain(), own(2));
        for (name, key, rule, text) in [("example", plain_key, plain, vec![]), ("own-model", own_key, own, text)] {
            let (path, moved) = (home.path().join("my copy"), home.path().join(name));
            save(&path, name, &key, &rule, "rendered by Lean").unwrap();
            assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o700);
            fs::rename(&path, &moved).unwrap();
            assert!(saved(&moved).unwrap());
            let entries = BTreeMap::from([(name.to_string(), key.clone())]);
            assert_eq!(catalog::local(&moved.join(catalog::FILE)).unwrap(), (entries, BTreeMap::new()));
            assert_eq!(read(&moved).unwrap(), terms(name, &rule));
            assert_eq!(fs::read_to_string(moved.join("statement.txt")).unwrap(), "rendered by Lean\n");
            assert_eq!(fs::read(moved.join("predicate.expr")).unwrap(), rule[..]);
            assert_eq!(fs::read(moved.join("property.cbor")).unwrap(), identity::predicate(&rule).unwrap());
            assert_eq!(fs::read(moved.join(DEFINITIONS)).unwrap(), text);
            assert_eq!(fs::read(moved.join(MODEL)).unwrap(), identity::model(rule.model()));
            // An edited rendering and arbitrary local Lean sources are never inputs.
            fs::write(moved.join("statement.txt"), "wrong").unwrap();
            fs::write(moved.join("Model.lean"), "invalid").unwrap();
            assert_eq!(read(&moved).unwrap(), terms(name, &rule));
        }
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 2);
    }

    #[test]
    fn a_copy_keeps_a_model_in_several_parts() {
        let home = sys::TempDir::new().unwrap();
        let ((rule, key, text), path) = (own(200_000), home.path().join("copy"));
        save(&path, "x", &key, &rule, "statement").unwrap();
        let mut names: Vec<_> = fs::read_dir(&path).unwrap().map(|entry| entry.unwrap().file_name()).collect();
        names.sort();
        let expected = [
            "definitions.ndjson",
            "ethotype.toml",
            "model.cbor",
            "part-00.zlib",
            "part-01.zlib",
            "part-02.zlib",
            "predicate.expr",
            "property.cbor",
            "statement.txt",
        ];
        assert_eq!(names, expected);
        assert_eq!(fs::read(path.join("definitions.ndjson")).unwrap(), text);
        assert_eq!(fs::read(path.join(MODEL)).unwrap(), identity::model(rule.model()));
        assert_eq!(read(&path).unwrap(), terms("x", &rule));
        // Every file is checked against the CID, and the parts against their links.
        for name in ["model.cbor", "part-00.zlib", "part-02.zlib", "definitions.ndjson"] {
            let target = path.join(name);
            let original = fs::read(&target).unwrap();
            for changed in [&original[..original.len() - 1], &[&original[..], b"\n"].concat()] {
                fs::write(&target, changed).unwrap();
                assert!(read(&path).is_err(), "changed {name}");
            }
            fs::remove_file(&target).unwrap();
            assert!(read(&path).is_err(), "missing {name}");
            fs::write(&target, original).unwrap();
        }
        let (first, second) = (path.join("part-00.zlib"), path.join("part-01.zlib"));
        let (one, two) = (fs::read(&first).unwrap(), fs::read(&second).unwrap());
        fs::write(&first, &two).unwrap();
        fs::write(&second, &one).unwrap();
        assert_eq!(read(&path).unwrap_err().text, "part-00.zlib does not match its CID in model.cbor");
        fs::write(&first, one).unwrap();
        fs::write(&second, two).unwrap();
        // A list for another Lean is refused by name, whatever else the copy holds.
        let listed: Vec<_> = rule.model().parts().iter().map(|part| part.cid.as_str()).collect();
        fs::write(path.join(MODEL), identity::model_index("4.40.0", &listed)).unwrap();
        let error = "These Lean definitions need Lean 4.40.0. This version of ethotype checks with Lean 4.37.1";
        assert_eq!(read(&path).unwrap_err().text, error);
        fs::write(path.join(MODEL), identity::model(rule.model())).unwrap();
        assert_eq!(read(&path).unwrap(), terms("x", &rule));
    }

    #[test]
    fn an_ordinary_catalog_stays_ordinary() {
        let home = sys::TempDir::new().unwrap();
        assert_eq!(read(home.path()).unwrap(), None);
        fs::write(home.path().join(catalog::FILE), format!("[properties]\nx = \"{}\"\n", plain().1)).unwrap();
        fs::write(home.path().join("property.cbor"), "unrelated download").unwrap();
        assert_eq!(read(home.path()).unwrap(), None);
    }

    #[test]
    fn invalid_input_leaves_no_directory() {
        let home = sys::TempDir::new().unwrap();
        let ((term, key), (_, other, _)) = (plain(), own(1));
        for (name, key, path) in [("../x", &key, "copy"), ("x", &other, "copy"), ("x", &key, "absent/copy")] {
            assert!(save(&home.path().join(path), name, key, &term, "statement").is_err());
        }
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 0);
    }

    #[test]
    fn the_destination_must_be_free() {
        let home = sys::TempDir::new().unwrap();
        let (folder, link, dangling, existing) = (
            home.path().join("folder"),
            home.path().join("link"),
            home.path().join("dangling"),
            home.path().join("file"),
        );
        fs::create_dir(&folder).unwrap();
        symlink(&folder, &link).unwrap();
        symlink("nowhere", &dangling).unwrap();
        fs::write(&existing, "unchanged").unwrap();
        for path in [&folder, &link, &dangling, &existing] {
            let error = save(path, "x", &plain().1, &plain().0, "statement").unwrap_err();
            assert!(error.text.contains("Refusing to overwrite"), "{error}");
        }
        assert_eq!(fs::read_to_string(&existing).unwrap(), "unchanged");
        assert_eq!(fs::read_dir(&folder).unwrap().count(), 0);
        assert_eq!(fs::read_dir(home.path()).unwrap().count(), 4);
    }

    #[test]
    fn modified_missing_or_linked_files_are_rejected() {
        let home = sys::TempDir::new().unwrap();
        let path = home.path().join("copy");
        let (own, key, _) = own(200_000);
        save(&path, "x", &key, &own, "statement").unwrap();
        for name in
            ["property.cbor", "predicate.expr", "definitions.ndjson", "ethotype.toml", "model.cbor", "part-01.zlib"]
        {
            let target = path.join(name);
            let original = fs::read(&target).unwrap();
            let mut changed = original.clone();
            if name == "ethotype.toml" {
                changed = String::from_utf8(changed).unwrap().replace(&key, &plain().1).into_bytes();
            } else {
                *changed.last_mut().unwrap() ^= 1;
            }
            fs::write(&target, changed).unwrap();
            assert!(read(&path).is_err(), "changed {name}");
            fs::remove_file(&target).unwrap();
            if name != "ethotype.toml" {
                assert!(read(&path).is_err(), "missing {name}");
            }
            let other = home.path().join(name);
            fs::write(&other, &original).unwrap();
            symlink(&other, &target).unwrap();
            assert!(read(&path).is_err(), "linked {name}");
            fs::remove_file(&target).unwrap();
            fs::write(&target, original).unwrap();
        }
        assert_eq!(read(&path).unwrap(), terms("x", &own));
        fs::write(path.join("predicate.expr"), [TERM, &vec![0; limits::RULE]].concat()).unwrap();
        assert!(read(&path).unwrap_err().text.contains("Oversized"));
    }
}
