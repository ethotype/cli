//! The folder `.ethotype` of a project: the blocks of its rules and proofs, as they are published, and a note of the last
//! build. All of it can be built again. A block counts because its bytes have its CID, whoever wrote it.
use crate::{
    cache,
    content::{Codec, cid, hex, sha256, valid},
    error::{Error, Result},
    identity, invalid, limits,
    models::{Library, Rule, Text},
    need,
    sys::{self, TempDir},
};
use std::{
    fs,
    path::{Path, PathBuf},
};

const FOLDER: &str = ".ethotype";
const BLOCKS: &str = "blocks";
const BUILD: &str = "build.json";
/// The proofs of a project are small, and its models and libraries are listed in blocks.
const LARGEST: usize = 4 << 20;

#[derive(Debug, Clone)]
pub struct Store(PathBuf);

impl Store {
    pub fn new(here: &Path) -> Self {
        Self(here.join(FOLDER))
    }

    /// Whether this folder is there and no link to another place.
    fn there(&self) -> bool {
        let plain = |path: &Path| fs::symlink_metadata(path).is_ok_and(|info| info.is_dir());
        plain(&self.0) && plain(&self.0.join(BLOCKS))
    }

    pub fn create(&self) -> Result {
        need!(!self.0.is_symlink(), "Refusing to write into {FOLDER}, which is a link");
        let blocks = self.0.join(BLOCKS);
        need!(!blocks.is_symlink(), "Refusing to write into {FOLDER}/{BLOCKS}, which is a link");
        fs::create_dir_all(&blocks).map_err(|err| Error::file(&blocks, err))?;
        // The whole folder can be built again, so no version control needs it.
        let ignore = self.0.join(".gitignore");
        if sys::present(&ignore) { Ok(()) } else { sys::create_new(&ignore, b"*\n") }
    }

    fn write(&self, folder: &Path, name: &str, data: &[u8]) -> Result {
        let work = TempDir::within(&self.0, "tmp")?;
        let staged = work.path().join(name);
        fs::write(&staged, data)?;
        let path = folder.join(name);
        fs::rename(&staged, &path).map_err(|err| Error::file(path, err))
    }

    pub fn put(&self, data: &[u8], codec: Codec) -> Result<String> {
        let key = cid(data, codec);
        if self.block(&key, limits::BLOCK).is_none() {
            self.write(&self.0.join(BLOCKS), &key, data)?;
        }
        Ok(key)
    }

    /// A block of this project, if its bytes are the ones of its CID.
    pub fn block(&self, key: &str, limit: usize) -> Option<Vec<u8>> {
        let codec = [Codec::Raw, Codec::Dag].into_iter().find(|codec| valid(key, *codec))?;
        let data = self.there().then(|| cache::load_given(&self.0.join(BLOCKS), key, limit))??;
        (cid(&data, codec) == key).then_some(data)
    }

    /// A block that has to be here.
    pub fn get(&self, key: &str, limit: usize) -> Result<Vec<u8>> {
        self.block(key, limit).ok_or_else(|| invalid!("The block {key} is missing in {FOLDER}/{BLOCKS} or damaged"))
    }

    pub fn path(&self, key: &str) -> PathBuf {
        self.0.join(BLOCKS).join(key)
    }

    pub fn model(&self, model: &Text) -> Result<String> {
        for block in model.blocks() {
            self.put(block, Codec::Raw)?;
        }
        self.put(&identity::model(model), Codec::Dag)
    }

    pub fn library(&self, library: &Library) -> Result<String> {
        for block in library.text.blocks() {
            self.put(block, Codec::Raw)?;
        }
        self.put(&identity::library(library), Codec::Dag)
    }

    /// All blocks of a rule. Returns its CID.
    pub fn rule(&self, rule: &Rule) -> Result<String> {
        self.model(rule.model())?;
        self.put(rule, Codec::Raw)?;
        self.put(&identity::predicate(rule)?, Codec::Dag)
    }

    /// The note of the last build.
    pub fn note(&self) -> Option<String> {
        if !self.there() || !sys::regular(&self.0.join(BUILD)) {
            return None;
        }
        String::from_utf8(sys::read_limited(&self.0.join(BUILD), LARGEST).ok()??).ok()
    }

    pub fn save(&self, note: &str) -> Result {
        self.write(&self.0, BUILD, note.as_bytes())
    }
}

/// What earlier builds of this user found out, in a private folder: a few words under the digest of everything that they
/// come from. A project could bring notes that do not match its sources, so none of this is in its folder.
#[derive(Debug, Clone)]
pub struct Memory(Option<PathBuf>);

impl Memory {
    pub fn new() -> Self {
        Self(cache::directory("author"))
    }

    pub fn key(parts: &[&str]) -> String {
        // Each part with its length, so that no two lists have the same digest.
        hex(&sha256(parts.iter().map(|part| format!("{} {part}\n", part.len())).collect::<String>().as_bytes()))
    }

    pub fn get(&self, key: &str) -> Option<String> {
        String::from_utf8(cache::load_given(self.0.as_deref()?, key, LARGEST)?).ok()
    }

    pub fn put(&self, key: &str, words: &str) {
        if let Some(root) = &self.0 {
            // Without this note the next build does the work again.
            let _ = cache::write(root, key, words.as_bytes());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_blocks_with_their_own_bytes() {
        let folder = TempDir::new().unwrap();
        let store = Store::new(folder.path());
        assert!(store.block(&cid(b"a", Codec::Raw), 9).is_none());
        store.create().unwrap();
        store.create().unwrap();
        assert_eq!(fs::read(folder.path().join(".ethotype/.gitignore")).unwrap(), b"*\n");
        let key = store.put(b"a", Codec::Raw).unwrap();
        assert_eq!(store.get(&key, 9).unwrap(), b"a");
        fs::write(store.path(&key), b"b").unwrap();
        assert!(store.get(&key, 9).unwrap_err().text.contains("missing"));
        // The next build mends it.
        store.put(b"a", Codec::Raw).unwrap();
        assert_eq!(store.get(&key, 9).unwrap(), b"a");
        for bad in ["", "../build.json", "x"] {
            assert!(store.block(bad, 9).is_none());
        }
        assert_eq!(store.note(), None);
        store.save("{}").unwrap();
        assert_eq!(store.note().unwrap(), "{}");
    }

    #[test]
    fn a_link_is_no_store() {
        let (folder, other) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        Store::new(other.path()).create().unwrap();
        std::os::unix::fs::symlink(other.path().join(".ethotype"), folder.path().join(".ethotype")).unwrap();
        let store = Store::new(folder.path());
        assert!(store.create().unwrap_err().text.contains("link"));
        let key = Store::new(other.path()).put(b"a", Codec::Raw).unwrap();
        assert!(store.block(&key, 9).is_none());
    }

    #[test]
    fn keys_of_lists() {
        assert_ne!(Memory::key(&["a", "b"]), Memory::key(&["ab"]));
        assert_ne!(Memory::key(&["a\nb"]), Memory::key(&["a", "b"]));
    }
}
