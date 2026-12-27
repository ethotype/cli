//! Private files under the user's cache directory. Losing them only costs time.
use crate::{
    content::{Codec, valid},
    error::{Error, Result},
    sys,
};
use std::{
    fs,
    io::Read,
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};

const MAX_BLOCKS: u64 = 64 << 20;

/// None if caching is off or someone else could change the folder.
pub fn directory(name: &str) -> Option<PathBuf> {
    if sys::setting("NO_CACHE").as_deref() == Some("1") { None } else { notes(name) }
}

/// A folder for what this user has done, which is no copy of anything. None if someone else could change it.
pub fn notes(name: &str) -> Option<PathBuf> {
    private(sys::base("XDG_CACHE_HOME", ".cache").ok()?.join("ethotype").join(name))
}

fn private(root: PathBuf) -> Option<PathBuf> {
    let parent = root.parent()?;
    if root.is_symlink() || parent.is_symlink() {
        return None;
    }
    // Who controls the parent can replace the folder at any time. A private group may write to it.
    let safe = |path: &Path, others| {
        fs::metadata(path).map_or(true, |info| info.uid() == sys::uid() && info.mode() & others == 0)
    };
    (safe(parent, 0o002) && safe(&root, 0o077)).then_some(root)
}

/// Make a folder of the cache and the two above it.
pub fn prepare(root: &Path) -> Result {
    // ~/.cache must not be open to others either, or the module cache of Lean refuses to keep anything in it.
    let mut folders: Vec<_> = root.ancestors().take(3).collect();
    folders.reverse();
    folders.into_iter().try_for_each(|folder| make(folder).map_err(|err| Error::file(folder, err)))
}

/// One atomic file per item. Concurrent commands never see a partial one.
pub fn write(root: &Path, filename: &str, data: &[u8]) -> Result {
    prepare(root)?;
    let work = sys::TempDir::within(root, "tmp")?;
    let staged = work.path().join("record");
    fs::write(&staged, data)?;
    Ok(fs::rename(staged, root.join(filename))?)
}

/// Remove the folders below this one that nobody has marked as used for so long.
pub fn tidy(root: &Path, unused: Duration) {
    for entry in fs::read_dir(root).into_iter().flatten().flatten() {
        // Never delete anything else, wherever this path leads by now.
        let ours = entry
            .file_name()
            .to_str()
            .is_some_and(|name| name.len() >= 59 && name.bytes().all(|c| c.is_ascii_alphanumeric()));
        let old = entry.metadata().is_ok_and(|info| {
            info.is_dir() && info.modified().is_ok_and(|time| time.elapsed().is_ok_and(|age| age > unused))
        });
        if ours && old {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
}

/// Mark a folder as used now.
pub fn mark(folder: &Path) {
    let _ = fs::File::open(folder).and_then(|file| file.set_modified(SystemTime::now()));
}

/// A folder for the user only, unless it exists. Its parents get the usual mode.
pub fn make(folder: &Path) -> std::io::Result<()> {
    if let Some(parent) = folder.parent() {
        fs::create_dir_all(parent)?;
    }
    match fs::DirBuilder::new().mode(0o700).create(folder) {
        Err(_) if folder.is_dir() => Ok(()),
        result => result,
    }
}

/// Unverified bytes. The caller must check them against the CID.
pub fn load_block(key: &str, limit: usize) -> Option<Vec<u8>> {
    load(&directory("blocks")?.join(key), limit, false)
}

/// Unverified bytes from a folder that the user names. A link there is followed: only the CID of the bytes counts.
pub fn load_given(folder: &Path, key: &str, limit: usize) -> Option<Vec<u8>> {
    load(&folder.join(key), limit, true)
}

fn load(path: &Path, limit: usize, links: bool) -> Option<Vec<u8>> {
    // Never wait on a pipe, and in the cache never follow a link.
    let flags = if links { libc::O_NONBLOCK } else { libc::O_NOFOLLOW | libc::O_NONBLOCK };
    let file = fs::File::options().read(true).custom_flags(flags).open(path).ok()?;
    let info = file.metadata().ok()?;
    if !info.is_file() || info.len() > limit as u64 {
        return None;
    }
    let mut data = Vec::new();
    file.take(limit as u64).read_to_end(&mut data).ok()?;
    Some(data)
}

pub fn save_block(key: &str, data: &[u8]) {
    if let Some(root) = directory("blocks") {
        // A full or read-only disk must not break a check.
        let _ = write(&root, key, data).and_then(|()| Ok(trim(&root, MAX_BLOCKS)?));
    }
}

/// Drop the oldest blocks once the folder is over its limit.
fn trim(root: &Path, limit: u64) -> std::io::Result<()> {
    let mut files = Vec::new();
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        let info = entry.metadata()?; // Of a link itself.
        // Never delete anything else, wherever this path leads by now.
        let block = entry.file_name().to_str().is_some_and(|name| valid(name, Codec::Raw) || valid(name, Codec::Dag));
        if block && info.is_file() {
            files.push((info.modified()?, info.len(), entry.path()));
        }
    }
    files.sort();
    let mut total: u64 = files.iter().map(|(_, size, _)| size).sum();
    for (_, size, path) in files {
        if total <= limit {
            break;
        }
        let _ = fs::remove_file(path); // Another command may have been faster.
        total -= size;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::cid, sys::TempDir};
    use std::{
        fs::Permissions,
        os::unix::fs::{PermissionsExt, symlink},
        process::Command,
    };

    fn mode(path: &Path) -> u32 {
        fs::metadata(path).unwrap().mode() & 0o777
    }

    #[test]
    fn only_private_folders() {
        let home = TempDir::new().unwrap();
        let root = home.path().join("cache/ethotype/blocks");
        assert_eq!(private(root.clone()), Some(root.clone()));
        write(&root, "a", b"1").unwrap();
        write(&root, "a", b"2").unwrap();
        assert_eq!(fs::read(root.join("a")).unwrap(), b"2");
        assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
        assert!(root.ancestors().take(3).all(|folder| mode(folder) == 0o700));
        assert_eq!(private(root.clone()), Some(root.clone()));
        for open in [0o755, 0o770, 0o701] {
            fs::set_permissions(&root, Permissions::from_mode(open)).unwrap();
            assert_eq!(private(root.clone()), None, "{open:o}");
        }
        fs::set_permissions(&root, Permissions::from_mode(0o700)).unwrap();
        let parent = root.parent().unwrap();
        for (open, good) in [(0o777, false), (0o1777, false), (0o775, true), (0o755, true)] {
            fs::set_permissions(parent, Permissions::from_mode(open)).unwrap();
            assert_eq!(private(root.clone()).is_some(), good, "{open:o}");
        }
        assert!(sys::uid() == 0 || private("/usr/ethotype".into()).is_none());
        for (link, folder) in [("one", "two"), ("two", "blocks")] {
            fs::create_dir_all(home.path().join(link)).unwrap();
            symlink(&root, home.path().join(link).join(folder)).unwrap();
        }
        assert_eq!(private(home.path().join("one/two")), None);
        assert_eq!(private(home.path().join("one/two/blocks")), None);
    }

    #[test]
    fn hostile_files() {
        let home = TempDir::new().unwrap();
        let file = |name: &str| home.path().join(name);
        fs::write(file("block"), b"1234").unwrap();
        symlink(file("block"), file("link")).unwrap();
        symlink(file("absent"), file("dangling")).unwrap();
        symlink("/dev/zero", file("endless")).unwrap();
        assert!(Command::new("mkfifo").arg(file("pipe")).status().unwrap().success());
        for links in [false, true] {
            assert_eq!(load(&file("block"), 4, links).unwrap(), b"1234");
            assert_eq!(load(&file("block"), 3, links), None);
            for bad in ["pipe", "absent", "dangling", "endless", ""] {
                assert_eq!(load(&file(bad), 4, links), None, "{bad}");
            }
        }
        // Only a folder that the user names may hold links.
        assert_eq!(load(&file("link"), 4, false), None);
        assert_eq!(load(&file("link"), 4, true).unwrap(), b"1234");
        assert_eq!(load(&file("link"), 3, true), None);
        assert_eq!(load_given(home.path(), "link", 4).unwrap(), b"1234");
    }

    #[test]
    fn oldest_blocks_go_first() {
        let home = TempDir::new().unwrap();
        let blocks = [b"a", b"b", b"c"].map(|data| cid(data, Codec::Raw));
        for (age, name) in ["letter.txt", &blocks[0], &blocks[1], &blocks[2]].iter().enumerate() {
            write(home.path(), name, &[0; 100]).unwrap();
            let time = SystemTime::UNIX_EPOCH + Duration::from_secs(age as u64);
            fs::File::options().write(true).open(home.path().join(name)).unwrap().set_modified(time).unwrap();
        }
        let left = || blocks.each_ref().map(|name| home.path().join(name).exists());
        trim(home.path(), 300).unwrap();
        assert_eq!(left(), [true, true, true]);
        trim(home.path(), 250).unwrap();
        assert_eq!(left(), [false, true, true]);
        trim(home.path(), 0).unwrap();
        assert_eq!(left(), [false; 3]);
        assert!(home.path().join("letter.txt").exists());
    }
}
