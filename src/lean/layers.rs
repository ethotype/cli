//! Layers that the kernel has replayed once, kept as compiled Lean modules for the checks that follow.
//!
//! A layer is a model in several parts or a library on it. Replaying the text of a real one takes most of a minute,
//! and importing a module takes none of that. So a check that replayed a layer and ended with an answer leaves the
//! layer behind as a module, under the CID of its list of links. That CID covers the parts and what the layer rests
//! on, down to the model and its Lean.
//!
//! Lean trusts a module that it imports. The kernel does not see its declarations again. So these modules are where
//! the compiled modules of the checker are, which are trusted in the same way: in a folder that only the user can
//! change, apart for every Lean, every source of the checker and every set of limits. Each one has a record of its
//! CID and its SHA-256, and a check gets a module only if it is still what was written. That finds a damaged file
//! and one that was moved to another layer. It finds no file that somebody wrote together with its record, and
//! nothing could: whoever can write there can write a module. The private folder is what keeps a wrong one out.
//!
//! The modules are large, so they do not stay for ever. A check that ends with an answer removes the layers that
//! no check has used for a month, and beyond a limit for all of them those that were used least recently, see
//! `trim`. A layer that is gone is replayed by the next check that needs it, like one that was never kept.
use super::{Limit, Log, modules};
use crate::{
    content::{Codec, hex, sha256, valid},
    models,
    sys::{self, TempDir},
};
use std::{
    ffi::OsString,
    fs::{self, File},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::{Path, PathBuf},
    time::{Duration, Instant, SystemTime},
};

/// The files of a layer in its folder.
const MODULE: &str = "module.olean";
const RECORD: &str = "record";
/// A layer that no check has used for so long is removed.
const UNUSED: Duration = Duration::from_secs(30 * 24 * 60 * 60);
/// The bytes that the kept layers of all checkers may take together. One library takes 10 to 60 MB.
const MOST: u64 = 4 << 30;

/// The Lean module of a layer. A CID has small letters and digits only, so this is one name for Lean and for the
/// file system. Another layer has another CID, and no module of Lean or of the checker has such a name.
fn module(cid: &str) -> String {
    format!("Layer_{cid}")
}

/// What is written beside a module: the layer that it is of, and its SHA-256.
fn record(cid: &str, data: &[u8]) -> String {
    format!("{cid} {}\n", hex(&sha256(data)))
}

/// The file that says that a check replayed this layer and had an answer, and that Lean wrote no module of it.
/// The next check would most likely get none either, so nobody waits for it. Nothing else follows from the file.
fn unkept(cid: &str) -> String {
    format!("{cid}.unkept")
}

/// How long a check waits in all for other checks that replay its layers: a third of the time that it has left,
/// and for a tool without a limit a third of the time that a check of a wallet has. The wait can save a replay,
/// and it must not cost the answer. So two thirds of the time are left for a replay. For a wallet that is 160 of
/// 240 seconds, which is more than the processor time that Lean may use in any check.
fn patience(limit: Limit) -> Duration {
    limit.left().min(Duration::from_secs(models::LIBRARY_SECONDS)) / 3
}

/// How the checker gets a layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Source {
    /// An earlier check kept its module. Lean imports it by this name from the folder of the check.
    Kept(String),
    /// The kernel replays its text. With a name and a file, Lean then writes the module there.
    Replay(Option<(String, PathBuf)>),
}

impl Source {
    /// What tells Lean to write the module of a layer after its text.
    pub fn keep(&self) -> Vec<OsString> {
        match self {
            Self::Replay(Some((name, file))) => vec!["--keep".into(), name.into(), file.into()],
            _ => vec![],
        }
    }
}

/// A layer that this check replays to keep it. Nobody else does that meanwhile.
#[derive(Debug)]
struct Build {
    cid: String,
    folder: TempDir,
    _lock: File,
}

/// The layers of one check, from the model upwards.
#[derive(Debug)]
pub struct Staged {
    pub sources: Vec<Source>,
    /// The bytes of the modules that the check got. Lean maps them into its memory.
    pub kept: u64,
    root: PathBuf,
    builds: Vec<Build>,
    /// The CIDs of these layers, if they are kept at all.
    cids: Vec<String>,
    /// The folder with the folders of all checkers, where layers are removed after the check.
    cache: Option<PathBuf>,
}

/// The folder of the layers that this checker has replayed with these limits. Other limits could refuse a layer.
fn root(checker: &Path, log: &mut Log) -> Option<PathBuf> {
    let name = format!("layers-{}-{}-{}", models::MAX_LARGE, models::LARGE_KERNEL, models::LIBRARY_KERNEL);
    let root = checker.join(name);
    if !sys::present(&root) {
        // Another process may be faster.
        let _ = fs::DirBuilder::new().mode(0o700).create(&root);
    }
    if !modules::private(&root) {
        modules::refuse(&format!("{} is not a directory that only you can use.", root.display()), log);
        return None;
    }
    Some(root)
}

/// Put the module of a layer into the folder of a check, if an earlier check kept it and it is still what that
/// check wrote. Lean gets the very file that was compared: a second name of it, which stays that file whatever
/// happens to the first, or a copy where the file system gives no second name. Returns the size of the module.
fn take(root: &Path, cid: &str, work: &Path) -> Option<u64> {
    let folder = root.join(cid);
    let (file, noted) = (folder.join(MODULE), folder.join(RECORD));
    if !modules::private(&folder) || !sys::regular(&file) || !sys::regular(&noted) {
        return None;
    }
    let known = sys::read_limited(&noted, 256).ok()??;
    let to = work.join(format!("{}.olean", module(cid)));
    let linked = fs::hard_link(&file, &to).is_ok();
    let same = fs::read(if linked { &to } else { &file })
        .ok()
        .filter(|data| known == record(cid, data).as_bytes() && (linked || sys::create_new(&to, data).is_ok()));
    if same.is_none() {
        let _ = fs::remove_file(&to);
    }
    same.map(|data| data.len() as u64)
}

/// Note that a check uses these layers now, which rest on each other in this order. The record of a layer has
/// the time of its last use. A layer is of no use without those below it, so it is a little older than the one
/// below and goes before it.
fn mark(root: &Path, cids: &[String]) {
    let now = SystemTime::now();
    for (depth, cid) in cids.iter().enumerate() {
        // Never through a link. A read-only disk is no reason to end a check.
        let record = File::options().write(true).custom_flags(libc::O_NOFOLLOW).open(root.join(cid).join(RECORD));
        if let (Ok(record), Some(time)) = (record, now.checked_sub(Duration::from_millis(depth as u64))) {
            let _ = record.set_modified(time);
        }
    }
}

/// A folder with a module of a layer, as it is on the disk.
#[derive(Debug)]
struct Kept {
    folder: PathBuf,
    /// The file that a check locks while it replays this layer to keep it.
    lock: PathBuf,
    used: SystemTime,
    size: u64,
}

/// When a layer was last used, and the size of its files. Without a record, the folder is as old as it is itself.
fn state(folder: &Path) -> Option<(SystemTime, u64)> {
    let file = |name: &str| fs::symlink_metadata(folder.join(name)).ok().filter(|info| info.is_file());
    let (module, record) = (file(MODULE), file(RECORD));
    let used = match &record {
        Some(record) => record.modified().ok()?,
        None => fs::symlink_metadata(folder).ok()?.modified().ok()?,
    };
    Some((used, module.map_or(0, |info| info.len()) + record.map_or(0, |info| info.len())))
}

/// The private folders in a folder whose names pass, with these names.
fn folders(parent: &Path, pass: impl Fn(&str) -> bool) -> Vec<(PathBuf, String)> {
    let entries = fs::read_dir(parent).into_iter().flatten().flatten();
    let named = entries.filter_map(|entry| Some((entry.path(), entry.file_name().into_string().ok()?)));
    named.filter(|(path, name)| pass(name) && modules::private(path)).collect()
}

/// The layer that a folder in the folder of the layers belongs to: the folder of a kept layer has its CID as
/// its name, and the folder that a check writes one in has six more characters after `.tmp`.
fn layer_of(name: &str) -> Option<&str> {
    let cid = name.split_once(".tmp").map_or(name, |(cid, rest)| if rest.len() == 6 { cid } else { "" });
    valid(cid, Codec::Dag).then_some(cid)
}

/// Every layer in the cache, of every checker and for every set of limits: `cache/KEY/layers-…/CID`. The cache
/// and each folder on the way must be a plain directory of this user that nobody else can use. Anything else is
/// not looked into, so nothing outside of these folders is ever listed here.
fn stock(cache: &Path) -> Vec<Kept> {
    let mut found = vec![];
    if !modules::private(cache) {
        return found;
    }
    let key = |name: &str| name.len() == 64 && name.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'));
    for (checker, _) in folders(cache, key) {
        for (layers, _) in folders(&checker, |name| name.starts_with("layers-")) {
            for (folder, name) in folders(&layers, |name| layer_of(name).is_some()) {
                let lock = layer_of(&name).map(|cid| layers.join(format!("{cid}.lock")));
                if let (Some(lock), Some((used, size))) = (lock, state(&folder)) {
                    found.push(Kept { folder, lock, used, size });
                }
            }
        }
    }
    found
}

/// How long a removal waits for the lock of a layer. The next check comes to a layer that is locked now. The unit
/// tests share one process, and a program that one of them starts holds the locks of all others until it runs.
const MOMENT: Duration = if cfg!(test) { Duration::from_millis(300) } else { Duration::ZERO };

/// Remove one layer: its two files, and then its folder if that is empty. A check that replays this layer holds
/// its lock, so nothing is removed then, and nothing if a check has kept or used the layer since it was listed.
/// A check that reads the layer at this moment finds it whole or not at all, see `take`, and it has its own name
/// of a module that it compared. Returns the bytes that are gone, also if another check has removed them.
fn remove(layer: &Kept) -> u64 {
    let gone = || layer.size.saturating_sub(state(&layer.folder).map_or(0, |(_, left)| left));
    let Ok(Some(_lock)) = modules::lock_within(&layer.lock, MOMENT) else { return gone() };
    if modules::private(&layer.folder) && state(&layer.folder) == Some((layer.used, layer.size)) {
        // Without its record no check takes the module.
        let _ = fs::remove_file(layer.folder.join(RECORD));
        let _ = fs::remove_file(layer.folder.join(MODULE));
        let _ = fs::remove_dir(&layer.folder);
    }
    gone()
}

/// Remove the layers that no check has used for so long, and then those that were used least recently, until
/// all that are left take at most so many bytes. This looks at the layers of every checker in the cache, also
/// of versions that are not in use any more. Nothing here is an error for a check: what cannot be removed stays.
fn trim(cache: &Path, now: SystemTime, unused: Duration, most: u64) {
    reduce(stock(cache), now, unused, most);
}

/// The same for the layers of a list. Other checks go on meanwhile, so it can be out of date.
fn reduce(mut layers: Vec<Kept>, now: SystemTime, unused: Duration, most: u64) {
    layers.sort_by_key(|layer| layer.used);
    let mut total: u64 = layers.iter().map(|layer| layer.size).sum();
    for layer in &layers {
        let old = now.duration_since(layer.used).is_ok_and(|age| age > unused);
        if !old && total <= most {
            break;
        }
        total -= remove(layer);
    }
}

/// Remove what an interrupted check left of a layer. Only the holder of its lock writes such folders.
fn sweep(root: &Path, prefix: &str) {
    for entry in fs::read_dir(root).into_iter().flatten().flatten() {
        if entry.file_name().to_string_lossy().starts_with(prefix) {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
}

/// Give a check the modules of its layers, as far as they are kept, and plan to keep the others. cids are the
/// CIDs of the model and of the libraries on it, each resting on the one before. checker is the folder from
/// `modules::stage`. Without it nothing is kept, and Lean replays every text, as it does for whatever follows a
/// layer that it replays: the module of a library imports the one below, so it is of no use on a text.
///
/// One check at a time replays a layer to keep it, and holds the lock of the layer until it ends. Another check
/// waits for that module, but only for a part of its time, see `patience`. Then it replays the text beside the
/// first one and keeps nothing, as every check did before layers were kept. So the wait does not take the time
/// that a replay needs, and nothing here ends a check.
pub fn stage(checker: Option<&Path>, cids: &[String], work: &Path, log: &mut Log, limit: Limit) -> Staged {
    let known = cids.iter().all(|cid| valid(cid, Codec::Dag));
    // Every check that uses the cache tidies it afterwards, also one without layers.
    let cache = checker.and_then(Path::parent).map(Path::to_path_buf);
    let Some(root) = checker.filter(|_| known && !cids.is_empty()).and_then(|checker| root(checker, log)) else {
        let sources = vec![Source::Replay(None); cids.len()];
        return Staged { sources, kept: 0, root: PathBuf::new(), builds: vec![], cids: vec![], cache };
    };
    let mut staged = Staged { sources: vec![], kept: 0, root, builds: vec![], cids: cids.to_vec(), cache };
    let until = Instant::now() + patience(limit);
    // Whether every layer so far is a module in work, and whether every other one gets a module.
    let (mut whole, mut kept) = (true, true);
    for cid in cids {
        let mut found = if whole { take(&staged.root, cid, work) } else { None };
        let mut build = None;
        if found.is_none() && kept {
            // Another check may be replaying this layer. Wait for it and look again. If the last check that
            // replayed it had no module to keep, there is nothing to wait for: take the lock only if it is free.
            let hopeless = sys::present(&staged.root.join(unkept(cid)));
            let wait = if hopeless { Duration::ZERO } else { until.saturating_duration_since(Instant::now()) };
            // Without the lock the check replays and keeps nothing. So does it on a full or read-only disk.
            if let Ok(Some(lock)) = modules::lock_within(&staged.root.join(format!("{cid}.lock")), wait) {
                found = if whole { take(&staged.root, cid, work) } else { None };
                if found.is_none() {
                    let prefix = format!("{cid}.tmp");
                    sweep(&staged.root, &prefix);
                    build = TempDir::within(&staged.root, &prefix).ok().map(|folder| (folder, lock));
                }
            }
        }
        if let Some(size) = found {
            staged.sources.push(Source::Kept(module(cid)));
            staged.kept += size;
            continue;
        }
        (whole, kept) = (false, build.is_some());
        let out = build.as_ref().map(|(folder, _)| (module(cid), folder.path().join(MODULE)));
        staged.sources.push(Source::Replay(out));
        staged.builds.extend(build.map(|(folder, lock)| Build { cid: cid.clone(), folder, _lock: lock }));
    }
    // The modules that the check got are in use from now on, whatever its answer will be.
    let taken = staged.sources.iter().take_while(|source| matches!(source, Source::Kept(_))).count();
    mark(&staged.root, &cids[..taken]);
    staged
}

impl Staged {
    /// Keep the modules that Lean wrote. Call this after a check that ended with an answer, and after no other:
    /// then every layer passed its replay within the limits of that check. A module that could not be written or
    /// kept ends this without an error, also for the layers above it, which would import it. Then remove the
    /// layers that have not been used for long, or that are too many, see `trim`.
    pub fn keep(self) {
        self.keep_until(SystemTime::now(), UNUSED, MOST);
    }

    fn keep_until(mut self, now: SystemTime, unused: Duration, most: u64) {
        self.write();
        // The layers of this check are the newest now, the lowest one last. Their locks are free again.
        mark(&self.root, &self.cids);
        if let Some(cache) = &self.cache {
            trim(cache, now, unused, most);
        }
    }

    fn write(&mut self) {
        for build in std::mem::take(&mut self.builds) {
            let (file, entry) = (build.folder.path().join(MODULE), self.root.join(&build.cid));
            let note = self.root.join(unkept(&build.cid));
            if !sys::present(&file) {
                // Lean keeps no model whose text leaves out a name that the kernel adds, and it may have failed
                // to write. Say that there was nothing to keep, see `stage`.
                let _ = sys::create_new(&note, b"");
                break;
            }
            let noted = sys::regular(&file)
                && fs::read(&file).is_ok_and(|data| {
                    sys::create_new(&build.folder.path().join(RECORD), record(&build.cid, &data).as_bytes()).is_ok()
                });
            // What is there was not used: it is damaged, or it is above a layer that was.
            let cleared = match fs::symlink_metadata(&entry) {
                Ok(info) if info.is_dir() => fs::remove_dir_all(&entry).is_ok(),
                Ok(_) => fs::remove_file(&entry).is_ok(),
                Err(_) => true,
            };
            // No part of a layer becomes visible: the folder has all of it before it gets its name.
            if !(noted && cleared && fs::rename(build.folder.path(), &entry).is_ok()) {
                break;
            }
            let _ = fs::remove_file(&note);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        os::unix::fs::{PermissionsExt, symlink},
        sync::atomic::{AtomicUsize, Ordering},
    };

    const MODEL: &str = "bafyreidatr7kwzwkvuopryeylioar2ww45g3tsb3f2optln2caix7fuuiu";
    const LIBRARY: &str = "bafyreih5suffbdg5qchvbfslb7wpfwzawvk7mtwnefw3fzhp77evlsiodu";
    const UPPER: &str = "bafyreiaih2nry5w2dri2m6tmg2txgl3zd7dquv2tdzybff6vxjtim4qzai";
    const LAYERS: &str = "layers-100663296-20000000-120000000";

    fn cids(all: &[&str]) -> Vec<String> {
        all.iter().map(|cid| cid.to_string()).collect()
    }

    /// One check of these layers. Lean writes the module of each layer that it replays, unless it is in fails.
    /// Returns what the check was given for each layer: the bytes of a kept module, or None for a text.
    fn check(checker: &Path, all: &[&str], fails: &[&str], answer: bool) -> Vec<Option<Vec<u8>>> {
        let work = TempDir::new().unwrap();
        let staged = stage(Some(checker), &cids(all), work.path(), &mut Log::quiet(), Limit::seconds(5));
        let mut given = vec![];
        for (cid, source) in all.iter().zip(&staged.sources) {
            given.push(match source {
                Source::Kept(name) => {
                    assert_eq!(name, &format!("Layer_{cid}"));
                    Some(fs::read(work.path().join(format!("{name}.olean"))).unwrap())
                }
                Source::Replay(Some((name, file))) => {
                    assert_eq!((name, source.keep().len()), (&format!("Layer_{cid}"), 3));
                    if !fails.contains(cid) {
                        fs::write(file, format!("module of {cid}")).unwrap();
                    }
                    None
                }
                Source::Replay(None) => panic!("nothing is kept of {cid}"),
            });
        }
        // Only the modules of the layers that are kept are in the folder of the check.
        let kept: Vec<_> = given.iter().flatten().collect();
        assert_eq!(fs::read_dir(work.path()).unwrap().count(), kept.len());
        assert_eq!(staged.kept, kept.iter().map(|module| module.len() as u64).sum::<u64>());
        if answer {
            staged.keep();
        }
        given
    }

    fn layers(checker: &Path) -> PathBuf {
        root(checker, &mut Log::quiet()).unwrap()
    }

    fn folder(checker: &Path) -> Vec<String> {
        let entries = fs::read_dir(layers(checker)).unwrap().map(|entry| entry.unwrap().file_name());
        let mut names: Vec<_> = entries.map(|name| name.to_string_lossy().into_owned()).collect();
        names.sort();
        names
    }

    /// The names in the folder of the layers, without the locks and the notes that a layer was not kept.
    fn names(checker: &Path) -> Vec<String> {
        folder(checker).into_iter().filter(|name| !name.ends_with(".lock") && !name.ends_with(".unkept")).collect()
    }

    /// The layers that a check with an answer had no module of.
    fn unkept_layers(checker: &Path) -> Vec<String> {
        folder(checker).iter().filter_map(|name| name.strip_suffix(".unkept")).map(String::from).collect()
    }

    fn module_of(cid: &str) -> Option<Vec<u8>> {
        Some(format!("module of {cid}").into_bytes())
    }

    const DAY: Duration = Duration::from_secs(24 * 60 * 60);
    /// The bytes of a layer of these tests: its module and its record.
    const SIZE: u64 = 69 + 125;

    /// A cache with the folders of two checkers, as the wallet makes them.
    fn two_checkers() -> (TempDir, PathBuf, PathBuf) {
        let cache = TempDir::new().unwrap();
        let checker = |key: &str| {
            let folder = cache.path().join(key.repeat(64));
            fs::DirBuilder::new().mode(0o700).create(&folder).unwrap();
            folder
        };
        let (first, second) = (checker("a"), checker("0"));
        (cache, first, second)
    }

    /// Say that the layer in this folder was last used so long before now.
    fn used(folder: &Path, now: SystemTime, ago: Duration) {
        let file = if folder.join(RECORD).exists() { folder.join(RECORD) } else { folder.to_path_buf() };
        File::open(file).unwrap().set_modified(now - ago).unwrap();
    }

    fn last_use(folder: &Path) -> SystemTime {
        fs::metadata(folder.join(RECORD)).unwrap().modified().unwrap()
    }

    /// Every name below a folder, and what a file there holds or a link leads to.
    fn tree(folder: &Path) -> Vec<String> {
        let mut found = vec![];
        let mut entries: Vec<_> = fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().path()).collect();
        entries.sort();
        for path in entries {
            let info = fs::symlink_metadata(&path).unwrap();
            let name = path.display().to_string();
            if info.is_dir() {
                found.push(format!("{name}/ {:o}", info.permissions().mode() & 0o777));
                found.extend(tree(&path));
            } else if info.is_symlink() {
                found.push(format!("{name} -> {}", fs::read_link(&path).unwrap().display()));
            } else {
                found.push(format!("{name} = {}", String::from_utf8_lossy(&fs::read(&path).unwrap())));
            }
        }
        found
    }

    #[test]
    fn a_layer_that_no_check_uses_goes_after_a_month() {
        let (cache, checker, other) = two_checkers();
        let (cache, checker, other) = (cache.path(), checker.as_path(), other.as_path());
        let all = [MODEL, LIBRARY, UPPER];
        let started = SystemTime::now();
        assert_eq!(check(checker, &all, &[], true), [None, None, None]);
        assert_eq!(check(other, &[MODEL, LIBRARY], &[], true), [None, None]);
        let root = layers(checker);
        // A check that has kept its layers has used them now, each a little before the one below.
        let times = all.map(|cid| last_use(&root.join(cid)));
        assert!(times[0] >= started && times[0] <= SystemTime::now());
        assert_eq!([times[1], times[2]], [1, 2].map(|depth| times[0] - Duration::from_millis(depth)));
        // Nothing goes before its time.
        let whole = tree(cache);
        let now = SystemTime::now();
        trim(cache, now + 29 * DAY, UNUSED, MOST);
        assert_eq!(tree(cache), whole);
        assert_eq!(UNUSED, 30 * DAY);
        // Every check that gets a layer uses it, also one without an answer. Each check with an answer removes
        // what is old then: here the library that only the first check used.
        for cid in all {
            used(&root.join(cid), now, 40 * DAY);
        }
        used(&layers(other).join(LIBRARY), now, 31 * DAY);
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], false), [module_of(MODEL), module_of(LIBRARY)]);
        assert_eq!((names(checker), names(other)), (cids(&[UPPER, MODEL, LIBRARY]), cids(&[MODEL, LIBRARY])));
        assert!(
            last_use(&root.join(LIBRARY)) >= now - Duration::from_secs(1)
                && last_use(&root.join(UPPER)) < now - 39 * DAY
        );
        // The layers of another checker go too, and a check without layers looks as well.
        assert_eq!(check(checker, &[], &[], true), [None; 0]);
        assert_eq!((names(checker), names(other)), (cids(&[MODEL, LIBRARY]), cids(&[MODEL])));
        // The locks stay, and a layer that is gone is replayed and kept like one that never was.
        assert!(folder(checker).contains(&format!("{UPPER}.lock")));
        assert_eq!(check(checker, &all, &[], true), [module_of(MODEL), module_of(LIBRARY), None]);
        assert_eq!(check(checker, &all, &[], true), all.map(module_of));
        // After a month without a check, everything goes with the first one.
        trim(cache, SystemTime::now() + 31 * DAY, UNUSED, MOST);
        assert_eq!((names(checker), names(other)), (vec![], vec![]));
        // A clock that went back makes nothing old.
        check(checker, &all, &[], true);
        let whole = tree(cache);
        trim(cache, SystemTime::now() - 365 * DAY, UNUSED, MOST);
        assert_eq!(tree(cache), whole);
    }

    #[test]
    fn beyond_the_limit_the_layers_used_longest_ago_go_first() {
        let (cache, checker, other) = two_checkers();
        let (cache, checker, other) = (cache.path(), checker.as_path(), other.as_path());
        let all = [MODEL, LIBRARY, UPPER];
        check(checker, &all, &[], true);
        check(other, &[MODEL, LIBRARY], &[], true);
        let (root, now) = (layers(checker), SystemTime::now());
        let sizes: Vec<_> = stock(cache).iter().map(|layer| layer.size).collect();
        assert_eq!(sizes, [SIZE; 5]);
        // Within the limit nothing goes, whatever its age below a month.
        used(&layers(other).join(MODEL), now, 29 * DAY);
        used(&layers(other).join(LIBRARY), now, DAY);
        let whole = tree(cache);
        trim(cache, now, UNUSED, 5 * SIZE);
        assert_eq!(tree(cache), whole);
        // One byte less, and the layer that was used longest ago goes, of whichever checker. Its folder stays
        // if it holds something else, and what went still counts: no other layer goes for it.
        let (oldest, notes) = (layers(other).join(MODEL), layers(other).join(MODEL).join("notes"));
        fs::write(&notes, "mine").unwrap();
        trim(cache, now, UNUSED, 5 * SIZE - 1);
        assert_eq!((names(checker), names(other)), (cids(&[UPPER, MODEL, LIBRARY]), cids(&[MODEL, LIBRARY])));
        assert_eq!(fs::read_dir(&oldest).unwrap().count(), 1);
        fs::remove_file(&notes).unwrap();
        fs::remove_dir(&oldest).unwrap();
        // Then the next one.
        trim(cache, now, UNUSED, 3 * SIZE);
        assert_eq!((names(checker), names(other)), (cids(&[UPPER, MODEL, LIBRARY]), vec![]));
        // A library goes before the layers that it rests on, which the same check used.
        trim(cache, now, UNUSED, 2 * SIZE);
        assert_eq!(names(checker), [MODEL, LIBRARY]);
        trim(cache, now, UNUSED, 2 * SIZE - 1);
        assert_eq!(names(checker), [MODEL]);
        // The layers that a check has used since stay, also if another one was used after them before.
        check(checker, &all, &[], true);
        for (cid, hours) in [(MODEL, 3), (LIBRARY, 3), (UPPER, 2)] {
            used(&root.join(cid), now, hours * DAY / 24);
        }
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], false), [module_of(MODEL), module_of(LIBRARY)]);
        trim(cache, SystemTime::now(), UNUSED, 2 * SIZE);
        assert_eq!(names(checker), [MODEL, LIBRARY]);
        // A check keeps what it replays, and then the limit holds again. Its own layers are the newest.
        check(other, &[MODEL, LIBRARY], &[], true);
        used(&layers(other).join(MODEL), now, DAY / 24);
        used(&layers(other).join(LIBRARY), now, DAY / 24);
        used(&root.join(LIBRARY), now, DAY / 12);
        let work = TempDir::new().unwrap();
        let staged = stage(Some(checker), &cids(&[MODEL, UPPER]), work.path(), &mut Log::quiet(), Limit::seconds(5));
        let Source::Replay(Some((_, file))) = &staged.sources[1] else { panic!("{:?}", staged.sources) };
        fs::write(file, format!("module of {UPPER}")).unwrap();
        staged.keep_until(SystemTime::now(), UNUSED, 2 * SIZE);
        assert_eq!((names(checker), names(other)), (cids(&[UPPER, MODEL]), vec![]));
        // Without room for any layer, a check still gets what is kept, and keeps nothing after its answer.
        let work = TempDir::new().unwrap();
        let staged = stage(Some(checker), &cids(&all), work.path(), &mut Log::quiet(), Limit::seconds(5));
        assert_eq!(staged.sources[0], Source::Kept(module(MODEL)));
        for source in &staged.sources[1..] {
            let Source::Replay(Some((_, file))) = source else { panic!("{:?}", staged.sources) };
            fs::write(file, "module").unwrap();
        }
        staged.keep_until(SystemTime::now(), UNUSED, 0);
        assert_eq!(names(checker), [""; 0]);
        assert_eq!(fs::read(work.path().join(format!("Layer_{MODEL}.olean"))).ok(), module_of(MODEL));
        assert_eq!(MOST, 4 * 1024 * 1024 * 1024);
    }

    #[test]
    fn a_layer_that_another_check_has_removed_takes_no_room() {
        let (cache, checker, other) = two_checkers();
        let (cache, checker, other) = (cache.path(), checker.as_path(), other.as_path());
        let all = [MODEL, LIBRARY, UPPER];
        let root = layers(checker);
        // What two checks find when they start to tidy the same cache, the layer of the other checker being the
        // oldest. There is room for three layers.
        let listed = || {
            check(checker, &all, &[], true);
            check(other, &[MODEL], &[], true);
            used(&layers(other).join(MODEL), SystemTime::now(), DAY);
            let found = stock(cache);
            assert_eq!(found.len(), 4);
            found
        };
        let room = |layers: Vec<Kept>| reduce(layers, SystemTime::now(), UNUSED, 3 * SIZE);
        // The first check has removed the oldest one. That is enough, so the second one removes nothing.
        let found = listed();
        room(stock(cache));
        room(found);
        assert_eq!((names(checker), names(other)), (cids(&[UPPER, MODEL, LIBRARY]), vec![]));
        // The whole folder can be gone too, with the lock.
        let found = listed();
        fs::rename(layers(other), cache.join("aside")).unwrap();
        room(found);
        assert_eq!(names(checker), cids(&[UPPER, MODEL, LIBRARY]));
        fs::rename(cache.join("aside"), layers(other)).unwrap();
        // A layer that stays takes its room, whether a check holds its lock or has used it since. The next goes.
        let found = listed();
        let lock = modules::lock_within(&layers(other).join(format!("{MODEL}.lock")), Duration::ZERO).unwrap().unwrap();
        room(found);
        drop(lock);
        assert_eq!((names(checker), names(other)), (cids(&[MODEL, LIBRARY]), cids(&[MODEL])));
        let found = listed();
        used(&layers(other).join(MODEL), SystemTime::now(), Duration::ZERO);
        room(found);
        assert_eq!((names(checker), names(other)), (cids(&[MODEL, LIBRARY]), cids(&[MODEL])));
        assert!(!root.join(UPPER).exists());
    }

    #[test]
    fn only_whole_layers_that_nobody_writes_are_removed() {
        let (cache, checker, other) = two_checkers();
        let (cache, checker, other) = (cache.path(), checker.as_path(), other.as_path());
        let all = [MODEL, LIBRARY, UPPER];
        check(checker, &all, &[], true);
        let root = layers(checker);
        let later = SystemTime::now() + 31 * DAY;
        // Another check replays the library on the model at this moment, and Lean is writing its module. A check
        // that was interrupted long ago left its folder of the upper library.
        let work = TempDir::new().unwrap();
        fs::remove_dir_all(root.join(LIBRARY)).unwrap();
        let staged = stage(Some(checker), &cids(&[MODEL, LIBRARY]), work.path(), &mut Log::quiet(), Limit::seconds(5));
        let Source::Replay(Some((_, file))) = &staged.sources[1] else { panic!("{:?}", staged.sources) };
        fs::write(file, "half a mod").unwrap();
        let building = file.parent().unwrap().to_path_buf();
        let left = root.join(format!("{UPPER}.tmpAbc123"));
        fs::DirBuilder::new().mode(0o700).create(&left).unwrap();
        fs::write(left.join(MODULE), "half a module").unwrap();
        // Everything else in the cache that is no layer: the modules of the checker, the locks, a note, folders
        // with other names, and layers that are not below a checker of this cache.
        let plain =
            |path: PathBuf| fs::DirBuilder::new().recursive(true).mode(0o700).create(&path).map(|()| path).unwrap();
        let layer = |folder: PathBuf| {
            let folder = plain(folder);
            fs::write(folder.join(MODULE), "module").unwrap();
            fs::write(folder.join(RECORD), "record").unwrap();
            folder
        };
        fs::write(checker.join("Verify.olean"), "checker").unwrap();
        fs::write(cache.join(".lock"), "").unwrap();
        fs::write(root.join(format!("{UPPER}.unkept")), "").unwrap();
        let outside = TempDir::new().unwrap();
        let far = layer(outside.path().join("b".repeat(64)).join(LAYERS).join(MODEL));
        let stay = [
            layer(cache.join(MODEL)),
            layer(cache.join(LAYERS).join(MODEL)),
            layer(cache.join("tmpAbc123").join(LAYERS).join(MODEL)),
            layer(cache.join("A".repeat(64)).join(LAYERS).join(MODEL)),
            layer(cache.join("c".repeat(63)).join(LAYERS).join(MODEL)),
            layer(checker.join(MODEL)),
            layer(checker.join("layer").join(MODEL)),
            layer(checker.join("other").join(LAYERS).join(MODEL)),
            layer(root.join(MODEL).join(LIBRARY)),
            layer(root.join("Verify")),
            layer(root.join(&MODEL[..58])),
            layer(root.join(MODEL.to_uppercase())),
            layer(root.join(format!("{MODEL}.tmp"))),
            layer(root.join(format!("{MODEL}.tmpAbc1234"))),
            layer(root.join(format!("{MODEL}.lock.tmpAbc123"))),
            layer(root.join(format!("x.tmp{MODEL}"))),
        ];
        // A link to a checker, to its layers and to a layer, and folders that others can read.
        symlink(outside.path().join("b".repeat(64)), cache.join("b".repeat(64))).unwrap();
        symlink(far.parent().unwrap(), other.join(LAYERS)).unwrap();
        symlink(&far, plain(cache.join("d".repeat(64)).join(LAYERS)).join(MODEL)).unwrap();
        let open = [
            layer(cache.join("e".repeat(64)).join(LAYERS).join(MODEL)),
            layer(cache.join("f".repeat(64)).join(LAYERS).join(MODEL)),
            layer(cache.join("1".repeat(64)).join(LAYERS).join(MODEL)),
        ];
        fs::set_permissions(&open[0], fs::Permissions::from_mode(0o750)).unwrap();
        fs::set_permissions(open[1].parent().unwrap(), fs::Permissions::from_mode(0o705)).unwrap();
        fs::set_permissions(open[2].parent().unwrap().parent().unwrap(), fs::Permissions::from_mode(0o770)).unwrap();
        // A file in the place of a layer, and one that somebody put into a layer.
        fs::write(root.join(LIBRARY), "file").unwrap();
        fs::write(root.join(UPPER).join("notes"), "mine").unwrap();
        for folder in stay.iter().chain(&open).chain([&far]) {
            assert!(folder.join(RECORD).is_file());
        }

        let (before, apart) = (tree(cache), tree(outside.path()));
        trim(cache, later, UNUSED, 0);
        // The model and the upper library of the first check are gone, and what was left of the interrupted
        // one: their modules and records, and the folder unless it holds something else. Here the model holds
        // a folder and the library a file.
        let mut gone = vec![
            format!("{} = module of {MODEL}", root.join(MODEL).join(MODULE).display()),
            format!("{} = {}", root.join(MODEL).join(RECORD).display(), record(MODEL, &module_of(MODEL).unwrap())),
            format!("{} = module of {UPPER}", root.join(UPPER).join(MODULE).display()),
            format!("{} = {}", root.join(UPPER).join(RECORD).display(), record(UPPER, &module_of(UPPER).unwrap())),
            format!("{}/ 700", left.display()),
            format!("{} = half a module", left.join(MODULE).display()),
        ];
        let after = tree(cache);
        let mut removed: Vec<_> = before.iter().filter(|entry| !after.contains(entry)).cloned().collect();
        removed.sort();
        gone.sort();
        assert_eq!(removed, gone);
        assert!(after.iter().all(|entry| before.contains(entry)));
        assert_eq!(tree(outside.path()), apart);
        assert!(root.join(MODEL).join(LIBRARY).join(RECORD).is_file() && building.join(MODULE).is_file());

        // The check that was writing ends, and its layer is kept. Then it can go like the others.
        fs::write(building.join(MODULE), format!("module of {LIBRARY}")).unwrap();
        staged.keep_until(SystemTime::now(), UNUSED, MOST);
        assert!(names(checker).contains(&LIBRARY.to_string()) && !sys::present(&building));
        let lock = modules::lock_within(&root.join(format!("{LIBRARY}.lock")), Duration::ZERO).unwrap().unwrap();
        trim(cache, later, UNUSED, 0);
        assert!(root.join(LIBRARY).join(RECORD).is_file());
        drop(lock);
        trim(cache, later, UNUSED, 0);
        assert!(!sys::present(&root.join(LIBRARY)));

        // A cache that others can use is not looked into.
        check(checker, &[LIBRARY], &[], true);
        fs::set_permissions(cache, fs::Permissions::from_mode(0o750)).unwrap();
        let whole = tree(cache);
        trim(cache, later, UNUSED, 0);
        assert_eq!(tree(cache), whole);
        fs::set_permissions(cache, fs::Permissions::from_mode(0o700)).unwrap();
        trim(cache, later, UNUSED, 0);
        assert_ne!(tree(cache), whole);
        // Nor is there anything to do without a cache, or in a folder that is none.
        trim(&cache.join("absent"), later, UNUSED, 0);
        trim(&checker.join("Verify.olean"), later, UNUSED, 0);
    }

    #[test]
    fn a_check_has_its_modules_whatever_is_removed_meanwhile() {
        let (cache, checker, _) = two_checkers();
        let (cache, checker) = (cache.path(), checker.as_path());
        let all = [MODEL, LIBRARY, UPPER];
        check(checker, &all, &[], true);
        let root = layers(checker);
        let later = SystemTime::now() + 31 * DAY;
        // A check got its modules, and another one removes these layers before Lean reads them.
        let work = TempDir::new().unwrap();
        let staged = stage(Some(checker), &cids(&all), work.path(), &mut Log::quiet(), Limit::seconds(5));
        assert_eq!(staged.sources, all.map(|cid| Source::Kept(module(cid))));
        trim(cache, later, UNUSED, MOST);
        assert_eq!(names(checker), [""; 0]);
        for cid in all {
            let given = fs::read(work.path().join(format!("Layer_{cid}.olean"))).unwrap();
            assert_eq!(Some(given), module_of(cid));
        }
        // Its answer is no reason to keep them again, and nothing fails.
        staged.keep();
        assert_eq!(names(checker), [""; 0]);
        assert_eq!(check(checker, &all, &[], true), [None, None, None]);

        // A layer that a check has used since the list was made stays, and so does one that was replaced.
        let listed = stock(cache);
        assert_eq!(listed.len(), 3);
        let model = listed.iter().find(|layer| layer.folder == root.join(MODEL)).unwrap();
        used(&root.join(MODEL), later, Duration::ZERO);
        assert!(remove(model) == 0 && root.join(MODEL).join(MODULE).is_file());
        used(&root.join(MODEL), model.used, Duration::ZERO);
        fs::write(root.join(MODEL).join(MODULE), "a longer module than before, of another check".repeat(2)).unwrap();
        assert!(remove(model) == 0 && root.join(MODEL).join(MODULE).is_file());
        // A layer whose record is gone is half removed: no check takes it, and the next removal ends that.
        let upper = listed.iter().find(|layer| layer.folder == root.join(UPPER)).unwrap();
        fs::remove_file(root.join(UPPER).join(RECORD)).unwrap();
        assert_eq!((remove(upper), root.join(UPPER).join(MODULE).is_file()), (125, true));
        assert_eq!(check(checker, &[MODEL, LIBRARY, UPPER], &[], false), [None, None, None]);
        used(&root.join(UPPER), SystemTime::now(), 31 * DAY);
        trim(cache, SystemTime::now(), UNUSED, MOST);
        assert_eq!(names(checker), [MODEL, LIBRARY]);

        // Many checks at once take, keep and remove the same layers. Each gets a whole module or none.
        let (taken, replayed) = (AtomicUsize::new(0), AtomicUsize::new(0));
        let (taken, replayed) = (&taken, &replayed);
        std::thread::scope(|scope| {
            for thread in 0..6 {
                scope.spawn(move || {
                    for round in 0..60 {
                        let work = TempDir::new().unwrap();
                        let staged =
                            stage(Some(checker), &cids(&all), work.path(), &mut Log::quiet(), Limit::seconds(0));
                        for (cid, source) in all.iter().zip(&staged.sources) {
                            match source {
                                Source::Kept(name) => {
                                    let given = fs::read(work.path().join(format!("{name}.olean"))).unwrap();
                                    assert_eq!(Some(given), module_of(cid));
                                    taken.fetch_add(1, Ordering::Relaxed);
                                }
                                Source::Replay(Some((_, file))) => {
                                    fs::write(file, format!("module of {cid}")).unwrap();
                                    replayed.fetch_add(1, Ordering::Relaxed);
                                }
                                Source::Replay(None) => {}
                            }
                        }
                        // Every third check finds everything old, or no room at all.
                        let (now, most) = match (thread + round) % 3 {
                            0 => (later, MOST),
                            1 => (SystemTime::now(), SIZE),
                            _ => (SystemTime::now(), MOST),
                        };
                        staged.keep_until(now, UNUSED, most);
                    }
                });
            }
        });
        let (taken, replayed) = (taken.load(Ordering::Relaxed), replayed.load(Ordering::Relaxed));
        assert!(taken > 0 && replayed > 3, "{taken} taken, {replayed} replayed");
        // What is left is whole, and a check gets it.
        let rest = names(checker);
        assert!(rest.iter().all(|name| all.contains(&&name[..])), "{rest:?}");
        check(checker, &all, &[], true);
        assert_eq!(check(checker, &all, &[], true), all.map(module_of));
    }

    #[test]
    fn a_layer_is_replayed_once() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        let all = [MODEL, LIBRARY, UPPER];
        assert_eq!(check(checker, &all, &[], true), [None, None, None]);
        assert_eq!(names(checker), [UPPER, MODEL, LIBRARY]);
        let entry = layers(checker).join(MODEL);
        assert_eq!(fs::metadata(&entry).unwrap().permissions().mode() & 0o777, 0o700);
        let digest = hex(&sha256(&module_of(MODEL).unwrap()));
        assert_eq!(fs::read_to_string(entry.join(RECORD)).unwrap(), format!("{MODEL} {digest}\n"));
        assert_eq!(check(checker, &all, &[], true), all.map(module_of));
        // A rule alone and a proof with the lower library get what they need, and nothing of another chain.
        assert_eq!(check(checker, &[MODEL], &[], true), [module_of(MODEL)]);
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], true), [module_of(MODEL), module_of(LIBRARY)]);
        // The folder says which limits these layers passed.
        assert!(layers(checker).ends_with(LAYERS));
    }

    #[test]
    fn only_a_check_with_an_answer_keeps_its_layers() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        let all = [MODEL, LIBRARY, UPPER];
        // Lean ended without an answer, or wrote no module at all. Only the second is worth a note: the lowest
        // layer that had no module is not waited for, see `stage`.
        assert_eq!(check(checker, &all, &[], false), [None, None, None]);
        assert_eq!((names(checker), unkept_layers(checker)), (vec![], vec![]));
        assert_eq!(check(checker, &all, &all, true), [None, None, None]);
        assert_eq!((names(checker), unkept_layers(checker)), (vec![], cids(&[MODEL])));
        // A module is of no use without the one that it imports.
        assert_eq!(check(checker, &all, &[LIBRARY], true), [None, None, None]);
        assert_eq!((names(checker), unkept_layers(checker)), (cids(&[MODEL]), cids(&[LIBRARY])));
        assert_eq!(check(checker, &all, &[MODEL], true), [module_of(MODEL), None, None]);
        // The note goes when the layer is kept after all.
        assert_eq!(unkept_layers(checker), [""; 0]);
        assert_eq!(check(checker, &all, &[], true), all.map(module_of));
    }

    #[test]
    fn a_damaged_layer_is_replayed_with_all_above_it() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        let all = [MODEL, LIBRARY, UPPER];
        check(checker, &all, &[], true);
        let (root, text) = (layers(checker), module_of(LIBRARY).unwrap());
        let file = |cid: &str, name: &str| root.join(cid).join(name);
        // The same bytes under another name of this folder, and a link in their place. Somebody else could change
        // what a link leads to, after it was compared.
        let link = |name: &str| {
            fs::rename(file(LIBRARY, name), file(LIBRARY, "aside")).unwrap();
            symlink(file(LIBRARY, "aside"), file(LIBRARY, name)).unwrap();
        };
        let damage: [(&str, &dyn Fn()); 11] = [
            ("a link to the module", &|| link(MODULE)),
            ("a link to the record", &|| link(RECORD)),
            ("a changed byte", &|| fs::write(file(LIBRARY, MODULE), [&text[..9], b"x", &text[10..]].concat()).unwrap()),
            ("a cut file", &|| fs::write(file(LIBRARY, MODULE), &text[..text.len() - 1]).unwrap()),
            ("an empty file", &|| fs::write(file(LIBRARY, MODULE), "").unwrap()),
            ("no file", &|| fs::remove_file(file(LIBRARY, MODULE)).unwrap()),
            ("a link to another module", &|| {
                fs::remove_file(file(LIBRARY, MODULE)).unwrap();
                symlink(file(UPPER, MODULE), file(LIBRARY, MODULE)).unwrap();
            }),
            ("another record", &|| fs::write(file(LIBRARY, RECORD), record(LIBRARY, b"other")).unwrap()),
            ("no record", &|| fs::remove_file(file(LIBRARY, RECORD)).unwrap()),
            ("a folder that others can read", &|| {
                fs::set_permissions(root.join(LIBRARY), fs::Permissions::from_mode(0o750)).unwrap();
            }),
            ("no folder", &|| fs::remove_dir_all(root.join(LIBRARY)).unwrap()),
        ];
        for (what, change) in damage {
            change();
            // The library above is whole, and it is replayed too. The model below is used.
            assert_eq!(check(checker, &all, &[], false), [module_of(MODEL), None, None], "{what}");
            assert_eq!(check(checker, &all, &[], true), [module_of(MODEL), None, None], "{what}");
            assert_eq!(check(checker, &all, &[], true), all.map(module_of), "repaired after {what}");
        }
        // A library whose model is gone.
        fs::write(file(MODEL, MODULE), "").unwrap();
        assert_eq!(check(checker, &all, &[], true), [None, None, None]);
        assert_eq!(check(checker, &all, &[], true), all.map(module_of));
        // The folder of a layer as a link to that of another layer, or as a file.
        fs::remove_dir_all(root.join(LIBRARY)).unwrap();
        symlink(root.join(UPPER), root.join(LIBRARY)).unwrap();
        assert_eq!(check(checker, &all, &[], true), [module_of(MODEL), None, None]);
        assert!(fs::symlink_metadata(root.join(LIBRARY)).unwrap().is_dir() && root.join(UPPER).is_dir());
        fs::remove_dir_all(root.join(UPPER)).unwrap();
        fs::write(root.join(UPPER), "").unwrap();
        assert_eq!(check(checker, &all, &[], true), [module_of(MODEL), module_of(LIBRARY), None]);
        assert_eq!(check(checker, &all, &[], true), all.map(module_of));
    }

    #[test]
    fn a_module_under_the_cid_of_another_layer_is_not_used() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        // Two libraries on one model, so that each could stand for the other.
        check(checker, &[MODEL, LIBRARY], &[], true);
        check(checker, &[MODEL, UPPER], &[], true);
        let root = layers(checker);
        let swap = |a: &Path, b: &Path| {
            fs::rename(a, root.join("aside")).unwrap();
            fs::rename(b, a).unwrap();
            fs::rename(root.join("aside"), b).unwrap();
        };
        // Whole folders, with their records.
        swap(&root.join(LIBRARY), &root.join(UPPER));
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], false), [module_of(MODEL), None]);
        assert_eq!(check(checker, &[MODEL, UPPER], &[], false), [module_of(MODEL), None]);
        // Only the modules.
        swap(&root.join(LIBRARY), &root.join(UPPER));
        swap(&root.join(LIBRARY).join(MODULE), &root.join(UPPER).join(MODULE));
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], true), [module_of(MODEL), None]);
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], true), [module_of(MODEL), module_of(LIBRARY)]);
        assert_eq!(check(checker, &[MODEL, UPPER], &[], true), [module_of(MODEL), None]);
        // The model and a library.
        swap(&root.join(MODEL), &root.join(LIBRARY));
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], true), [None, None]);
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], true), [module_of(MODEL), module_of(LIBRARY)]);
    }

    #[test]
    fn nothing_is_kept_without_a_private_folder() {
        let work = TempDir::new().unwrap();
        // What a check gets, and whether the user reads that a folder of the cache is why every check is slow.
        let replayed = |checker: Option<&Path>, all: &[&str]| {
            let mut log = Log::quiet();
            let staged = stage(checker, &cids(all), work.path(), &mut log, Limit::seconds(5));
            assert!(staged.builds.is_empty() && staged.kept == 0 && fs::read_dir(work.path()).unwrap().count() == 0);
            assert!(staged.sources.iter().all(|source| source.keep().is_empty()));
            let sources = staged.sources.clone();
            staged.keep();
            let Log::Kept(said) = log else { panic!() };
            (sources, String::from_utf8_lossy(&said).contains("is not a directory that only you can use"))
        };
        let texts = |count| (vec![Source::Replay(None); count], false);
        // The cache is off, or its folder was refused, which the user has read then.
        assert_eq!(replayed(None, &[MODEL, LIBRARY]), texts(2));
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        check(checker, &[MODEL, LIBRARY], &[], true);
        let root = layers(checker);
        // The folder of the layers is open to others, is a link or is a file.
        fs::set_permissions(&root, fs::Permissions::from_mode(0o710)).unwrap();
        assert_eq!(replayed(Some(checker), &[MODEL, LIBRARY]), (texts(2).0, true));
        fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(check(checker, &[MODEL, LIBRARY], &[], true), [module_of(MODEL), module_of(LIBRARY)]);
        fs::rename(&root, checker.join("away")).unwrap();
        symlink(checker.join("away"), &root).unwrap();
        assert_eq!(replayed(Some(checker), &[MODEL]), (texts(1).0, true));
        fs::remove_file(&root).unwrap();
        fs::write(&root, "").unwrap();
        assert_eq!(replayed(Some(checker), &[MODEL]), (texts(1).0, true));
        fs::remove_file(&root).unwrap();
        // Only a CID is the name of a folder and of a module.
        for bad in ["", "..", "a/b", "Verify", &MODEL[..58], &MODEL.to_uppercase(), &format!("{MODEL}/..")] {
            assert_eq!(replayed(Some(checker), &[MODEL, bad]), texts(2), "{bad}");
        }
        assert_eq!(replayed(Some(checker), &[]), texts(0));
        assert!(!sys::present(&root));
    }

    #[test]
    fn an_interrupted_check_leaves_nothing_that_is_used() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        // The process ended while Lean wrote the module, so nobody removed its folder.
        let work = TempDir::new().unwrap();
        let staged = stage(Some(checker), &cids(&[MODEL]), work.path(), &mut Log::quiet(), Limit::seconds(5));
        let Source::Replay(Some((_, file))) = &staged.sources[0] else { panic!("{:?}", staged.sources) };
        fs::write(file, "half a module").unwrap();
        let left = file.parent().unwrap().to_path_buf();
        for build in staged.builds {
            std::mem::forget(build.folder);
        }
        assert!(left.is_dir() && names(checker).len() == 1 && names(checker)[0].starts_with(&format!("{MODEL}.tmp")));
        // The next check replays the layer and removes what was left.
        assert_eq!(check(checker, &[MODEL], &[], true), [None]);
        assert!(!sys::present(&left));
        assert_eq!(names(checker), [MODEL]);
        assert_eq!(check(checker, &[MODEL], &[], true), [module_of(MODEL)]);
    }

    #[test]
    fn a_check_waits_for_another_one_that_replays_its_layer() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        let (first, second) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let all = cids(&[MODEL, LIBRARY]);
        let stage = |all: &[String], work: &TempDir, seconds| {
            stage(Some(checker), all, work.path(), &mut Log::quiet(), Limit::seconds(seconds))
        };
        let staged = stage(&all, &first, 5);
        for source in &staged.sources {
            let Source::Replay(Some((_, file))) = source else { panic!("{source:?}") };
            fs::write(file, "module").unwrap();
        }
        staged.keep();
        let found = stage(&all, &second, 0);
        assert!(found.builds.is_empty() && found.sources.iter().all(|source| matches!(source, Source::Kept(_))));
        // Another library on a model that is kept waits for nobody.
        let upper = cids(&[MODEL, UPPER]);
        let other = stage(&upper, &first, 0);
        assert_eq!((other.builds.len(), &other.sources[0]), (1, &Source::Kept(module(MODEL))));
        // A check that waited gets the module of the check that it waited for, and replays nothing.
        let third = TempDir::new().unwrap();
        let waited = std::thread::scope(|scope| {
            let waiting = scope.spawn(|| stage(&upper, &third, 5));
            std::thread::sleep(Duration::from_millis(200));
            let Source::Replay(Some((_, file))) = &other.sources[1] else { panic!("{:?}", other.sources) };
            fs::write(file, "module").unwrap();
            other.keep();
            waiting.join().unwrap()
        });
        assert!(waited.builds.is_empty() && waited.sources == [MODEL, UPPER].map(|cid| Source::Kept(module(cid))));
    }

    #[test]
    fn no_check_waits_until_its_time_is_over() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        let (first, second) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let all = cids(&[MODEL, LIBRARY]);
        let stage = |work: &TempDir, seconds| {
            let started = Instant::now();
            let staged = stage(Some(checker), &all, work.path(), &mut Log::quiet(), Limit::seconds(seconds));
            (staged, started.elapsed())
        };
        let beside = |staged: &Staged| {
            staged.builds.is_empty()
                && staged.kept == 0
                && staged.sources == [Source::Replay(None), Source::Replay(None)]
        };
        // A check replays both layers and takes long. Another one waits a third of its three seconds. Then it
        // replays the texts beside the first and keeps nothing, with two seconds left. One without time waits
        // for nothing, and that is no error either.
        let (slow, _) = stage(&first, 5);
        assert_eq!(slow.builds.len(), 2);
        let (waited, time) = stage(&second, 3);
        assert!(beside(&waited) && Duration::from_millis(900) <= time && time < Duration::from_secs(2), "{time:?}");
        let (late, time) = stage(&second, 0);
        assert!(beside(&late) && time < Duration::from_millis(500), "{time:?}");
        assert_eq!(fs::read_dir(second.path()).unwrap().count(), 0);
        // The wait of a wallet, and of a tool that has no limit.
        let seconds = |limit| patience(limit).as_secs_f64().round() as u64;
        assert_eq!([240, 30, 0].map(|all| seconds(Limit::seconds(all))), [80, 10, 0]);
        assert_eq!(seconds(Limit::none()), 80);
        // The slow check has its answer, and Lean wrote no module of the model: its text leaves out a name
        // that the kernel adds. The next check finds the lock free and replays again. A third one does not wait
        // for it: there was nothing to wait for last time.
        slow.keep();
        assert_eq!((names(checker), unkept_layers(checker)), (vec![], cids(&[MODEL])));
        let (next, _) = stage(&first, 5);
        assert_eq!(next.builds.len(), 2);
        let (third, time) = stage(&second, 30);
        assert!(beside(&third) && time < Duration::from_millis(500), "{time:?}");
    }

    #[test]
    fn a_check_waits_once_for_all_its_layers() {
        let checker = TempDir::new().unwrap();
        let checker = checker.path();
        let (first, second) = (TempDir::new().unwrap(), TempDir::new().unwrap());
        let stage = |all: &[&str], work: &TempDir, seconds| {
            stage(Some(checker), &cids(all), work.path(), &mut Log::quiet(), Limit::seconds(seconds))
        };
        // One check replays the model, and another one a library on it, which is long in the making.
        let model = stage(&[MODEL], &first, 5);
        let lock = layers(checker).join(format!("{LIBRARY}.lock"));
        let library = modules::lock_within(&lock, Duration::ZERO).unwrap().unwrap();
        // A third check has six seconds, so two of them to wait. It has the module of the model after a second
        // and a half. That leaves half a second for the library, and not a third of what the check has then.
        let started = Instant::now();
        let waited = std::thread::scope(|scope| {
            let waiting = scope.spawn(|| stage(&[MODEL, LIBRARY], &second, 6));
            std::thread::sleep(Duration::from_millis(1500));
            let Source::Replay(Some((_, file))) = &model.sources[0] else { panic!("{:?}", model.sources) };
            fs::write(file, "module").unwrap();
            model.keep();
            waiting.join().unwrap()
        });
        let time = started.elapsed();
        assert_eq!(waited.sources, [Source::Kept(module(MODEL)), Source::Replay(None)]);
        assert!(Duration::from_millis(1900) <= time && time < Duration::from_millis(2500), "{time:?}");
        drop(library);
    }
}
