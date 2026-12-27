//! The compiled Lean modules of the checker, in a new private folder for each run.
//!
//! Compiling them takes seconds, so they are cached. The key covers the sources and the pinned toolchain, and every
//! version of Ethotype with the same files shares the result. No user sources, statements or verdicts enter the cache.
//! The folder of a key also holds the layers that this checker has replayed, see `layers`.
use super::{Limit, Log, compiler};
use crate::{
    content::{hex, sha256},
    error::{Error, Kind, Result},
    invalid, lean_source, need,
    sys::{self, Limits, TempDir},
};
use std::{
    fs::{self, File},
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    sync::Mutex,
    thread,
    time::{Duration, Instant},
};

/// Lean modules of this program, in the order in which they import each other.
type Sources = &'static [(&'static str, &'static [u8])];

/// The checker.
const SOURCES: Sources = &[
    ("PccLimits", lean_source!("PccLimits.lean")),
    ("PccCodec", lean_source!("PccCodec.lean")),
    ("Predicate", lean_source!("Predicate.lean")),
    ("PccModel", lean_source!("PccModel.lean")),
    ("PccPrepare", lean_source!("PccPrepare.lean")),
    ("Verify", lean_source!("Verify.lean")),
];

/// What the commands of an author have beside it. They import the author's modules, and the checker never does.
const TOOLS: Sources = &[
    ("PccPack", lean_source!("PccPack.lean")),
    ("PccExport", lean_source!("PccExport.lean")),
    ("PccText", lean_source!("PccText.lean")),
    ("PccStated", lean_source!("PccStated.lean")),
];

/// Whether this is a module of the checker.
pub fn ours(module: &str) -> bool {
    SOURCES.iter().any(|(name, _)| *name == module)
}

/// The name of the folder for these sources, which import those below.
fn key_of(title: &str, sources: &[Sources]) -> String {
    let mut data = title.as_bytes().to_vec();
    data.extend(sha256(lean_source!("lean-toolchain")));
    for (_, source) in sources.iter().copied().flatten() {
        data.extend(sha256(source));
    }
    hex(&sha256(&data))
}

/// The key of the checker, with its limits. What it said about the same blocks holds under the same key.
pub fn checker_key() -> String {
    key()
}

fn key() -> String {
    key_of("ethotype-local-modules-v1", &[SOURCES])
}

/// The key of the tools. What they made from the same files is the same under the same key.
pub fn tools_key() -> String {
    key_of("ethotype-author-tools-v1", &[SOURCES, TOOLS])
}

fn olean(folder: &Path, name: &str) -> PathBuf {
    folder.join(format!("{name}.olean"))
}

/// Lean names a module after its path below the working directory. So the path of the sources does not matter,
/// as long as Lean runs in their folder.
pub(super) fn compile(source: &Path, out: &Path, log: &mut Log, limit: Limit) -> Result<bool> {
    compile_with(source, out, &[], &[], log, limit)
}

/// The same with options of Lean for this file, each as `name=value`, and with more folders to import from.
pub(super) fn compile_with(
    source: &Path,
    out: &Path,
    more: &[&Path],
    options: &[&str],
    log: &mut Log,
    limit: Limit,
) -> Result<bool> {
    let folder = source.parent().ok_or_else(|| invalid!("Expected a Lean file"))?;
    let name = source.file_stem().unwrap_or_default().to_string_lossy();
    let mut command = compiler(&[&[out], more].concat())?;
    for option in options {
        command.arg("-D").arg(option);
    }
    command.current_dir(folder).arg("-o").arg(olean(out, &name)).arg(source);
    Ok(log.run(&mut command, limit, Limits::default(), false)?.0.success())
}

fn compile_into(sources: Sources, out: &Path, more: &[&Path], log: &mut Log, limit: Limit) -> Result {
    let folder = TempDir::new()?;
    for (name, data) in sources {
        let source = folder.path().join(format!("{name}.lean"));
        sys::create_new(&source, data)?;
        let done = compile_with(&source, out, more, &[], log, limit)?;
        need!(done, "Could not prepare Lean modules. Lean did not compile {name}.lean");
    }
    Ok(())
}

/// Say it once, however many proofs a command checks.
pub(super) fn refuse(reason: &str, log: &mut Log) {
    static SAID: Mutex<Vec<String>> = Mutex::new(vec![]);
    if matches!(log, Log::Live) {
        let mut said = SAID.lock().unwrap_or_else(|broken| broken.into_inner());
        if said.iter().any(|known| known == reason) {
            return;
        }
        said.push(reason.to_string());
    }
    log.say(&format!("The compiled checker is not cached, which slows down every check. {reason}"));
}

/// The cache, unless someone else could change it. None if the user switched it off.
fn folder(home: &Path) -> Result<PathBuf> {
    let base = home.join(".cache");
    let root = base.join("ethotype-lean");
    for (path, open) in [(home, 0o022), (&base, 0o022), (&root, 0o077)] {
        if path != home && !sys::present(path) {
            // Another process may be faster.
            let _ = fs::DirBuilder::new().mode(0o700).create(path);
        }
        let info = fs::symlink_metadata(path).map_err(|err| Error::file(path, err))?;
        let path = path.display();
        need!(info.is_dir(), "{path} is not a plain directory.");
        need!(info.uid() == sys::uid(), "{path} belongs to another user.");
        need!(info.mode() & open == 0, "{path} is open to other users (mode {:o}).", info.mode() & 0o777);
    }
    Ok(root)
}

fn cache(log: &mut Log) -> Option<PathBuf> {
    if sys::setting("NO_CACHE").as_deref() == Some("1") {
        return None;
    }
    sys::home().and_then(|home| folder(&home)).map_err(|err| refuse(&err.text, log)).ok()
}

/// Tell the user why the cache cannot be used. Most commands hide the output of Lean.
pub fn private_cache() {
    cache(&mut Log::Live);
}

/// A concurrent first run waits for the same compilation.
fn lock(cache: &Path, limit: Limit) -> Result<File> {
    lock_within(&cache.join(".lock"), limit.left())?.ok_or_else(|| limit.passed())
}

/// Wait so long at most for a lock on this file, which lasts until the result is dropped or the process ends.
/// None if somebody else holds the lock at the end of that time.
pub fn lock_within(path: &Path, wait: Duration) -> Result<Option<File>> {
    let file = File::options().append(true).create(true).open(path).map_err(|err| Error::file(path, err))?;
    let end = Instant::now() + wait;
    loop {
        match file.try_lock() {
            Ok(()) => return Ok(Some(file)),
            Err(fs::TryLockError::Error(err)) => return Err(Error::file(path, err)),
            Err(fs::TryLockError::WouldBlock) if Instant::now() >= end => return Ok(None),
            Err(fs::TryLockError::WouldBlock) => thread::sleep(Duration::from_millis(20)),
        }
    }
}

/// Whether this is a plain directory of this user that nobody else can read or change.
pub(super) fn private(folder: &Path) -> bool {
    fs::symlink_metadata(folder).is_ok_and(|info| info.is_dir() && info.uid() == sys::uid() && info.mode() & 0o077 == 0)
}

/// Read the modules from the cache. build fills a new folder. An error of kind Os means that the cache is unusable.
/// Returns the folder of these modules too.
fn load(
    cache: &Path,
    key: &str,
    sources: Sources,
    limit: Limit,
    build: impl FnOnce(&Path) -> Result,
) -> Result<(PathBuf, Vec<Vec<u8>>)> {
    let wrong = |text: &str| Error::new(Kind::Os, text);
    let _lock = lock(cache, limit)?;
    let folder = cache.join(key);
    if !folder.exists() {
        // No partial folder becomes visible, even if a compiler process is interrupted.
        let built = TempDir::within(cache, "tmp")?;
        build(built.path())?;
        let sums = sources
            .iter()
            .map(|(name, _)| Ok(hex(&sha256(&fs::read(olean(built.path(), name))?))))
            .collect::<Result<Vec<_>>>()?;
        sys::create_new(&built.path().join("digests"), sums.join("\n").as_bytes())?;
        fs::rename(built.path(), &folder)?;
    }
    // A folder that is not there is an error of its own.
    fs::symlink_metadata(&folder)?;
    if !private(&folder) {
        return Err(wrong("Untrusted cache directory"));
    }
    let sums = folder.join("digests");
    let sums = fs::read_to_string(&sums).map_err(|err| Error::file(&sums, err))?;
    let sums: Vec<&str> = sums.lines().collect();
    if sums.len() != sources.len() {
        return Err(wrong("Incomplete Lean module cache"));
    }
    let modules = sources.iter().zip(sums).map(|((name, _), sum)| {
        let path = olean(&folder, name);
        if !sys::regular(&path) {
            return Err(wrong("Invalid module file"));
        }
        let data = fs::read(&path).map_err(|err| Error::file(&path, err))?;
        if hex(&sha256(&data)) == sum { Ok(data) } else { Err(wrong("Damaged module file")) }
    });
    Ok((folder.clone(), modules.collect::<Result<_>>()?))
}

/// Put the compiled modules into work. Returns the folder of this checker in the cache, if the modules came from
/// there: a private folder with nothing in it that another Lean or another source of the checker has written.
pub fn stage(work: &Path, log: &mut Log, limit: Limit) -> Result<Option<PathBuf>> {
    stage_set("the checker", SOURCES, &key(), work, log, limit)
}

/// Put the tools of an author beside the checker, which `stage` has put there.
pub fn stage_tools(work: &Path, log: &mut Log, limit: Limit) -> Result {
    stage_set("the tools for authors", TOOLS, &tools_key(), work, log, limit).map(drop)
}

fn stage_set(
    title: &str,
    sources: Sources,
    key: &str,
    work: &Path,
    log: &mut Log,
    limit: Limit,
) -> Result<Option<PathBuf>> {
    let Some(cache) = cache(log) else { return compile_into(sources, work, &[], log, limit).map(|()| None) };
    let loaded = load(&cache, key, sources, limit, |built| {
        log.say(&format!("Compiling {title} for first use…"));
        compile_into(sources, built, &[work], log, limit)
    });
    match loaded {
        Ok((folder, modules)) => {
            let copy = |((name, _), data): (&(&str, &[u8]), Vec<u8>)| sys::create_new(&olean(work, name), &data);
            sources.iter().zip(modules).try_for_each(copy).map(|()| Some(folder))
        }
        // A missing or unreadable cache must never prevent offline use.
        Err(err) if err.kind == Kind::Os => {
            refuse(&err.text, log);
            compile_into(sources, work, &[], log, limit).map(|()| None)
        }
        Err(err) => Err(err),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};

    fn mode(path: &Path, mode: u32) {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    }

    fn build(out: &Path) -> Result {
        SOURCES.iter().try_for_each(|(name, _)| sys::create_new(&olean(out, name), name.as_bytes()))
    }

    #[test]
    fn one_key_for_these_sources() {
        // Worked out apart from this program, with sha256sum. It changes with every change to a Lean source, so
        // that a cache from another version is never used.
        assert_eq!(key(), "16c9b2adf29178f06050260e74568a997d0b0cddbd252cef0fad6a43cf4dcd44");
    }

    #[test]
    fn only_a_private_folder_is_used() {
        let home = TempDir::new().unwrap();
        let home = home.path();
        let root = folder(home).unwrap();
        assert_eq!(root, home.join(".cache/ethotype-lean"));
        assert_eq!(fs::metadata(&root).unwrap().mode() & 0o777, 0o700);
        for (path, open) in [(home, 0o720), (&home.join(".cache"), 0o702), (&root, 0o710), (&root, 0o704)] {
            mode(path, open);
            assert!(folder(home).unwrap_err().text.contains(&format!("is open to other users (mode {open:o}).")));
            mode(path, 0o700);
        }
        mode(&home.join(".cache"), 0o755);
        assert!(folder(home).is_ok());
        fs::rename(&root, home.join("away")).unwrap();
        symlink(home.join("away"), &root).unwrap();
        assert!(folder(home).unwrap_err().text.ends_with("is not a plain directory."));
        fs::remove_file(&root).unwrap();
        fs::write(&root, "").unwrap();
        assert!(folder(home).is_err());
    }

    #[test]
    fn damage_is_never_used() {
        let cache = TempDir::new().unwrap();
        let cache = cache.path();
        let read = |build: fn(&Path) -> Result| load(cache, &key(), SOURCES, Limit::seconds(5), build);
        let never = |_: &Path| -> Result { panic!("built twice") };
        assert!(read(|_| Err(invalid!("does not compile"))).is_err());
        assert_eq!(fs::read_dir(cache).unwrap().count(), 1, "only the lock");
        assert_eq!(read(build).unwrap().1[5], b"Verify");
        let folder = cache.join(key());
        let names: Vec<_> = SOURCES.iter().map(|(name, _)| name.as_bytes().to_vec()).collect();
        assert_eq!(read(never).unwrap(), (folder.clone(), names));
        assert_eq!(fs::read_to_string(folder.join("digests")).unwrap().len(), 6 * 65 - 1);
        let module = folder.join("Verify.olean");
        let expect = |text: &str| {
            let err = read(never).unwrap_err();
            assert_eq!((err.kind, err.text.contains(text)), (Kind::Os, true), "{err}");
        };
        fs::write(&module, "verify").unwrap();
        expect("Damaged module file");
        fs::remove_file(&module).unwrap();
        expect("Invalid module file");
        symlink("PccLimits.olean", &module).unwrap();
        expect("Invalid module file");
        fs::write(folder.join("digests"), "0").unwrap();
        expect("Incomplete Lean module cache");
        mode(&folder, 0o750);
        expect("Untrusted cache directory");
        fs::remove_dir_all(&folder).unwrap();
        symlink("elsewhere", &folder).unwrap();
        assert_eq!(read(build).unwrap_err().kind, Kind::Os);
    }

    #[test]
    fn a_first_run_waits_for_another_one() {
        let cache = TempDir::new().unwrap();
        let held = lock(cache.path(), Limit::seconds(1)).unwrap();
        assert_eq!(load(cache.path(), &key(), SOURCES, Limit::seconds(0), build).unwrap_err().kind, Kind::Timeout);
        drop(held);
        assert!(load(cache.path(), &key(), SOURCES, Limit::seconds(0), build).is_ok());
    }
}
