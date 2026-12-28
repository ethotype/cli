//! Blocks from a folder that the user names, read by the real program on a machine without a network.
use ethotype::{
    content::{Codec, cid},
    error::Result,
    identity,
    models::{Rule, Text},
    property_dag,
    sys::TempDir,
};
use std::{
    fs,
    os::unix::fs::{DirBuilderExt, symlink},
    path::Path,
    process::Command,
    sync::Arc,
    time::{Duration, Instant},
};

const TERM: &str = "ethotype-rule-v1\nc ByteArray\nc Bool\na 0 1\nc Known\nl 0 3\n";
/// Definitions of a model, which nobody checks here.
const TEXT: &[u8] = b"{\"in\":1}\n";
/// Nobody listens there, so a gateway with this address refuses at once.
const NOBODY: &str = "https://127.0.0.1:1";

/// Write every block of a rule on a model with one part into the folder, each as a file named by its CID. Returns the
/// property CID.
fn publish(folder: &Path) -> String {
    let rule = Rule::new(TERM, Arc::new(Text::cut(TEXT).unwrap()));
    let put = |data: &[u8], codec: Codec| -> Result<String> {
        let key = cid(data, codec);
        fs::write(folder.join(&key), data).unwrap();
        Ok(key)
    };
    property_dag::publish_models(&put, &[&**rule.model()]).unwrap();
    put(&rule, Codec::Raw).unwrap();
    put(&identity::predicate(&rule).unwrap(), Codec::Dag).unwrap()
}

/// The status, stdout and stderr of `ethotype fetch --definitions`, which reads the blocks of the rule and starts
/// no Lean. The user has this home and these settings, and no others.
fn definitions(home: &Path, prop: &str, settings: &[(&str, &str)]) -> (Option<i32>, Vec<u8>, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_ethotype"));
    command.args(["fetch", "--definitions", prop]).current_dir(home).env_clear();
    command.env("HOME", home).env("PATH", "/usr/bin:/bin").envs(settings.iter().copied());
    let started = Instant::now();
    let done = command.output().unwrap();
    // No answer here waits for a network.
    assert!(started.elapsed() < Duration::from_secs(20), "{:?}", started.elapsed());
    (done.status.code(), done.stdout, String::from_utf8_lossy(&done.stderr).into_owned())
}

#[test]
fn a_rule_is_read_from_a_folder_of_blocks() {
    let home = TempDir::new().unwrap();
    let folder = home.path().join("blocks");
    fs::create_dir(&folder).unwrap();
    let prop = publish(&folder);
    let table = cid(TERM.as_bytes(), Codec::Raw);
    let blocks = folder.to_str().unwrap();
    let offline = [("ETHOTYPE_BLOCKS", blocks), ("ETHOTYPE_GATEWAYS", "none")];
    let cache = home.path().join(".cache/ethotype/blocks");

    // All blocks come from the folder. No gateway is asked for any of them, and none is copied into the cache.
    assert_eq!(fs::read_dir(&folder).unwrap().count(), 4);
    let (status, out, err) = definitions(home.path(), &prop, &offline);
    assert_eq!((status, out == TEXT, &err[..]), (Some(0), true, ""));
    assert!(!cache.exists());
    // A relative name of the folder, and a folder of links to the blocks.
    assert_eq!(definitions(home.path(), &prop, &[("ETHOTYPE_BLOCKS", "blocks"), offline[1]]).0, Some(0));
    let links = home.path().join("links");
    fs::create_dir(&links).unwrap();
    for entry in fs::read_dir(&folder).unwrap() {
        let entry = entry.unwrap();
        symlink(entry.path(), links.join(entry.file_name())).unwrap();
    }
    let linked = [("ETHOTYPE_BLOCKS", links.to_str().unwrap()), offline[1]];
    assert_eq!(definitions(home.path(), &prop, &linked).0, Some(0));

    // Without a gateway, a block that the folder lacks ends the command at once, and so do other bytes under
    // the name of a block. The folder is read like a gateway: nothing in it is believed.
    let aside = home.path().join("aside");
    fs::rename(folder.join(&table), &aside).unwrap();
    let nobody = "ETHOTYPE_GATEWAYS is none, so no gateway was asked.\n";
    let absent = "The folder in ETHOTYPE_BLOCKS has no such block.";
    let missing = format!("ERROR Could not retrieve {table}. {absent} {nobody}");
    let (status, out, err) = definitions(home.path(), &prop, &offline);
    assert_eq!((status, out.is_empty(), &err[..]), (Some(2), true, &missing[..]));
    let mut changed = fs::read(&aside).unwrap();
    *changed.last_mut().unwrap() ^= 1;
    fs::write(folder.join(&table), &changed).unwrap();
    // The message names the file, because there is one.
    let file = folder.join(&table);
    let wrong = format!("{} is not this block: its bytes do not match the CID.", file.display());
    let (status, out, err) = definitions(home.path(), &prop, &offline);
    let expected = format!("ERROR Could not retrieve {table}. {wrong} {nobody}");
    assert_eq!((status, out.is_empty(), err), (Some(2), true, expected));

    // With gateways, they are asked for what the folder lacks, and only for that.
    let (status, _, err) = definitions(home.path(), &prop, &[offline[0], ("ETHOTYPE_GATEWAYS", NOBODY)]);
    assert_eq!(status, Some(2));
    assert!(err.starts_with(&format!("ERROR Could not retrieve {table}. 127.0.0.1:1 (")), "{err}");
    assert!(err.ends_with(&format!("{wrong}\n")), "{err}");
    assert!(!cache.exists());

    // The cache of the home is read after the folder, also when no gateway may be asked.
    fs::DirBuilder::new().recursive(true).mode(0o700).create(&cache).unwrap();
    fs::rename(&aside, cache.join(&table)).unwrap();
    let (status, out, err) = definitions(home.path(), &prop, &offline);
    assert_eq!((status, out == TEXT, &err[..]), (Some(0), true, ""));
    // The block in the folder is still the changed one, and the cache alone has no other block of the rule.
    let (status, _, err) = definitions(home.path(), &prop, &[offline[1]]);
    assert_eq!(status, Some(2));
    assert!(
        err.ends_with(". ETHOTYPE_GATEWAYS is none, so no gateway was asked.\n") && !err.contains("BLOCKS"),
        "{err}"
    );

    // A setting that names no folder is an error. It never sends the question to a gateway instead.
    for wrong in [&format!("{blocks}/{prop}")[..], "absent", ""] {
        for gateways in ["none", NOBODY] {
            let settings = [("ETHOTYPE_BLOCKS", wrong), ("ETHOTYPE_GATEWAYS", gateways)];
            let (status, out, err) = definitions(home.path(), &prop, &settings);
            assert_eq!((status, out.is_empty()), (Some(2), true));
            assert!(err.starts_with("ERROR ETHOTYPE_BLOCKS must name a folder of blocks"), "{wrong}: {err}");
        }
    }
    // Only the one word asks no gateway.
    let (status, _, err) = definitions(home.path(), &prop, &[offline[0], ("ETHOTYPE_GATEWAYS", "")]);
    assert_eq!(status, Some(2));
    assert!(err.contains("Use comma-separated HTTPS origins in ETHOTYPE_GATEWAYS"), "{err}");
}
