//! Read verified blocks via HTTPS. Use a Kubo node only when the user has configured one.
use crate::{
    cache,
    content::{Codec, cid, hex, unhex, valid},
    error::{Error, Kind, Result},
    gateway, http,
    identity::link,
    invalid, json, limits, need, sys,
};
use ring::rand::{SecureRandom, SystemRandom};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

const MAX_INDEXES: usize = 32;

/// Runs Kubo with these arguments and this input, for at most this many seconds.
type Kubo<'a> = &'a dyn Fn(&[&str], &[u8], u64) -> Result<Vec<u8>>;

fn kubo(args: &[&str], data: &[u8], timeout: u64) -> Result<Vec<u8>> {
    let program = sys::which("ipfs")
        .ok_or_else(|| invalid!("IPFS_PATH is set, but the ipfs command from Kubo is not installed."))?;
    let mut command = Command::new(program);
    command.arg(format!("--timeout={timeout}s")).args(args);
    let limit = Duration::from_secs(timeout + 2);
    let output = sys::run(&mut command, data, limit, sys::Limits::default()).map_err(|err| match err.kind {
        Kind::Timeout => invalid!("Kubo unavailable: no answer within {} seconds", limit.as_secs()),
        _ => invalid!("Kubo unavailable: {err}"),
    })?;
    if output.status.success() {
        return Ok(output.stdout);
    }
    let text = String::from_utf8_lossy(&output.stderr);
    need!(
        !text.contains("no IPFS repo found"),
        "There is no IPFS repository at IPFS_PATH. For a new node, run ipfs init and then ipfs daemon."
    );
    need!(!text.trim().is_empty(), "Kubo failed");
    Err(invalid!("{}", http::escaped(text.trim(), 300)))
}

/// The answer to a short question.
fn text(kubo: Kubo, args: &[&str], data: &[u8], timeout: u64) -> Result<String> {
    let answer = String::from_utf8(kubo(args, data, timeout)?).ok().filter(|text| text.is_ascii());
    Ok(answer.ok_or_else(|| invalid!("Unexpected answer from Kubo"))?.trim().into())
}

/// Errors of this module tell the resolver to try again or to use another way.
fn ours(err: Error) -> Error {
    Error::new(Kind::Ipfs, err.text)
}

/// Only these settings select a node. A selected one must never leak misses to public gateways.
pub fn use_kubo() -> bool {
    std::env::var_os("IPFS_PATH").is_some_and(|path| !path.is_empty())
        || std::env::var_os("LIBP2P_FORCE_PNET").is_some_and(|value| value == "1")
}

/// Fail before compiling a proof or creating a key. An ipfs program on this machine is no consent to use it.
pub fn require_publisher() -> Result {
    publisher(use_kubo(), &kubo).map_err(ours)
}

fn publisher(chosen: bool, kubo: Kubo) -> Result {
    need!(
        chosen,
        "Publishing uses your own IPFS node, and none is configured. Start your node with ipfs daemon \
         and set IPFS_PATH to its repository, for example export IPFS_PATH=\"$HOME/.ipfs\". \
         To share a proof as a file instead, use ethotype prove."
    );
    kubo(&["swarm", "addrs", "local"], b"", 12)
        .map_err(|err| invalid!("The IPFS node in IPFS_PATH does not answer. Start it with ipfs daemon. {err}"))?;
    Ok(())
}

/// Pin one block. Returns its CID.
pub fn put(data: &[u8], codec: Codec) -> Result<String> {
    put_with(data, codec, &kubo).map_err(ours)
}

fn put_with(data: &[u8], codec: Codec, kubo: Kubo) -> Result<String> {
    need!(data.len() <= limits::BLOCK, "Block exceeds 1 MiB");
    let format = format!("--cid-codec={}", codec.name());
    let key = text(kubo, &["block", "put", "--pin", &format, "--mhtype=sha2-256"], data, 12)?;
    need!(key == cid(data, codec), "Kubo returned an unexpected CID");
    Ok(key)
}

/// Read one raw or DAG-CBOR block and check it against its CID.
pub fn get(key: &str, limit: usize) -> Result<Vec<u8>> {
    let gateway = |codec, limit| gateway::read(key, Some(codec), limit);
    let folder = |codec, limit| gateway::given(key, codec, limit);
    get_with(key, limit, &folder, if use_kubo() { None } else { Some(&gateway) }, &kubo).map_err(ours)
}

/// Asks the folder of ETHOTYPE_BLOCKS and then the public gateways for one block of this codec and size.
type Gateway<'a> = &'a dyn Fn(Codec, usize) -> Result<Vec<u8>>;
/// Looks for such a block in that folder alone.
type Folder<'a> = &'a dyn Fn(Codec, usize) -> Result<Option<Vec<u8>>>;

fn get_with(key: &str, limit: usize, folder: Folder, gateway: Option<Gateway>, kubo: Kubo) -> Result<Vec<u8>> {
    let codec = if valid(key, Codec::Dag) { Codec::Dag } else { Codec::Raw };
    need!(valid(key, codec), "Expected a raw or DAG-CBOR CIDv1 with a SHA-256 digest");
    let limit = limit.min(limits::BLOCK);
    if let Some(gateway) = gateway {
        return gateway(codec, limit);
    }
    // A node is asked after the folder too.
    if let Some(data) = folder(codec, limit)? {
        return Ok(data);
    }
    // Read a single Bitswap block. Never traverse a tree that a caller supplies.
    let data = kubo(&["block", "get", key], b"", 75)?;
    need!(data.len() <= limit && cid(&data, codec) == key, "Oversized block or content does not match CID");
    Ok(data)
}

/// The key of a rule and a runtime in every index.
pub fn marker(property_cid: &str, runtime_sha256: &str) -> Result<String> {
    let digest = unhex(runtime_sha256.as_bytes()).filter(|digest| digest.len() == 32 && hex(digest) == runtime_sha256);
    let digest = digest.filter(|_| valid(property_cid, Codec::Dag)).ok_or_else(|| invalid!("Invalid discovery key"))?;
    Ok(cid(&[b"pcc\0", property_cid.as_bytes(), &digest].concat(), Codec::Raw))
}

fn is_name(value: &str) -> bool {
    value
        .strip_prefix("k51")
        .is_some_and(|rest| rest.len() == 59 && rest.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit()))
}

pub fn is_index(value: &str) -> bool {
    valid(value, Codec::Dag) || is_name(value)
}

/// A proof as an index lists it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listed {
    pub property: String,
    /// The SHA-256 of the contract.
    pub digest: String,
    pub proof: String,
}

/// The CIDs of proofs by their markers.
type Entries = BTreeMap<String, String>;

fn marked(proofs: &[Listed]) -> Result<Entries> {
    let mut entries = Entries::new();
    for Listed { property, digest, proof } in proofs {
        need!(valid(proof, Codec::Raw), "Invalid proof CID");
        entries.insert(marker(property, digest)?, proof.clone());
    }
    Ok(entries)
}

/// The block of an index of these proofs.
pub fn index(proofs: &[Listed]) -> Result<Vec<u8>> {
    encoded(&marked(proofs)?)
}

/// Canonical DAG-CBOR, where a shorter key comes first. `gateway::records` reads it. Direct links let a mirror keep the
/// index and its proofs with one pin.
fn encoded(entries: &Entries) -> Result<Vec<u8>> {
    need!(entries.len() <= limits::ENTRIES, "Proof index is full. Start another with ethotype init --index");
    // The format is an entry of the map too.
    let count = entries.len() + 1;
    let mut out = match count {
        ..24 => vec![0xa0 + count as u8],
        24..256 => vec![0xb8, count as u8],
        _ => vec![0xb9, (count >> 8) as u8, count as u8],
    };
    out.extend(b"\x66format\x6cpcc-index-v1");
    for (key, proof) in entries {
        out.extend([&b"\x78\x3b"[..], key.as_bytes(), &link(proof)].concat());
    }
    Ok(out)
}

fn snapshot(entries: &Entries, kubo: Kubo) -> Result<String> {
    put_with(&encoded(entries)?, Codec::Dag, kubo)
}

fn publish(label: &str, root: &str, kubo: Kubo) -> Result {
    kubo(&["name", "publish", &format!("--key={label}"), "--ttl=1m", &format!("/ipfs/{root}")], b"", 120)?;
    Ok(())
}

/// Create a new secondary IPNS name. Never publish under the node identity.
pub fn init_index() -> Result<String> {
    require_publisher()?;
    new_index(&kubo).map_err(ours)
}

fn new_index(kubo: Kubo) -> Result<String> {
    let mut random = [0; 16];
    SystemRandom::new().fill(&mut random).map_err(|_| invalid!("Could not read random numbers"))?;
    let label = format!("pcc-{}", hex(&random));
    let name = text(kubo, &["key", "gen", "--type=ed25519", &label], b"", 12)?;
    need!(is_name(&name), "Unexpected IPNS key identifier");
    publish(&label, &snapshot(&Entries::new(), kubo)?, kubo)?;
    Ok(name)
}

fn publisher_label(name: &str, kubo: Kubo) -> Result<String> {
    need!(is_name(name), "Set ETHOTYPE_PUBLISH_INDEX to the name printed by ethotype init --index");
    let keys = json::parse(&kubo(&["key", "ls", "--enc=json"], b"", 12)?)?;
    let created = |label: &&str| {
        label
            .strip_prefix("pcc-")
            .is_some_and(|rest| rest.len() == 32 && rest.bytes().all(|c| matches!(c, b'a'..=b'f' | b'0'..=b'9')))
    };
    keys["Keys"]
        .as_array()
        .and_then(|keys| {
            keys.iter().filter(|key| key["Id"] == name).find_map(|key| key["Name"].as_str().filter(created))
        })
        .map(String::from)
        .ok_or_else(|| {
            invalid!("ETHOTYPE_PUBLISH_INDEX must be a secondary key created by ethotype init --index on this node")
        })
}

/// Read the last locally signed version, even after a network timeout.
fn entries(name: &str, kubo: Kubo) -> Result<Entries> {
    let unrelated = || invalid!("Refusing to overwrite an unrelated IPNS record");
    let path = text(kubo, &["--offline", "name", "resolve", "--recursive=false", name], b"", 12)?;
    let root = path.strip_prefix("/ipfs/").filter(|root| valid(root, Codec::Dag)).ok_or_else(unrelated)?;
    let Value::Object(mut found) = json::parse(&kubo(&["--offline", "dag", "get", root], b"", 12)?)? else {
        return Err(unrelated());
    };
    let format = found.remove("format");
    let link = |value: &Value| {
        let proof = value.as_object().filter(|link| link.len() == 1)?.get("/")?.as_str()?;
        valid(proof, Codec::Raw).then(|| proof.to_string())
    };
    if format.is_none_or(|format| format != "pcc-index-v1") {
        return Err(unrelated());
    }
    let entry = |(key, value): (&String, &Value)| Some((key.clone(), link(value)?));
    let entries: Option<Entries> = found.iter().filter(|(key, _)| valid(key, Codec::Raw)).map(entry).collect();
    entries.filter(|entries| entries.len() == found.len()).ok_or_else(unrelated)
}

/// Add proofs to the index of the user with the name in ETHOTYPE_PUBLISH_INDEX. Returns the name, or None without that
/// setting.
pub fn announce(proofs: &[Listed]) -> Result<Option<String>> {
    let Some(name) = sys::setting("PUBLISH_INDEX") else { return Ok(None) };
    let state = || Ok(sys::base("XDG_STATE_HOME", ".local/state")?.join("pcc"));
    announce_with(proofs, &name, &state, &kubo).map_err(ours)?;
    Ok(Some(name))
}

fn announce_with(proofs: &[Listed], name: &str, state: &dyn Fn() -> Result<PathBuf>, kubo: Kubo) -> Result<String> {
    let new = marked(proofs)?;
    let label = publisher_label(name, kubo)?;
    // Serialize read/modify/publish across this user's concurrent commands.
    let _lock = lock(&state()?, name)?;
    let mut entries = entries(name, kubo)?;
    entries.extend(new);
    let root = snapshot(&entries, kubo)?;
    publish(&label, &root, kubo)?;
    Ok(root)
}

/// Held until the file is dropped.
fn lock(folder: &Path, name: &str) -> Result<std::fs::File> {
    let path = folder.join(format!("{name}.lock"));
    let open = || {
        cache::make(folder)?;
        // Never follow a link or wait on a pipe.
        let flags = libc::O_NOFOLLOW | libc::O_NONBLOCK;
        let file = std::fs::File::options().append(true).create(true).custom_flags(flags).open(&path)?;
        if !file.metadata()?.is_file() {
            return Err(std::io::Error::other("not an ordinary file"));
        }
        file.lock()?;
        Ok(file)
    };
    open().map_err(|err| Error::file(&path, err))
}

/// The indexes that a search asks, in this order. The user's choice, then the catalog in use. Other known catalogs
/// only help without a choice.
pub fn indexes(chosen: Option<String>, named: &[String], known: &[String]) -> Result<Vec<String>> {
    let (first, rest, limit) = match &chosen {
        None => (named.to_vec(), known, MAX_INDEXES),
        Some(chosen) => (chosen.split(',').map(String::from).collect(), named, usize::MAX),
    };
    need!(
        chosen.is_none() || first.len() <= MAX_INDEXES && first.iter().all(|index| is_index(index)),
        "Set ETHOTYPE_INDEXES to 1–{MAX_INDEXES} comma-separated index CIDs or IPNS names"
    );
    let mut found = Vec::new();
    for index in first.iter().chain(rest) {
        if found.len() < limit && !found.contains(index) {
            found.push(index.clone());
        }
    }
    Ok(found)
}

/// The index that a name leads to now. A name is one hop.
fn root(name: &str, kubo: Kubo) -> Result<Option<String>> {
    let path = text(kubo, &["name", "resolve", "--recursive=false", "--nocache", name], b"", 15)?;
    Ok(path.strip_prefix("/ipfs/").filter(|root| valid(root, Codec::Dag)).map(String::from))
}

fn lookup(source: &str, key: &str, kubo: Kubo) -> Result<Option<String>> {
    let root = if is_name(source) { root(source, kubo)? } else { Some(source.into()) };
    let Some(root) = root else { return Ok(None) };
    let path = text(kubo, &["resolve", &format!("/ipfs/{root}/{key}")], b"", 15)?;
    Ok(path.strip_prefix("/ipfs/").filter(|proof| valid(proof, Codec::Raw)).map(String::from))
}

/// All that an index lists: the marker and the proof of every entry.
pub fn listing(source: &str) -> Result<Vec<(String, String)>> {
    let raw = if use_kubo() {
        let root = if is_name(source) { root(source, &kubo).map_err(ours)? } else { Some(source.into()) };
        get(&root.ok_or_else(|| invalid!("No index at {source}"))?, limits::BLOCK)
    } else {
        gateway::read(source, (!is_name(source)).then_some(Codec::Dag), limits::BLOCK)
    };
    gateway::entries(&raw?)
}

/// The indexes that discover asks. No index comes with the program, so without one it finds nothing.
pub fn sources(named: &[String], known: &[String]) -> Result<Vec<String>> {
    indexes(sys::setting("INDEXES"), named, known).map_err(ours)
}

/// Proof CIDs from the indexes, one after the other, until visit returns false. Only the verifier accepts a proof.
/// named: indexes of the catalog in use. known: those of other known catalogs.
pub fn discover(
    property_cid: &str,
    runtime_sha256: &str,
    named: &[String],
    known: &[String],
    visit: &mut dyn FnMut(String) -> Result<bool>,
) -> Result {
    let key = marker(property_cid, runtime_sha256).map_err(ours)?;
    let sources = sources(named, known)?;
    if use_kubo() {
        return each(&sources, &|source| lookup(source, &key, &kubo), true, visit);
    }
    let ask = |source: &str| gateway::lookup(source, is_name(source), &key);
    each(&sources, &ask, false, visit)
}

/// Read one direct link per index. A failed index must not hide the proofs of the others.
fn each(
    sources: &[String],
    ask: &dyn Fn(&str) -> Result<Option<String>>,
    quiet: bool,
    visit: &mut dyn FnMut(String) -> Result<bool>,
) -> Result {
    let (mut seen, mut failed) = (Vec::new(), None);
    for source in sources {
        match ask(source) {
            Err(err) => failed = Some(err),
            Ok(Some(proof)) if !seen.contains(&proof) => {
                seen.push(proof.clone());
                if !visit(proof)? {
                    return Ok(());
                }
            }
            Ok(_) => {}
        }
    }
    match failed {
        Some(err) if seen.is_empty() && !quiet => {
            Err(Error::new(Kind::Ipfs, format!("Could not read proof index. {err}")))
        }
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sys::TempDir;
    use std::cell::RefCell;

    const DIGEST: &str = "0000000000000000000000000000000000000000000000000000000000000000";

    fn name() -> String {
        format!("k51{}", "a".repeat(59))
    }

    fn rule() -> String {
        cid(b"rule", Codec::Dag)
    }

    fn strings(values: &[&str]) -> Vec<String> {
        values.iter().map(|value| value.to_string()).collect()
    }

    /// Kubo that gives these answers in this order, and the commands that it got.
    struct Fake(RefCell<Vec<Result<Vec<u8>>>>, RefCell<Vec<String>>);

    impl Fake {
        fn new(answers: &[&str]) -> Self {
            Self::with(answers.iter().map(|answer| Ok(answer.as_bytes().to_vec())).collect())
        }

        fn with(mut answers: Vec<Result<Vec<u8>>>) -> Self {
            answers.reverse();
            Self(RefCell::new(answers), RefCell::default())
        }

        fn answer(&self, args: &[&str], data: &[u8], timeout: u64) -> Result<Vec<u8>> {
            let input = if data.is_empty() { String::new() } else { format!(" < {}", String::from_utf8_lossy(data)) };
            self.1.borrow_mut().push(format!("{timeout}s {}{input}", args.join(" ")));
            self.0.borrow_mut().pop().expect("no more commands")
        }

        fn commands(&self) -> Vec<String> {
            self.1.borrow().clone()
        }
    }

    #[test]
    fn one_block() {
        let key = cid(b"helloworld", Codec::Raw);
        assert_eq!(key, "bafkreietnimfzkvcm25zzpuyd2pals3yzvzswczsqdvzirasxnxy7dyhv4");
        let nothing = |_, _| Ok(None);
        let get = |answer: &str, key: &str, limit| {
            let kubo = Fake::new(&[answer]);
            (get_with(key, limit, &nothing, None, &|a, b, c| kubo.answer(a, b, c)).is_ok(), kubo.commands())
        };
        assert_eq!(get("helloworld", &key, 10), (true, vec![format!("75s block get {key}")]));
        for (answer, limit) in [("other", 10), ("helloworld", 9), ("helloworldx", 99)] {
            assert!(!get(answer, &key, limit).0);
        }
        for bad in [
            key.to_uppercase(),
            format!("{key}/x"),
            format!("{}5", &key[..58]),
            "bafybeihdwdcefgh4dqkjv67uzcmw7ojee6xedzdetojuzjevtenxquvyku".into(),
        ] {
            assert_eq!(get("helloworld", &bad, 10), (false, vec![]));
        }
        // Without a node only the gateways are asked, with the smaller limit.
        let gateway = |codec, limit| Ok(format!("{codec:?} {limit}").into_bytes());
        fn unasked(_: &[&str], _: &[u8], _: u64) -> Result<Vec<u8>> {
            panic!("Kubo was asked")
        }
        let ask = |key: &str, limit| get_with(key, limit, &|_, _| panic!("twice"), Some(&gateway), &unasked).unwrap();
        assert_eq!(ask(&key, 7), b"Raw 7");
        assert_eq!(ask(&rule(), usize::MAX), b"Dag 1048576");
        // A folder of blocks comes before the node, with the same limit. The node gets what the folder lacks.
        let folder = |codec, limit| Ok((limit >= 10).then(|| format!("{codec:?} {limit}").into_bytes()));
        assert_eq!(get_with(&key, 10, &folder, None, &unasked).unwrap(), b"Raw 10");
        assert_eq!(get_with(&rule(), usize::MAX, &folder, None, &unasked).unwrap(), b"Dag 1048576");
        let kubo = Fake::new(&["helloworld"]);
        assert!(get_with(&key, 9, &folder, None, &|a, b, c| kubo.answer(a, b, c)).is_err());
        assert_eq!(kubo.commands(), [format!("75s block get {key}")]);
        // A setting that names no folder ends the read.
        let wrong = |_, _| Err(invalid!("ETHOTYPE_BLOCKS must name a folder"));
        assert!(get_with(&key, 10, &wrong, None, &unasked).unwrap_err().text.starts_with("ETHOTYPE_BLOCKS"));
    }

    #[test]
    fn putting_blocks() {
        let key = cid(b"data", Codec::Dag);
        let kubo = Fake::new(&[&format!("{key}\n"), &rule()]);
        let put = |data: &[u8]| put_with(data, Codec::Dag, &|a, b, c| kubo.answer(a, b, c));
        assert_eq!(put(b"data").unwrap(), key);
        assert_eq!(kubo.commands(), ["12s block put --pin --cid-codec=dag-cbor --mhtype=sha2-256 < data"]);
        assert_eq!(put(b"data").unwrap_err().text, "Kubo returned an unexpected CID");
        assert_eq!(put(&vec![0; limits::BLOCK + 1]).unwrap_err().text, "Block exceeds 1 MiB");
        assert!(publisher(false, &|_, _, _| panic!("Kubo was asked")).unwrap_err().text.contains("none is configured"));
        let down = publisher(true, &|_, _, _| Err(invalid!("connection refused"))).unwrap_err().text;
        assert_eq!(down, "The IPFS node in IPFS_PATH does not answer. Start it with ipfs daemon. connection refused");
    }

    #[test]
    fn index_names() {
        assert!(is_index(&name()) && is_index(&rule()));
        for bad in [
            "",
            "self",
            "/ipns/x",
            "example.org",
            &cid(b"proof", Codec::Raw),
            // A UnixFS directory.
            "bafybeihdwdcefgh4dqkjv67uzcmw7ojee6xedzdetojuzjevtenxquvyku",
            &name()[1..],
            &name().replace("aa", "aA"),
        ] {
            assert!(!is_index(bad));
        }
        assert!(marker(&rule(), DIGEST).is_ok());
        for (rule, digest) in [
            (cid(b"rule", Codec::Raw), DIGEST.into()),
            (rule(), "AB".repeat(32)),
            (rule(), "00".repeat(31)),
            (rule(), "0x".repeat(32)),
        ] {
            assert_eq!(marker(&rule, &digest).unwrap_err().text, "Invalid discovery key");
        }
    }

    #[test]
    fn own_choice_then_catalog_in_use_then_known_catalogs() {
        let [own, named, known] = [b"own" as &[u8], b"named", b"known"].map(|data| cid(data, Codec::Dag));
        let (first, both) = ([named.clone()], [known.clone(), named.clone()]);
        assert_eq!(indexes(None, &first, &both).unwrap(), [&*named, &*known]);
        assert_eq!(indexes(None, &[], &[]).unwrap().len(), 0);
        let both = [named.clone(), own.clone()];
        assert_eq!(indexes(Some(own.clone()), &both, &[known]).unwrap(), [&*own, &*named]);
        let many: Vec<_> = (0..40u8).map(|n| cid(&[n], Codec::Dag)).collect();
        assert_eq!(indexes(None, &many, &[]).unwrap(), many[..32]);
        assert_eq!(indexes(Some(own), &many, &[]).unwrap().len(), 41);
        for bad in ["", "self", &format!("{},", rule()), &format!("{}/foo", rule()), &vec![rule(); 33].join(",")] {
            let text = indexes(Some(bad.into()), &[], &[]).unwrap_err().text;
            assert_eq!(text, "Set ETHOTYPE_INDEXES to 1–32 comma-separated index CIDs or IPNS names");
        }
    }

    #[test]
    fn indexes_are_read_one_after_the_other() {
        let [proof, other] = [b"proof" as &[u8], b"other"].map(|data| cid(data, Codec::Raw));
        let run = |answers: Vec<Result<Option<String>>>, quiet, stop: bool| {
            let (asked, mut found) = (RefCell::new(answers), vec![]);
            let sources = strings(&["a"; 9])[..asked.borrow().len()].to_vec();
            let ask = |_: &str| asked.borrow_mut().remove(0);
            let result = each(&sources, &ask, quiet, &mut |proof| {
                found.push(proof);
                Ok(!stop)
            });
            (result.map_err(|err| (err.kind, err.text)), found, asked.borrow().len())
        };
        let (one, two) = (|| Ok(Some(proof.clone())), || Ok(Some(other.clone())));
        let bad = || Err(invalid!("timeout"));
        assert_eq!(run(vec![one(), one(), two()], false, false), (Ok(()), vec![proof.clone(), other.clone()], 0));
        assert_eq!(run(vec![one(), two()], false, true), (Ok(()), vec![proof.clone()], 1));
        assert_eq!(run(vec![bad(), one(), bad(), Ok(None)], false, false), (Ok(()), vec![proof.clone()], 0));
        let text = "Could not read proof index. timeout".to_string();
        assert_eq!(run(vec![bad(), Ok(None)], false, false), (Err((Kind::Ipfs, text)), vec![], 0));
        assert_eq!(run(vec![bad()], true, false), (Ok(()), vec![], 0));
        let failed = each(&strings(&["a"]), &|_| one(), false, &mut |_| Err(invalid!("stop"))).unwrap_err();
        assert_eq!((failed.kind, &*failed.text), (Kind::Invalid, "stop"));
    }

    #[test]
    fn a_name_is_one_hop() {
        let (key, proof) = (marker(&rule(), DIGEST).unwrap(), cid(b"proof", Codec::Raw));
        let run = |source: &str, answers: &[&str]| {
            let kubo = Fake::new(answers);
            (lookup(source, &key, &|a, b, c| kubo.answer(a, b, c)).unwrap(), kubo.commands())
        };
        let (hop, target) = (format!("/ipfs/{}\n", rule()), format!("/ipfs/{proof}\n"));
        let commands = [
            format!("15s name resolve --recursive=false --nocache {}", name()),
            format!("15s resolve /ipfs/{}/{key}", rule()),
        ];
        assert_eq!(run(&name(), &[&hop, &target]), (Some(proof.clone()), commands.to_vec()));
        assert_eq!(run(&rule(), &[&target]), (Some(proof.clone()), commands[1..].to_vec()));
        for bad in [
            format!("/ipns/{}", name()),
            format!("/ipfs/{}/sub", rule()),
            format!("/ipfs/{proof}"),
            format!("/ipfs/{}?x", rule()),
        ] {
            assert_eq!(run(&name(), &[&bad]), (None, commands[..1].to_vec()), "{bad}");
        }
        for bad in [rule(), format!("/ipfs/{}", rule()), format!("/ipfs/{proof}/x"), format!("/ipld/{proof}")] {
            assert_eq!(run(&rule(), &[&bad]).0, None);
        }
    }

    #[test]
    fn announcements() {
        let folder = TempDir::new().unwrap();
        let (key, proof, old) = (marker(&rule(), DIGEST).unwrap(), cid(b"proof", Codec::Raw), cid(b"old", Codec::Raw));
        let label = format!("pcc-{}", "0f".repeat(16));
        let keys = format!(r#"{{"Keys":[{{"Name":"self","Id":"k51other"}},{{"Name":"{label}","Id":"{}"}}]}}"#, name());
        let listed = Listed { property: rule(), digest: DIGEST.into(), proof: proof.clone() };
        let run = |name: String, answers: &[&str]| {
            let kubo = Fake::new(answers);
            let state = || Ok(folder.path().join("state/pcc"));
            let new = std::slice::from_ref(&listed);
            let result = announce_with(new, &name, &state, &|a, b, c| kubo.answer(a, b, c));
            (result.map_err(|err| err.text), kubo.commands())
        };
        let both = Entries::from([(key, proof.clone()), (old.clone(), old.clone())]);
        let data = encoded(&both).unwrap();
        let (path, root) = (format!("/ipfs/{}", rule()), cid(&data, Codec::Dag));
        let entry = format!(r#""{old}":{{"/":"{old}"}}"#);
        let index = format!(r#"{{"format":"pcc-index-v1",{entry}}}"#);
        let (result, commands) = run(name(), &[&keys, &path, &index, &root, ""]);
        assert_eq!(result, Ok(root.clone()));
        assert_eq!(
            commands[..3],
            [
                "12s key ls --enc=json".to_string(),
                format!("12s --offline name resolve --recursive=false {}", name()),
                format!("12s --offline dag get {}", rule()),
            ]
        );
        assert_eq!(
            commands[3..],
            [
                format!(
                    "12s block put --pin --cid-codec=dag-cbor --mhtype=sha2-256 < {}",
                    String::from_utf8_lossy(&data)
                ),
                format!("120s name publish --key={label} --ttl=1m /ipfs/{root}"),
            ]
        );
        assert!(folder.path().join(format!("state/pcc/{}.lock", name())).is_file());
        // Never publish under the node identity, another key, or over a record of something else.
        assert!(run("self".into(), &[]).0.unwrap_err().contains("printed by ethotype init --index"));
        for other in
            [keys.replace("pcc-", "own-"), keys.replace(&label, "self"), keys.replace("k51a", "k51b"), "{}".into()]
        {
            assert!(run(name(), &[&other]).0.unwrap_err().contains("must be a secondary key"));
        }
        for bad in [
            "{}",
            "[]",
            r#"{"format":"pcc-index-v1","unexpected":true}"#,
            &index.replace("v1", "v2"),
            &index.replace(&format!("\"/\":\"{old}\""), ""),
            &index.replace("\"/\":", "\"x\":"),
            &index.replace(&old, &rule()),
        ] {
            assert!(run(name(), &[&keys, &path, bad]).0.unwrap_err().contains("unrelated IPNS"), "{bad}");
        }
        assert!(run(name(), &[&keys, &format!("/ipfs/{proof}")]).0.unwrap_err().contains("unrelated IPNS"));
        let full: Vec<_> = (0..limits::ENTRIES)
            .map(|n| format!(r#""{}":{{"/":"{old}"}}"#, cid(&n.to_be_bytes(), Codec::Raw)))
            .collect();
        let full = format!(r#"{{"format":"pcc-index-v1",{}}}"#, full.join(","));
        assert!(run(name(), &[&keys, &path, &full]).0.unwrap_err().starts_with("Proof index is full"));
    }

    /// What this encoder writes is what a reader of the format accepts, for every size of the map.
    #[test]
    fn an_index_is_read_as_it_was_written() {
        for count in [0, 1, 22, 23, 24, 254, 255, 256, limits::ENTRIES] {
            let entries: Entries = (0..count)
                .map(|n| (cid(&n.to_be_bytes(), Codec::Raw), cid(format!("proof {n}").as_bytes(), Codec::Raw)))
                .collect();
            let raw = encoded(&entries).unwrap();
            assert!(raw.len() <= limits::BLOCK);
            let read = gateway::entries(&raw).unwrap();
            assert_eq!(read, entries.into_iter().collect::<Vec<_>>(), "{count}");
        }
        let listed = |proof: &[u8]| Listed { property: rule(), digest: DIGEST.into(), proof: cid(proof, Codec::Raw) };
        assert_eq!(gateway::entries(&index(&[listed(b"a")]).unwrap()).unwrap().len(), 1);
        assert!(index(&[Listed { digest: "ab".into(), ..listed(b"a") }]).is_err());
        assert!(index(&[Listed { proof: rule(), ..listed(b"a") }]).is_err());
    }

    #[test]
    fn concurrent_announcements_wait() {
        let folder = TempDir::new().unwrap();
        assert!(Command::new("mkfifo").arg(folder.path().join("pipe.lock")).status().unwrap().success());
        assert!(lock(folder.path(), "pipe").is_err());
        let held = lock(folder.path(), "k51").unwrap();
        let path = folder.path().join("k51.lock");
        let other = std::fs::File::open(&path).unwrap();
        assert!(other.try_lock().is_err());
        drop(held);
        assert!(other.try_lock().is_ok());
    }

    #[test]
    fn new_names() {
        let empty = cid(&encoded(&Entries::new()).unwrap(), Codec::Dag);
        let kubo = Fake::new(&[&name(), &empty, ""]);
        assert_eq!(new_index(&|a, b, c| kubo.answer(a, b, c)).unwrap(), name());
        let commands = kubo.commands();
        let label = commands[0].strip_prefix("12s key gen --type=ed25519 pcc-").unwrap();
        assert!(label.len() == 32 && unhex(label.as_bytes()).is_some());
        assert!(commands[1].starts_with("12s block put --pin --cid-codec=dag-cbor --mhtype=sha2-256 < "));
        assert_eq!(commands[2], format!("120s name publish --key=pcc-{label} --ttl=1m /ipfs/{empty}"));
        let kubo = Fake::new(&["QmNode"]);
        assert!(new_index(&|a, b, c| kubo.answer(a, b, c)).is_err());
    }
}
