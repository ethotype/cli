//! Read verified blocks via HTTPS. Use a Kubo node only when the user has configured one.
use crate::{
    cache, catalog,
    content::{Codec, cid, hex, valid},
    document::{self, Document},
    domains,
    error::{Error, Kind, Result},
    gateway, http,
    index::{Index, Listed, Listing},
    invalid, json,
    library::Sources,
    limits, need,
    root::{self, Publisher},
    sys,
};
use ring::rand::{SecureRandom, SystemRandom};
use std::{
    collections::VecDeque,
    mem,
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

fn is_name(value: &str) -> bool {
    value
        .strip_prefix("k51")
        .is_some_and(|rest| rest.len() == 59 && rest.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit()))
}

pub fn is_index(value: &str) -> bool {
    valid(value, Codec::Dag) || is_name(value)
}

fn snapshot(index: &Index, kubo: Kubo) -> Result<String> {
    put_with(&index.raw()?, Codec::Dag, kubo)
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
    publish(&label, &snapshot(&Index::default(), kubo)?, kubo)?;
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
fn announced(name: &str, kubo: Kubo) -> Result<Index> {
    let unrelated = || invalid!("Refusing to overwrite an unrelated IPNS record");
    let path = text(kubo, &["--offline", "name", "resolve", "--recursive=false", name], b"", 12)?;
    let root = path.strip_prefix("/ipfs/").filter(|root| valid(root, Codec::Dag)).ok_or_else(unrelated)?;
    let raw = kubo(&["--offline", "block", "get", root], b"", 12)?;
    Index::decode(&raw).ok().filter(|_| cid(&raw, Codec::Dag) == root).ok_or_else(unrelated)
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
    let label = publisher_label(name, kubo)?;
    // Serialize read/modify/publish across this user's concurrent commands.
    let _lock = lock(&state()?, name)?;
    let mut index = announced(name, kubo)?;
    index.add(proofs)?;
    let root = snapshot(&index, kubo)?;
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

/// The value of ETHOTYPE_INDEXES for a search that asks nobody but the publishers of the rules in use.
const NONE: &str = "none";

/// Whether a user can name this as a place to look for proofs: a publisher, an indexer, or an index of version 0.3.
fn is_source(value: &str) -> bool {
    root::is_key(value) || is_name(value) || document::is_address(value) || domains::name(value).is_ok()
}

/// Who a search asks, in this order: the user's choice, then the publishers in use. Without a choice other known
/// publishers follow, and in the end services that collect the proofs of everybody.
pub fn indexes(chosen: Option<&str>, sources: &Sources) -> Result<Vec<String>> {
    let mut found: Vec<String> = vec![];
    let mut add = |names: &[String], most: usize| {
        for name in names {
            if found.len() < most && !found.contains(name) {
                found.push(name.clone());
            }
        }
    };
    match chosen {
        None => {
            add(&sources.named, MAX_INDEXES);
            add(&sources.known, MAX_INDEXES);
            add(&sources.indexers, usize::MAX);
        }
        Some(NONE) => add(&sources.named, usize::MAX),
        Some(chosen) => {
            let first: Vec<_> = chosen.split(',').map(String::from).collect();
            need!(
                first.len() <= MAX_INDEXES && first.iter().all(|name| is_source(name)),
                "Set ETHOTYPE_INDEXES to 1–{MAX_INDEXES} comma-separated domains, CIDs of publishers or addresses of \
                 indexers like https://index.example.org, or to {NONE}"
            );
            add(&first, usize::MAX);
            add(&sources.named, usize::MAX);
        }
    }
    Ok(found)
}

/// The index that a name leads to now. A name is one hop.
fn target(name: &str, kubo: Kubo) -> Result<Option<String>> {
    let path = text(kubo, &["name", "resolve", "--recursive=false", "--nocache", name], b"", 15)?;
    Ok(path.strip_prefix("/ipfs/").filter(|root| valid(root, Codec::Dag)).map(String::from))
}

/// Everything that one source lists. A search looks into it on this machine, so nobody learns which rule and contract it
/// is about.
pub fn listing(source: &str) -> Result<Listing> {
    if document::is_address(source) {
        return indexer(source).map_err(ours);
    }
    let named = !is_name(source) && !root::is_key(source);
    let source = &if named { domains::resolve(source, false)? } else { source.into() };
    let codec = if valid(source, Codec::Raw) { Codec::Raw } else { Codec::Dag };
    let raw = if use_kubo() {
        let key = if is_name(source) { target(source, &kubo).map_err(ours)? } else { Some(source.clone()) };
        let key = key.ok_or_else(|| ours(invalid!("{source} leads to no index")))?;
        let folder = |codec, limit| gateway::given(&key, codec, limit);
        get_with(&key, limits::BLOCK, &folder, None, &|args, data, _| kubo(args, data, 15)).map_err(ours)?
    } else {
        gateway::read(source, (!is_name(source)).then_some(codec), limits::BLOCK)?
    };
    if codec == Codec::Raw {
        need!(raw.len() <= catalog::LIMIT, "Expected a root of at most {} bytes", catalog::LIMIT);
        let Publisher::Root(root) = Publisher::decode(source, &raw)? else { return Ok(Listing::default()) };
        return Ok(Listing { proofs: vec![], more: root.proofs });
    }
    if document::is_one(&raw) {
        return opened(&raw).map(Listing::from);
    }
    Listing::decode(&raw)
}

/// Read a document, and keep the blocks that came with it for whoever asks for them next.
fn opened(raw: &[u8]) -> Result<Document> {
    let document = Document::decode(raw)?;
    gateway::bring(&document.blocks);
    Ok(document)
}

/// What an indexer lists. This machine keeps its last document, so the indexer sends a new one only if there is one.
/// Without an answer the kept one counts. Lean checks every proof, so an old list can lack one and never be wrong.
fn indexer(address: &str) -> Result<Listing> {
    let ask = |known: Option<&str>| http::newer(&format!("{address}/document"), known, limits::BLOCK);
    let host = address.trim_start_matches("https://");
    let folder = cache::directory("indexers");
    let document = indexer_with(folder.as_deref(), &format!("{host}.document"), &ask)?;
    // What it lists, it also has. So a proof is there before any gateway has found it.
    gateway::also(host);
    Ok(document.into())
}

/// Asks for the document of an indexer. It gets the CID of the one that is here, and None means that this is the last one.
type Newer<'a> = &'a dyn Fn(Option<&str>) -> Result<Option<Vec<u8>>>;

fn indexer_with(folder: Option<&Path>, filename: &str, ask: Newer) -> Result<Document> {
    let read = |folder: &Path| {
        let path = folder.join(filename);
        let raw = sys::regular(&path).then(|| sys::read_limited(&path, limits::BLOCK).ok()?)??;
        Some((cid(&raw, Codec::Dag), opened(&raw).ok()?))
    };
    let kept = folder.and_then(read);
    match (ask(kept.as_ref().map(|(key, _)| &**key)), kept) {
        (Ok(Some(raw)), kept) => match (opened(&raw), kept) {
            (Ok(document), _) => {
                if let Some(folder) = folder {
                    let _ = cache::write(folder, filename, &raw);
                }
                Ok(document)
            }
            (Err(_), Some((_, document))) => Ok(document),
            (Err(err), None) => Err(err),
        },
        (_, Some((_, document))) => Ok(document),
        (Ok(None), None) => Err(invalid!("The indexer sent nothing")),
        (Err(err), None) => Err(err),
    }
}

/// Who discover asks. No address comes with the program, so without a publisher it finds nothing.
pub fn sources(sources: &Sources) -> Result<Vec<String>> {
    indexes(sys::setting("INDEXES").as_deref(), sources).map_err(ours)
}

/// CIDs of proofs about this rule and contract, one after the other, until visit returns false. Only the verifier accepts
/// a proof.
pub fn discover(
    property: &str,
    digest: &str,
    known: &Sources,
    visit: &mut dyn FnMut(String) -> Result<bool>,
) -> Result {
    discover_with(&sources(known)?, &listing, property, digest, visit)
}

pub fn discover_with(
    sources: &[String],
    ask: &dyn Fn(&str) -> Result<Listing>,
    property: &str,
    digest: &str,
    visit: &mut dyn FnMut(String) -> Result<bool>,
) -> Result {
    let mut seen = vec![];
    let failed = each(sources, ask, &mut |listing| {
        for proof in listing.about(property, digest) {
            if !seen.contains(&proof) {
                seen.push(proof.clone());
                if !visit(proof)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    })?;
    unread(failed.filter(|_| seen.is_empty()))
}

/// No proof is no answer if a list could not be read.
fn unread(failed: Option<Error>) -> Result {
    failed.map_or(Ok(()), |err| Err(Error::new(Kind::Ipfs, format!("Could not read a list of proofs. {err}"))))
}

/// Read one source after the other, each followed by what else its publisher has, until visit returns false. One that
/// cannot be read must not hide the others, so its error is returned in the end.
pub fn each(
    sources: &[String],
    ask: &dyn Fn(&str) -> Result<Listing>,
    visit: &mut dyn FnMut(Listing) -> Result<bool>,
) -> Result<Option<Error>> {
    let (mut seen, mut failed) = (Vec::<String>::new(), None);
    for source in sources {
        // Only the source itself can name more, so nobody can send a reader from one block to the next without end.
        let (mut waiting, mut first) = (VecDeque::from([source.clone()]), true);
        while let Some(source) = waiting.pop_front() {
            if seen.contains(&source) {
                continue;
            }
            let read = ask(&source);
            seen.push(source);
            match read {
                Err(err) => failed = Some(err),
                Ok(mut listing) => {
                    if mem::take(&mut first) {
                        waiting.extend(mem::take(&mut listing.more));
                    }
                    if !visit(listing)? {
                        return Ok(failed);
                    }
                }
            }
        }
    }
    Ok(failed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{composition::Claim, content::unhex, index::tests::listed, sys::TempDir};
    use std::cell::RefCell;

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
    }

    #[test]
    fn own_choice_then_catalog_in_use_then_known_catalogs() {
        let [own, named, known] = [b"own" as &[u8], b"named", b"known"].map(|data| cid(data, Codec::Dag));
        let service = "https://index.example.org".to_string();
        let of = |named: &[String], known: &[String]| Sources {
            named: named.to_vec(),
            known: known.to_vec(),
            indexers: vec![service.clone()],
        };
        let (first, both) = ([named.clone()], [known.clone(), named.clone()]);
        assert_eq!(indexes(None, &of(&first, &both)).unwrap(), [&*named, &*known, &*service]);
        assert_eq!(indexes(None, &Sources::default()).unwrap().len(), 0);
        let both = [named.clone(), own.clone()];
        // The choice of the user takes the place of the services and of what this machine remembers.
        assert_eq!(indexes(Some(&own), &of(&both, std::slice::from_ref(&known))).unwrap(), [&*own, &*named]);
        assert_eq!(indexes(Some(NONE), &of(&both, &[known])).unwrap(), both);
        let many: Vec<_> = (0..40u8).map(|n| cid(&[n], Codec::Dag)).collect();
        assert_eq!(indexes(None, &of(&many, &[])).unwrap(), [&many[..32], std::slice::from_ref(&service)].concat());
        assert_eq!(indexes(Some(&own), &of(&many, &[])).unwrap().len(), 41);
        for good in ["example.org", "alice.eth", &name(), &cid(b"root", Codec::Raw), &service, "https://a.example:444"]
        {
            assert_eq!(indexes(Some(good), &Sources::default()).unwrap(), [good]);
        }
        let (more, below) = (vec![rule(); 33].join(","), format!("{}/foo", rule()));
        for bad in ["", "self", "disabled", &format!("{},", rule()), &below, &more, "none,none", "http://a.example"] {
            let text = indexes(Some(bad), &Sources::default()).unwrap_err().text;
            assert!(text.starts_with("Set ETHOTYPE_INDEXES to 1–32 comma-separated domains, CIDs"), "{bad}: {text}");
        }
    }

    #[test]
    fn indexes_are_read_one_after_the_other() {
        let [proof, other] = [b"proof" as &[u8], b"other"].map(|data| cid(data, Codec::Raw));
        let lists = |proof: &String, more: &[&str]| {
            let listed = Listed { property: rule(), digest: "00".repeat(32), proof: proof.clone() };
            Ok(Listing { proofs: vec![listed], more: strings(more) })
        };
        let run = |sources: &[&str], most: usize| {
            let (asked, mut found) = (RefCell::new(String::new()), vec![]);
            let ask = |source: &str| {
                asked.borrow_mut().push_str(source);
                match source {
                    "a" => lists(&proof, &["p", "x", "b"]),
                    "b" => lists(&other, &["p"]),
                    // Nobody follows what a page says about more of them.
                    "p" => lists(&other, &["z"]),
                    _ => Err(invalid!("timeout")),
                }
            };
            let failed = each(&strings(sources), &ask, &mut |listing| {
                found.push(listing.proofs[0].proof.clone());
                Ok(found.len() < most)
            });
            (asked.take(), found, failed.unwrap().map(|err| err.text))
        };
        let (one, two) = (proof.clone(), other.clone());
        let failed = || Some("timeout".to_string());
        // Each source once, and what it names right after it.
        assert_eq!(run(&["a", "b", "a"], 9), ("apxb".into(), vec![one.clone(), two.clone(), two.clone()], failed()));
        assert_eq!(run(&["b", "a"], 9), ("bpax".into(), vec![two.clone(), two.clone(), one.clone()], failed()));
        assert_eq!(run(&["a", "b"], 1), ("a".into(), vec![one.clone()], None));
        assert_eq!(run(&["x", "b"], 1), ("xb".into(), vec![two], failed()));
        assert_eq!(run(&["x"], 9), ("x".into(), vec![], failed()));
        // What goes wrong with a proof is something else than a list that cannot be read.
        let stopped = each(&strings(&["a"]), &|_| lists(&one, &[]), &mut |_| Err(invalid!("stop"))).unwrap_err();
        assert_eq!((stopped.kind, &*stopped.text), (Kind::Invalid, "stop"));
        assert!(unread(None).is_ok());
        let err = unread(Some(invalid!("timeout"))).unwrap_err();
        assert_eq!((err.kind, &*err.text), (Kind::Ipfs, "Could not read a list of proofs. timeout"));
    }

    #[test]
    fn an_indexer_sends_only_what_is_new() {
        let work = TempDir::new().unwrap();
        let folder = work.path().join("indexers");
        let document = |byte: u8| {
            let proof = document::Proof {
                rule: rule(),
                contract: hex(&[byte; 32]),
                claim: Claim::Pass,
                proof: cid(&[byte], Codec::Raw),
                library: None,
                code: None,
                others: document::Others::new(),
            };
            Document { proofs: vec![proof], ..Document::default() }
        };
        let (old, new) = (document(1), document(2));
        let raw = |document: &Document| document.raw().unwrap();
        let known = RefCell::new(vec![]);
        let read = |folder: Option<&Path>, answer: Result<Option<Vec<u8>>>| {
            let ask = |tag: Option<&str>| {
                known.borrow_mut().push(tag.map(String::from));
                answer.clone()
            };
            indexer_with(folder, "a.example:444.document", &ask).map_err(|err| err.text)
        };
        let last = || known.borrow().last().cloned().flatten();
        let (here, down) = (Some(&*folder), || Err(invalid!("timed out")));
        // Nothing is here yet, so an answer that says so is as wrong as none.
        assert_eq!(read(here, down()), Err("timed out".into()));
        assert_eq!(read(here, Ok(None)), Err("The indexer sent nothing".into()));
        assert!(read(here, Ok(Some(b"no document".to_vec()))).is_err() && last().is_none());
        assert_eq!(read(here, Ok(Some(raw(&old)))), Ok(old.clone()));
        // From now on the indexer learns what is here, and that counts until there is something better.
        assert_eq!((read(here, Ok(None)), last()), (Ok(old.clone()), Some(cid(&raw(&old), Codec::Dag))));
        assert_eq!(read(here, down()), Ok(old.clone()));
        assert_eq!(read(here, Ok(Some(b"no document".to_vec()))), Ok(old.clone()));
        assert_eq!(read(here, Ok(Some(raw(&new)))), Ok(new.clone()));
        assert_eq!(read(here, Ok(None)), Ok(new));
        // A copy that somebody has broken is none.
        std::fs::write(folder.join("a.example:444.document"), b"broken").unwrap();
        assert_eq!((read(here, down()), last()), (Err("timed out".into()), None));
        // Without a cache there is never one.
        assert_eq!(read(None, Ok(Some(raw(&old)))), Ok(old));
        assert_eq!((read(None, down()), last()), (Err("timed out".into()), None));
    }

    #[test]
    fn a_name_is_one_hop() {
        let run = |answer: &str| {
            let kubo = Fake::new(&[answer]);
            let found = target(&name(), &|a, b, c| kubo.answer(a, b, c)).unwrap();
            assert_eq!(kubo.commands(), [format!("15s name resolve --recursive=false --nocache {}", name())]);
            found
        };
        assert_eq!(run(&format!("/ipfs/{}\n", rule())), Some(rule()));
        for bad in [
            format!("/ipns/{}", name()),
            format!("/ipfs/{}/sub", rule()),
            format!("/ipfs/{}", cid(b"proof", Codec::Raw)),
            format!("/ipfs/{}?x", rule()),
        ] {
            assert_eq!(run(&bad), None, "{bad}");
        }
    }

    #[test]
    fn announcements() {
        let folder = TempDir::new().unwrap();
        let (old, new) = (listed(1, 1), listed(1, 2));
        let label = format!("pcc-{}", "0f".repeat(16));
        let keys = format!(r#"{{"Keys":[{{"Name":"self","Id":"k51other"}},{{"Name":"{label}","Id":"{}"}}]}}"#, name());
        let run = |name: String, answers: &[&[u8]]| {
            let kubo = Fake::with(answers.iter().map(|answer| Ok(answer.to_vec())).collect());
            let state = || Ok(folder.path().join("state/pcc"));
            let result = announce_with(std::slice::from_ref(&new), &name, &state, &|a, b, c| kubo.answer(a, b, c));
            (result.map_err(|err| err.text), kubo.commands())
        };
        let (index, both) = (Index::new(std::slice::from_ref(&old)).unwrap(), Index::new(&[old, new.clone()]).unwrap());
        let (index, data) = (index.raw().unwrap(), both.raw().unwrap());
        let (before, after) = (cid(&index, Codec::Dag), cid(&data, Codec::Dag));
        let path = format!("/ipfs/{before}");
        let (result, commands) = run(name(), &[keys.as_bytes(), path.as_bytes(), &index, after.as_bytes(), b""]);
        assert_eq!(result, Ok(after.clone()));
        assert_eq!(
            commands,
            [
                "12s key ls --enc=json".to_string(),
                format!("12s --offline name resolve --recursive=false {}", name()),
                format!("12s --offline block get {before}"),
                format!(
                    "12s block put --pin --cid-codec=dag-cbor --mhtype=sha2-256 < {}",
                    String::from_utf8_lossy(&data)
                ),
                format!("120s name publish --key={label} --ttl=1m /ipfs/{after}"),
            ]
        );
        assert!(folder.path().join(format!("state/pcc/{}.lock", name())).is_file());
        // Never publish under the node identity, another key, or over a record of something else.
        assert!(run("self".into(), &[]).0.unwrap_err().contains("printed by ethotype init --index"));
        for other in
            [keys.replace("pcc-", "own-"), keys.replace(&label, "self"), keys.replace("k51a", "k51b"), "{}".into()]
        {
            assert!(run(name(), &[other.as_bytes()]).0.unwrap_err().contains("must be a secondary key"));
        }
        // An index that is not the one of the record, and a block that is none.
        for bad in [&data[..], b"{}", b"", b"\xa1\x66format\x6cpcc-index-v1"] {
            assert!(run(name(), &[keys.as_bytes(), path.as_bytes(), bad]).0.unwrap_err().contains("unrelated IPNS"));
        }
        let other = format!("/ipfs/{}", cid(b"\xa0", Codec::Dag));
        assert!(run(name(), &[keys.as_bytes(), other.as_bytes(), b"\xa0"]).0.unwrap_err().contains("unrelated IPNS"));
        let raw = format!("/ipfs/{}", new.proof);
        assert!(run(name(), &[keys.as_bytes(), raw.as_bytes()]).0.unwrap_err().contains("unrelated IPNS"));
        // A full index stays as it is.
        let full: Vec<_> = (0..limits::ENTRIES as u32).map(|contract| listed(2, contract)).collect();
        let full = Index::new(&full).unwrap().raw().unwrap();
        let path = format!("/ipfs/{}", cid(&full, Codec::Dag));
        let (result, commands) = run(name(), &[keys.as_bytes(), path.as_bytes(), &full]);
        assert!(result.unwrap_err().starts_with("The index has too many proofs"));
        assert_eq!(commands.len(), 3);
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
        let empty = cid(&Index::default().raw().unwrap(), Codec::Dag);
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
