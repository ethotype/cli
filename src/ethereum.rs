//! Resolve one contract and share its pinned observations across a wallet check.
use crate::{
    content,
    error::{Error, Kind, Result},
    http, invalid, json,
    lean::runtime::read_runtime,
    limits::CONTRACT,
    need,
    uint::U256,
};
use serde_json::{Value, json};
use std::{
    cell::{OnceCell, RefCell},
    collections::BTreeMap,
    path::PathBuf,
    sync::{OnceLock, mpsc},
    thread,
    time::{Duration, Instant},
};

/// Ethereum mainnet, four independent operators without registration. ETH_RPC_URL replaces them for contracts, and
/// ENS_RPC_URL for names.
pub const PUBLIC: [&str; 4] = [
    "https://ethereum-rpc.publicnode.com",
    "https://mainnet.gateway.tenderly.co",
    "https://ethereum.public.blockpi.network/v1/rpc/public",
    "https://eth-mainnet.public.blastapi.io",
];

/// The public service that this command reads contracts from.
static CHOSEN: OnceLock<&str> = OnceLock::new();

/// How often a read at a block is asked once more, if the service does not have the block there.
const AGAIN: u32 = 3;
/// The wait before each of these.
const PAUSE: Duration = Duration::from_millis(250);
/// All such waits of one command end this long after the first such answer.
const PATIENCE: Duration = Duration::from_secs(3);

/// What to check: a contract on the chain, or a file with runtime bytecode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    Address(String),
    File(PathBuf),
}

/// A nonempty environment variable.
pub fn endpoint(name: &str) -> Option<String> {
    std::env::var_os(name).map(|url| url.to_string_lossy().into_owned()).filter(|url| !url.is_empty())
}

/// The first service that answers. One command reads every contract there, so that all of it is one chain.
pub fn public() -> Result<&'static str> {
    match CHOSEN.get() {
        Some(url) => Ok(url),
        None => first(&PUBLIC, exchange).map(|url| *CHOSEN.get_or_init(|| url)),
    }
}

fn first<'a>(urls: &[&'a str], ask: impl Fn(&str, &str, Value) -> Result<Value>) -> Result<&'a str> {
    urls.iter().find(|url| ask(url, CHAIN_ID, json!([])).is_ok_and(|chain| chain == "0x1")).copied().ok_or_else(|| {
        invalid!("No public Ethereum service answered. Try again or set ETH_RPC_URL to your own RPC endpoint")
    })
}

const CHAIN_ID: &str = "eth_chainId";

/// The chain ID of Ethereum mainnet.
const MAINNET: U256 = {
    let mut one = [0; 32];
    one[31] = 1;
    U256(one)
};

/// The time in which another service has to name the fork of the chain.
const OTHERS: Duration = Duration::from_secs(4);

/// What the quickest of these services says, or nothing if none of them says it in time.
fn quickest<T: Send + 'static>(
    urls: &[&'static str],
    time: Duration,
    ask: impl Fn(&str) -> Option<T> + Clone + Send + 'static,
) -> Option<T> {
    let (send, receive) = mpsc::channel();
    for &url in urls {
        let (send, ask) = (send.clone(), ask.clone());
        // The thread of a silent service ends with the command.
        let _ = thread::Builder::new().spawn(move || send.send(ask(url)));
    }
    // Without this sender the wait ends as soon as every service has failed.
    drop(send);
    let began = Instant::now();
    loop {
        match receive.recv_timeout(time.saturating_sub(began.elapsed())) {
            Ok(None) => {}
            Ok(said) => return said,
            Err(_) => return None,
        }
    }
}

/// The fork that a chain runs now, out of the answer to `eth_config` (EIP-7910). It is the ID that nodes compare
/// with each other, 4 bytes in hex. An answer about another chain says nothing.
fn current(chain: U256, config: &Value) -> Option<String> {
    let current = &config["current"];
    let here = current["chainId"].as_str().filter(|id| quantity(id)).and_then(number) == Some(chain);
    current["forkId"].as_str().filter(|id| here && digits(id, 8)).map(str::to_ascii_lowercase)
}

/// How long a question to two services takes.
#[derive(Debug, Clone, Copy)]
pub struct Times {
    /// After so long without news, others are asked beside the silent ones.
    pub silent: Duration,
    /// How long the first answer waits for a second one, counted from the moment at which it came. After that it is as
    /// good as none, and the question ends. A slow network delays both answers and not only the second one, so the time
    /// before the first one does not count.
    pub alone: Duration,
    /// Counted from the start, the question ends then in any case.
    pub all: Duration,
}

/// What two public services say alike. Nothing signs what a service says, so one alone cannot make it up or leave it
/// out. Two are asked at the same time. The next one of the list takes the place of one that fails or is silent, and
/// nobody outvotes a different answer. `what` they are asked for is in the errors. The answers never are.
pub fn agreed<T: PartialEq + Send + 'static>(
    urls: &[&'static str],
    times: Times,
    what: &str,
    ask: impl Fn(&str) -> Result<T> + Clone + Send + 'static,
) -> Result<T> {
    let host = |url: &'static str| url.split('/').nth(2).unwrap_or(url);
    let (send, receive) = mpsc::channel();
    let (began, mut others) = (Instant::now(), urls.iter().copied());
    let (mut heard, mut open, mut missing) = (None::<(&str, T)>, 0, 2);
    let mut end = times.all;
    loop {
        let over = began.elapsed() >= end;
        for url in others.by_ref().take(if over { 0 } else { missing }) {
            let (send, ask) = (send.clone(), ask.clone());
            // The thread of a silent service ends with the command.
            let work = move || {
                let _ = send.send((url, ask(url)));
            };
            open += usize::from(thread::Builder::new().spawn(work).is_ok());
        }
        if open == 0 {
            break;
        }
        // Without any time left this still takes the answers that are here already.
        let left = end.saturating_sub(began.elapsed());
        missing = match receive.recv_timeout(if others.len() > 0 { left.min(times.silent) } else { left }) {
            Ok((url, Ok(said))) => {
                open -= 1;
                match &heard {
                    Some((_, same)) if *same == said => return Ok(said),
                    Some((other, _)) => {
                        return Err(invalid!("{} and {} gave different answers for {what}", host(other), host(url)));
                    }
                    None => {
                        heard = Some((url, said));
                        end = end.min(began.elapsed() + times.alone);
                    }
                }
                0
            }
            Ok((_, Err(_))) => {
                open -= 1;
                1
            }
            Err(_) if left.is_zero() => break,
            Err(_) => 2 - usize::from(heard.is_some()),
        };
    }
    Err(match heard {
        Some((url, _)) => {
            invalid!("Only {} gave {what}, and two public Ethereum services have to say the same", host(url))
        }
        None => invalid!("No public Ethereum service gave {what}. Set ENS_RPC_URL to use your own"),
    })
}

/// Name the preset service that was used. A configured address can hold a key, so never print that.
pub fn service() -> Option<&'static str> {
    CHOSEN.get().filter(|_| endpoint("ETH_RPC_URL").is_none())?.split('/').nth(2)
}

fn rpc(method: &str, params: Value) -> Result<Value> {
    match endpoint("ETH_RPC_URL") {
        Some(url) => exchange(&url, method, params),
        None => exchange(public()?, method, params),
    }
}

pub fn exchange(url: &str, method: &str, params: Value) -> Result<Value> {
    need!(
        url.starts_with("http://") || url.starts_with("https://"),
        "ETH_RPC_URL and ENS_RPC_URL must start with https:// or http://"
    );
    let limit = match method {
        "eth_getCode" => 4096 + 2 * CONTRACT,
        "eth_getBlockByNumber" => 1 << 20,
        "eth_config" => 1 << 16,
        _ => 4096,
    };
    let request = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params});
    result(method, json::parse(&http::post(url, &request, limit)?)?)
}

fn result(method: &str, mut answer: Value) -> Result<Value> {
    if let Some(error) = answer.get("error").and_then(Value::as_object) {
        // Name the reason, for example a refused call or a request limit. Never print control characters.
        return Err(match error.get("message") {
            None | Some(Value::Null) => invalid!("{method} failed"),
            Some(Value::String(text)) => {
                let kind = if behind(method, text) { Kind::Behind } else { Kind::Invalid };
                Error::new(kind, format!("{method} failed: {}", http::escaped(text, 100)))
            }
            Some(other) => invalid!("{method} failed: {}", http::escaped(&other.to_string(), 100)),
        });
    }
    let result = answer.get_mut("result").map(Value::take).unwrap_or_default();
    let object = matches!(method, "eth_getBlockByNumber" | "eth_config");
    let expected = if object { result.is_object() } else { result.is_string() };
    need!(answer["jsonrpc"] == "2.0" && answer["id"] == json!(1) && expected, "{method} failed");
    Ok(result)
}

/// Whether a service says that it does not have the block of a read, or not as part of its chain.
///
/// A public service is many machines. One names the newest block, and a moment later another one has not seen
/// that block or has not made it its head. geth then says "hash is not currently canonical" or "header for hash
/// not found". Other programs word it differently, so this takes every refusal that calls a block, a header or
/// a hash not canonical, not found or unknown. A block that the chain has left gets the same answers, and no wait
/// brings that one back.
///
/// Only the two reads at a block hash can be meant. Taking another refusal for one of these costs a few seconds
/// and no verdict: the read is asked again as it is.
fn behind(method: &str, said: &str) -> bool {
    let said = said.to_ascii_lowercase();
    let any = |words: &[&str]| words.iter().any(|word| said.contains(word));
    let lost = any(&["not currently canonical", "not canonical"])
        || any(&["not found", "not be found", "unknown"]) && any(&["block", "header", "hash"]);
    matches!(method, "eth_getCode" | "eth_getStorageAt") && lost
}

/// The time that one command has for questions that a service has to be asked again.
struct Waiting {
    pause: Duration,
    patience: Duration,
    /// When the first of these questions had to be asked again.
    since: OnceLock<Instant>,
}

impl Waiting {
    const fn new(pause: Duration, patience: Duration) -> Self {
        Self { pause, patience, since: OnceLock::new() }
    }

    /// Wait before the same question is asked again. False if that would take more time than the command has.
    fn pause(&self) -> bool {
        let over = self.since.get_or_init(Instant::now).elapsed() + self.pause > self.patience;
        if !over {
            thread::sleep(self.pause);
        }
        !over
    }
}

/// One request to the chain that a snapshot belongs to.
type Call<'a> = &'a dyn Fn(&str, Value) -> Result<Value>;

/// One request. If the service does not have the block there, the same request is sent again after a pause, a
/// few times. So an answer is always about the block that was asked for. The chain ID is asked for again after any
/// failure. A notice about a model needs it after Lean has run, and one lost answer must not cost that run.
fn patient(call: Call, waiting: &Waiting, method: &str, params: Value) -> Result<Value> {
    let mut left = AGAIN;
    loop {
        match call(method, params.clone()) {
            Err(err) if (err.kind == Kind::Behind || method == CHAIN_ID) && left > 0 && waiting.pause() => left -= 1,
            answer => return answer,
        }
    }
}

fn chain(method: &str, params: Value) -> Result<Value> {
    static BLOCKS: Waiting = Waiting::new(PAUSE, PATIENCE);
    if method == CHAIN_ID && endpoint("ETH_RPC_URL").is_none() {
        // A public service was chosen because it has named mainnet. Nothing else can come out of asking it again.
        return public().map(|_| json!("0x1"));
    }
    // Lean can run for minutes between two such questions, so each of them has its own time.
    let chain = Waiting::new(PAUSE, PATIENCE);
    patient(&|method, params| rpc(method, params), if method == CHAIN_ID { &chain } else { &BLOCKS }, method, params)
}

#[derive(Debug, Clone, Default)]
pub struct Snapshot {
    pub code: Vec<u8>,
    pub address: Option<String>,
    pub block: Option<String>,
    pub block_hash: Option<String>,
    /// The Unix time in the header of the block. None for a runtime file, and if the service names no time.
    pub time: Option<u64>,
    observed: RefCell<BTreeMap<String, U256>>,
    /// What `fork` has found out.
    fork: OnceCell<Option<String>>,
}

impl Snapshot {
    /// Runtime bytecode without a deployment.
    pub fn local(code: Vec<u8>) -> Self {
        Self { code, ..Self::default() }
    }

    /// source=runtime, or the block and the preset service that was used.
    pub fn provenance(&self) -> String {
        match (&self.block, service()) {
            (None, _) => "source=runtime".into(),
            (Some(block), None) => format!("block={block}"),
            (Some(block), Some(host)) => format!("block={block} rpc={host}"),
        }
    }

    /// Only chain sources reach here. Local expectations are never cached.
    pub fn observe(&self, source: &str) -> Result<U256> {
        self.observe_with(source, &chain)
    }

    fn observe_with(&self, source: &str, call: Call) -> Result<U256> {
        let address = self.address.as_deref().ok_or_else(|| invalid!("{source} requires a deployed address"))?;
        if let Some(value) = self.observed.borrow().get(source) {
            return Ok(*value);
        }
        let value = if source == "address" {
            number(address).ok_or_else(|| invalid!("Expected a 20-byte contract address"))?
        } else if source == "chainid" {
            let raw = call(CHAIN_ID, json!([]))?;
            raw.as_str().filter(|raw| quantity(raw)).and_then(number).ok_or_else(|| invalid!("Invalid RPC chain ID"))?
        } else if let Some(slot) = source.strip_prefix("storage:") {
            let at = U256::decimal(slot)?.hex();
            let raw = call("eth_getStorageAt", json!([address, at, selector(self.block_hash.as_deref())?]))?;
            raw.as_str()
                .filter(|raw| digits(raw, 64))
                .and_then(number)
                .ok_or_else(|| invalid!("Expected a 32-byte storage word for slot {slot}"))?
        } else {
            return Err(invalid!("Unknown observation"));
        };
        self.observed.borrow_mut().insert(source.into(), value);
        Ok(value)
    }

    /// The ID of the fork that the chain of this contract runs now, or None if no service names one. Many services do
    /// not know the question. For Ethereum mainnet the other public ones are asked then. They learn nothing about
    /// the contract, because the question names only the method.
    pub fn fork(&self) -> Option<String> {
        let others = || {
            let ask = |url: &str| current(MAINNET, &exchange(url, "eth_config", json!([])).ok()?);
            let used = CHOSEN.get().filter(|_| endpoint("ETH_RPC_URL").is_none());
            let left: Vec<_> = PUBLIC.into_iter().filter(|url| used != Some(url)).collect();
            quickest(&left, OTHERS, ask)
        };
        self.fork_with(&chain, &others)
    }

    fn fork_with(&self, call: Call, others: &dyn Fn() -> Option<String>) -> Option<String> {
        let ask = || {
            let chain = self.observe_with("chainid", call).ok()?;
            let own = call("eth_config", json!([])).ok().and_then(|config| current(chain, &config));
            own.or_else(|| if chain == MAINNET { others() } else { None })
        };
        self.fork.get_or_init(ask).clone()
    }

    /// The address in the slot of a source like code:SLOT. Refuse truncation, packed pointers and self-links.
    pub fn dependency(&self, source: &str) -> Result<String> {
        self.dependency_with(source, &chain)
    }

    fn dependency_with(&self, source: &str, call: Call) -> Result<String> {
        let slot = source.strip_prefix("code:").unwrap_or(source);
        let value = self.observe_with(&format!("storage:{slot}"), call)?;
        need!(
            value != U256::ZERO && value.0[..12] == [0; 12] && Some(value) != self.address.as_deref().and_then(number),
            "Expected a nonzero, distinct implementation address"
        );
        Ok(format!("0x{}", content::hex(&value.0[12..])))
    }

    /// Read a related deployment at this exact block, never at a new head.
    pub fn at(&self, address: &str) -> Result<Snapshot> {
        let found = deployed(address, self.block.as_deref(), self.block_hash.as_deref(), &chain)?;
        Ok(Snapshot { time: self.time, fork: self.fork.clone(), ..found })
    }
}

pub fn subject(target: &Target) -> Result<Snapshot> {
    match target {
        Target::File(path) => Ok(Snapshot::local(read_runtime(path)?)),
        Target::Address(address) => latest(address, &chain),
    }
}

fn latest(address: &str, call: Call) -> Result<Snapshot> {
    validate(address)?;
    let read = || {
        let head = call("eth_getBlockByNumber", json!(["latest", false]))?;
        let found = deployed(address, head["number"].as_str(), head["hash"].as_str(), call)?;
        // The time is in the same header as the hash. Only a notice about the model of a rule asks for it.
        let time = head["timestamp"].as_str().filter(|time| quantity(time));
        Ok::<_, Error>(Snapshot { time: time.and_then(|time| u64::from_str_radix(&time[2..], 16).ok()), ..found })
    };
    // The service does not have the block that it named, also after the waits of `patient`. Nothing else was read
    // at that block, so the one that is newest now serves as well. This happens once.
    read().or_else(|err| if err.kind == Kind::Behind { read() } else { Err(err) })
}

fn deployed(address: &str, block: Option<&str>, hash: Option<&str>, call: Call) -> Result<Snapshot> {
    validate(address)?;
    let code = call("eth_getCode", json!([address, selector(hash)?]))?;
    if code == "0x" {
        let hint = " on Ethereum mainnet. Set ETH_RPC_URL for another chain";
        let place = if endpoint("ETH_RPC_URL").is_some() { "" } else { hint };
        return Err(invalid!("No deployed code at this address{place}"));
    }
    let code = runtime(code.as_str().unwrap_or_default())?;
    need!(block.is_some_and(quantity), "Invalid RPC block number");
    Ok(Snapshot {
        code,
        address: Some(address.into()),
        block: block.map(String::from),
        block_hash: hash.map(String::from),
        time: None,
        observed: RefCell::default(),
        fork: OnceCell::new(),
    })
}

/// Runtime code as a service returns it.
fn runtime(text: &str) -> Result<Vec<u8>> {
    text.strip_prefix("0x")
        .and_then(|digits| content::unhex(digits.as_bytes()))
        .filter(|code| (1..=CONTRACT).contains(&code.len()))
        .ok_or_else(|| invalid!("Expected 1–{CONTRACT} bytes of runtime code"))
}

fn validate(address: &str) -> Result {
    need!(digits(address, 40), "Expected a 20-byte contract address");
    Ok(())
}

/// Ask for a block by its hash, and only while it belongs to the chain.
fn selector(hash: Option<&str>) -> Result<Value> {
    let hash = hash.filter(|hash| digits(hash, 64)).ok_or_else(|| invalid!("Invalid RPC block hash"))?;
    Ok(json!({"blockHash": hash, "requireCanonical": true}))
}

/// 0x and exactly this many hex digits.
pub fn digits(text: &str, count: usize) -> bool {
    text.strip_prefix("0x").is_some_and(|hex| hex.len() == count && hex.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// A number in the RPC notation, up to 256 bits without leading zeros.
fn quantity(text: &str) -> bool {
    (3..=66).contains(&text.len()) && digits(text, text.len() - 2) && (text == "0x0" || !text.starts_with("0x0"))
}

fn number(text: &str) -> Option<U256> {
    U256::from_hex(text.strip_prefix("0x")?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        http::testing::{answer, serve},
        sys::TempDir,
    };
    use std::{
        cell::Cell,
        net::TcpListener,
        sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
        },
    };

    const ADDRESS: &str = "0x00000000000000000000000000000000000000aA";
    const HASH: &str = "0x0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a";
    const NEWER: &str = "0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b";
    /// What geth says about a block that it does not have as part of its chain.
    const LOST: &str = "hash is not currently canonical";

    fn refusal(method: &str, said: &str) -> Error {
        result(method, json!({"error": {"code": -32000, "message": said}})).unwrap_err()
    }

    /// Pauses that take no time, and room for many of them.
    fn waiting() -> Waiting {
        Waiting::new(Duration::from_millis(1), Duration::from_secs(60))
    }

    fn snapshot() -> Snapshot {
        let call = |method: &str, _| Ok(json!(if method == "eth_getCode" { "0x6001" } else { "" }));
        deployed(ADDRESS, Some("0x10"), Some(HASH), &call).unwrap()
    }

    #[test]
    fn answers() {
        let good = json!({"jsonrpc": "2.0", "id": 1, "result": "0x1"});
        assert_eq!(result("eth_call", good.clone()).unwrap(), "0x1");
        for (key, value) in [
            ("id", json!(true)),
            ("id", json!("1")),
            ("id", json!(1.0)),
            ("id", json!(2)),
            ("jsonrpc", json!(2.0)),
            ("jsonrpc", Value::Null),
            ("result", json!(1)),
            ("result", json!({})),
            ("result", Value::Null),
            ("error", json!({})),
        ] {
            let mut bad = good.clone();
            bad[key] = value;
            assert_eq!(result("eth_call", bad.clone()).unwrap_err().text, "eth_call failed", "{bad}");
        }
        for bad in [json!([]), json!("0x1"), json!({}), Value::Null] {
            assert!(result("eth_call", bad).is_err());
        }
        for method in ["eth_getBlockByNumber", "eth_config"] {
            assert!(result(method, good.clone()).is_err());
            assert!(result(method, json!({"jsonrpc": "2.0", "id": 1, "result": {}})).is_ok());
        }
        let refused = |message: &str| result("eth_call", json!({"error": {"message": message}})).unwrap_err().text;
        assert_eq!(refused("execution reverted"), "eth_call failed: execution reverted");
        assert_eq!(refused("\n\u{1b}[2JPASS"), "eth_call failed: \\n\\x1b[2JPASS");
        assert_eq!(refused(&"\n".repeat(999)).len(), "eth_call failed: ".len() + 100);
    }

    #[test]
    fn requests() {
        let reply = |body: &[u8]| answer("200 OK", "", body);
        let code = format!(r#"{{"jsonrpc":"2.0","id":1,"result":"0x{}"}}"#, "ff".repeat(CONTRACT));
        let (address, asked) = serve(vec![
            reply(code.as_bytes()),
            reply(code.as_bytes()),
            reply(b"{"),
            reply(&[b' '; 4097]),
            reply(&[0xff]),
        ]);
        let ask = |method: &str| exchange(&format!("http://{address}"), method, json!([ADDRESS]));
        assert_eq!(runtime(ask("eth_getCode").unwrap().as_str().unwrap()).unwrap(), [255; CONTRACT]);
        for reason in ["Oversized RPC response", "Invalid JSON", "Oversized RPC response", "Invalid JSON"] {
            assert!(ask("eth_chainId").unwrap_err().text.starts_with(reason));
        }
        let first = asked.recv().unwrap();
        let sent = json::parse(first.split_once("\r\n\r\n").unwrap().1.as_bytes()).unwrap();
        assert_eq!(sent, json!({"jsonrpc": "2.0", "id": 1, "method": "eth_getCode", "params": [ADDRESS]}));
        for bad in ["file:///etc/passwd", "node.example", "ws://node"] {
            assert!(exchange(bad, "eth_chainId", json!([])).unwrap_err().text.contains("must start with"));
        }
    }

    /// So long that a busy machine is not taken for a silent service.
    const SHORT: Duration = Duration::from_millis(500);

    /// Four services with these answers to one question. None takes the connection and says nothing. Returns what two
    /// of them say alike, how long that took, and how many were asked.
    fn two(answers: [Option<Vec<u8>>; 4]) -> (Result<String>, Duration, usize) {
        let mut asked = vec![];
        let urls = answers.map(|answer| {
            // This listener is never closed, so that a silent service is not one that refuses.
            let (address, requests) = match answer {
                Some(answer) => serve(vec![answer]),
                None => {
                    let listener = Box::leak(Box::new(TcpListener::bind("127.0.0.1:0").unwrap()));
                    (listener.local_addr().unwrap().to_string(), mpsc::channel().1)
                }
            };
            asked.push(requests);
            &*format!("http://{address}/secret-key").leak()
        });
        let count = Arc::new(AtomicUsize::new(0));
        let counter = count.clone();
        let ask = move |url: &str| {
            counter.fetch_add(1, Ordering::SeqCst);
            Ok(exchange(url, "eth_call", json!([]))?.as_str().unwrap_or_default().to_string())
        };
        let times = Times { silent: SHORT, alone: SHORT * 3, all: SHORT * 5 };
        let began = Instant::now();
        let said = agreed(&urls, times, "the record", ask);
        // The errors name the hosts, which are A to D here.
        let said = said.map_err(|err| {
            let name = |text: String, (url, name)| text.replace(str::split(url, '/').nth(2).unwrap(), name);
            invalid!("{}", urls.into_iter().zip(["A", "B", "C", "D"]).fold(err.text, name))
        });
        (said, began.elapsed(), count.load(Ordering::SeqCst))
    }

    #[test]
    fn two_services_have_to_say_the_same() {
        let say = |text: &str| {
            let body = json!({"jsonrpc": "2.0", "id": 1, "result": text}).to_string();
            Some(answer("200 OK", "", body.as_bytes()))
        };
        let down = || Some(answer("503 Service Unavailable", "", b""));
        let failed = |answers| {
            let (said, time, asked) = two(answers);
            (said.unwrap_err().text, time, asked)
        };
        // An empty text needs two services like every other one, and the others are left alone.
        for text in ["root", ""] {
            let (said, _, asked) = two([say(text), say(text), down(), down()]);
            assert_eq!((said.unwrap(), asked), (text.into(), 2));
            // The next one of the list takes the place of one that is down.
            let (said, _, asked) = two([down(), say(text), say(text), say("other")]);
            assert_eq!((said.unwrap(), asked), (text.into(), 3));
            let (said, _, asked) = two([down(), down(), say(text), say(text)]);
            assert_eq!((said.unwrap(), asked), (text.into(), 4));
            // It also takes the place of one that is silent, and nobody waits for that one.
            assert_eq!(two([None, say(text), say(text), down()]).0.unwrap(), text);
            assert_eq!(two([None, None, say(text), say(text)]).0.unwrap(), text);
        }
        // Nobody outvotes a different answer. The message has no answer and no more of an address than its host.
        for (one, other) in [("root", "other"), ("root", ""), ("", "root")] {
            let (said, _, asked) = failed([say(one), say(other), say(one), say(one)]);
            let both = ["A and B", "B and A"].map(|both| format!("{both} gave different answers for the record"));
            assert!(both.contains(&said) && asked == 2, "{said}");
        }
        let (said, ..) = failed([down(), say("root"), say("other"), say("root")]);
        assert!(said.ends_with(" gave different answers for the record") && !said.contains(['A', 'D']), "{said}");
        // One answer alone is a failure of its own, also an empty one. It does not wait long for a second one.
        let alone = "Only C gave the record, and two public Ethereum services have to say the same";
        assert_eq!(failed([down(), down(), say(""), down()]).0, alone);
        let (said, time, asked) = failed([None, down(), say("root"), None]);
        assert_eq!((said.as_str(), asked), (alone, 4));
        assert!((SHORT * 3..SHORT * 5).contains(&time), "{time:?}");
        // Without any answer it takes longer, because the network can be slow. It ends all the same.
        let nobody = "No public Ethereum service gave the record. Set ENS_RPC_URL to use your own";
        assert_eq!(failed([down(), down(), down(), down()]).0, nobody);
        let (said, time, _) = failed([None, None, None, None]);
        assert!(said == nobody && time >= SHORT * 5, "{said} {time:?}");
    }

    /// A slow network delays the first answer as much as the second one, and has not failed.
    #[test]
    fn a_first_answer_that_is_late_has_time_for_a_second_one() {
        let ask = |delays: [Duration; 2], times: Times| {
            let ask = move |url: &str| {
                thread::sleep(delays[usize::from(url.contains('b'))]);
                Ok(())
            };
            let began = Instant::now();
            (agreed(&["https://a/", "https://b/"], times, "the record", ask).map_err(|err| err.text), began.elapsed())
        };
        let times = Times { silent: SHORT, alone: SHORT, all: SHORT * 20 };
        assert_eq!(ask([SHORT * 3 / 2, SHORT * 7 / 4], times).0, Ok(()));
        // The second one does not have more time than that, and never more than the question.
        let only = Err("Only a gave the record, and two public Ethereum services have to say the same".to_string());
        let (said, time) = ask([SHORT * 2, SHORT * 12], times);
        assert!(said == only && (SHORT * 3..SHORT * 10).contains(&time), "{said:?} {time:?}");
        let (said, time) = ask([SHORT * 2, SHORT * 12], Times { alone: SHORT * 20, all: SHORT * 3, ..times });
        assert!(said == only && (SHORT * 3..SHORT * 10).contains(&time), "{said:?} {time:?}");
    }

    /// This thread holds up the program when the third service is about to be asked, as a busy machine can.
    struct Busy(Arc<AtomicUsize>);

    impl Clone for Busy {
        fn clone(&self) -> Self {
            if self.0.fetch_add(1, Ordering::SeqCst) == 2 {
                thread::sleep(SHORT * 4);
            }
            Self(self.0.clone())
        }
    }

    #[test]
    fn answers_that_are_here_count_also_when_the_time_is_over() {
        let busy = Busy(Arc::default());
        let ask = move |url: &str| {
            let _ = &busy;
            thread::sleep(if url.contains('c') { SHORT * 100 } else { SHORT * 2 });
            Ok(url.len())
        };
        let times = Times { silent: SHORT, alone: SHORT, all: SHORT * 3 };
        assert_eq!(agreed(&["https://a/", "https://b/", "https://c/"], times, "the record", ask), Ok(10));
    }

    #[test]
    fn the_first_public_service_on_mainnet_serves_the_command() {
        let asked = RefCell::new(vec![]);
        let ask = |url: &str, method: &str, _| {
            asked.borrow_mut().push(url.to_string());
            match (url, method) {
                ("a", _) => Err(invalid!("down")),
                ("b", _) => Ok(json!("0x5")),
                (_, "eth_chainId") => Ok(json!("0x1")),
                _ => panic!("another method"),
            }
        };
        assert_eq!(first(&["a", "b", "c", "d"], ask).unwrap(), "c");
        assert_eq!(*asked.borrow(), ["a", "b", "c"]);
        assert!(first(&["a", "b"], ask).unwrap_err().text.starts_with("No public Ethereum service answered"));
    }

    #[test]
    fn deployments() {
        let calls = RefCell::new(vec![]);
        let run = |target: &str, number: Value, hash: Value, code: &str| {
            calls.borrow_mut().clear();
            latest(target, &|method, params| {
                calls.borrow_mut().push((method.to_string(), params));
                Ok(match method {
                    "eth_getBlockByNumber" => json!({"number": number, "hash": hash}),
                    "eth_getCode" => json!(code),
                    _ => panic!("{method}"),
                })
            })
        };
        let found = run(ADDRESS, json!("0x10"), json!(HASH), "0x00ff").unwrap();
        assert_eq!((&found.code[..], found.address.as_deref()), (&[0, 255][..], Some(ADDRESS)));
        assert_eq!((found.block.as_deref(), found.block_hash.as_deref()), (Some("0x10"), Some(HASH)));
        assert_eq!(found.provenance(), "block=0x10");
        let pinned = json!([ADDRESS, {"blockHash": HASH, "requireCanonical": true}]);
        let head = ("eth_getBlockByNumber".to_string(), json!(["latest", false]));
        assert_eq!(*calls.borrow(), [head, ("eth_getCode".to_string(), pinned)]);
        for (number, hash, code) in [
            (json!("0x010"), json!(HASH), "0x00"),
            (json!("0x"), json!(HASH), "0x00"),
            (json!(16), json!(HASH), "0x00"),
            (Value::Null, json!(HASH), "0x00"),
            (json!("0x10"), json!(&HASH[..65]), "0x00"),
            (json!("0x10"), Value::Null, "0x00"),
            (json!("0x10"), json!(HASH), "0x"),
            (json!("0x10"), json!(HASH), "0x0"),
            (json!("0x10"), json!(HASH), "00"),
            (json!("0x10"), json!(HASH), "0x+1"),
        ] {
            assert!(run(ADDRESS, number.clone(), hash.clone(), code).is_err(), "{number} {hash} {code}");
        }
        for bad in [
            "",
            "0x",
            &ADDRESS[2..],
            &ADDRESS[..41],
            &format!("{ADDRESS}0"),
            "0x+0000000000000000000000000000000000000aa",
        ] {
            assert!(run(bad, json!("0x10"), json!(HASH), "0x00").is_err(), "{bad}");
            assert!(calls.borrow().is_empty());
        }
    }

    #[test]
    fn a_service_says_that_it_lacks_the_block() {
        let digits = &HASH[2..];
        for said in [
            LOST.to_string(),
            "header for hash not found".into(),
            format!("hash {digits} is not currently canonical"),
            format!("block {digits} not found"),
            format!("block not found: canonical hash {HASH}"),
            format!("Block {HASH} could not be found"),
            format!("{HASH} is not canonical"),
            "Unknown block".into(),
        ] {
            for method in ["eth_getCode", "eth_getStorageAt"] {
                let err = refusal(method, &said);
                assert_eq!((err.kind, err.text), (Kind::Behind, format!("{method} failed: {said}")));
            }
            // Only a read at a block hash is asked again.
            for method in ["eth_getBlockByNumber", "eth_chainId", "eth_call"] {
                assert_eq!(refusal(method, &said).kind, Kind::Invalid, "{method}: {said}");
            }
        }
        for said in [
            "execution reverted",
            "Method not found",
            "the method eth_getCode does not exist/is not available",
            "invalid argument 1: blockHash is not supported",
            "rate limit exceeded",
            "",
        ] {
            assert_eq!(refusal("eth_getCode", said).kind, Kind::Invalid, "{said}");
        }
        let odd = result("eth_getCode", json!({"error": {"message": [LOST]}})).unwrap_err();
        assert_eq!(odd.kind, Kind::Invalid);
    }

    #[test]
    fn a_read_is_asked_again_at_its_block() {
        let (asked, fails) = (RefCell::new(vec![]), Cell::new(0));
        let call = |method: &str, params: Value| {
            asked.borrow_mut().push((method.to_string(), params));
            if fails.get() == 0 {
                return Ok(json!("0x6001"));
            }
            fails.set(fails.get() - 1);
            Err(refusal(method, LOST))
        };
        let pinned = json!([ADDRESS, {"blockHash": HASH, "requireCanonical": true}]);
        let read = |failures: u32, waiting: &Waiting| {
            fails.set(failures);
            let answer = patient(&call, waiting, "eth_getCode", pinned.clone());
            let asks = asked.take();
            // The same question each time: nothing else can be the answer to it.
            assert!(asks.iter().all(|ask| *ask == ("eth_getCode".to_string(), pinned.clone())));
            (answer.map_err(|err| err.kind), asks.len())
        };
        for (failures, asks) in [(0, 1), (1, 2), (3, 4)] {
            assert_eq!(read(failures, &waiting()), (Ok(json!("0x6001")), asks));
        }
        assert_eq!(read(4, &waiting()), (Err(Kind::Behind), 4));
        assert_eq!(read(99, &waiting()), (Err(Kind::Behind), 4));
        // Any other refusal stands at once.
        let refused = |method: &str, _| Err(refusal(method, "execution reverted"));
        let count = Cell::new(0);
        let counted = |method: &str, params: Value| {
            count.set(count.get() + 1);
            refused(method, params)
        };
        assert_eq!(patient(&counted, &waiting(), "eth_getCode", pinned.clone()).unwrap_err().kind, Kind::Invalid);
        assert_eq!(count.get(), 1);
        // All reads of a command share its time for this. A pause that would end after it is not begun.
        let short = Waiting::new(Duration::from_millis(40), Duration::from_millis(100));
        let started = Instant::now();
        let (answer, asks) = read(99, &short);
        assert!(answer.is_err() && (1..=3).contains(&asks), "{asks}");
        thread::sleep(Duration::from_millis(100));
        assert_eq!(read(99, &short), (Err(Kind::Behind), 1));
        assert_eq!(read(1, &short), (Err(Kind::Behind), 1));
        assert!(started.elapsed() < Duration::from_secs(5));
        let none = Waiting::new(Duration::from_millis(2), Duration::from_millis(1));
        assert_eq!(read(1, &none), (Err(Kind::Behind), 1));
        // The real one: three more questions for a read, and three seconds for a command.
        assert_eq!((AGAIN, PAUSE * AGAIN < PATIENCE, PATIENCE), (3, true, Duration::from_secs(3)));
    }

    #[test]
    fn the_chain_is_asked_for_again_after_any_failure() {
        let count = Cell::new(0);
        let ask = |failures: u32| {
            count.set(0);
            let call = |method: &str, _| {
                count.set(count.get() + 1);
                if count.get() > failures { Ok(json!("0x1")) } else { Err(invalid!("{method} got no answer")) }
            };
            let answer = patient(&call, &waiting(), CHAIN_ID, json!([]));
            (answer.map_err(|err| err.text), count.get())
        };
        for (failures, asks) in [(0, 1), (1, 2), (3, 4)] {
            assert_eq!(ask(failures), (Ok(json!("0x1")), asks));
        }
        // A service that never names its chain gets no other name for it.
        assert_eq!(ask(99), (Err("eth_chainId got no answer".into()), 4));
    }

    #[test]
    fn a_lost_block_is_given_up_for_the_newest_once() {
        let calls = RefCell::new(vec![]);
        // The blocks that the service names as its newest, one after the other, and those that it then lacks.
        let run = |heads: &[&str], lost: &[&str], code: &str| {
            calls.borrow_mut().clear();
            let named = Cell::new(0);
            latest(ADDRESS, &|method, params| {
                let hash = params[1]["blockHash"].as_str().unwrap_or_default().to_string();
                calls.borrow_mut().push((method.to_string(), hash.clone()));
                match method {
                    "eth_getBlockByNumber" => {
                        named.set(named.get() + 1);
                        Ok(json!({"number": format!("0x{:x}", 15 + named.get()), "hash": heads[named.get() - 1]}))
                    }
                    "eth_getCode" if lost.contains(&&hash[..]) => Err(refusal(method, LOST)),
                    "eth_getCode" => Ok(json!(code)),
                    _ => panic!("{method}"),
                }
            })
        };
        let asked = |hashes: &[&str]| {
            let head = ("eth_getBlockByNumber".to_string(), String::new());
            hashes.iter().flat_map(|hash| [head.clone(), ("eth_getCode".to_string(), hash.to_string())]).collect()
        };
        let found = run(&[HASH, NEWER], &[HASH], "0x00ff").unwrap();
        assert_eq!((found.block.as_deref(), found.block_hash.as_deref()), (Some("0x11"), Some(NEWER)));
        assert_eq!((&found.code[..], &*calls.borrow()), (&[0, 255][..], &asked(&[HASH, NEWER])));
        // The service may name the same block again. Then it is asked there once more.
        let found = run(&[HASH, HASH], &[], "0x00ff").unwrap();
        assert_eq!((found.block.as_deref(), &*calls.borrow()), (Some("0x10"), &asked(&[HASH])));
        // No third block, and no second one after another kind of error.
        assert_eq!(run(&[HASH, NEWER], &[HASH, NEWER], "0x00ff").unwrap_err().kind, Kind::Behind);
        assert_eq!(*calls.borrow(), asked(&[HASH, NEWER]));
        assert!(run(&[HASH, NEWER], &[], "0x").unwrap_err().text.starts_with("No deployed code"));
        assert_eq!(*calls.borrow(), asked(&[HASH]));
    }

    #[test]
    fn every_read_of_a_snapshot_is_at_one_block() {
        let reply = |body: String| answer("200 OK", "", body.as_bytes());
        let head = |number: &str, hash: &str| {
            reply(format!(r#"{{"jsonrpc":"2.0","id":1,"result":{{"number":"{number}","hash":"{hash}"}}}}"#))
        };
        let lost = || reply(format!(r#"{{"jsonrpc":"2.0","id":1,"error":{{"code":-32000,"message":"{LOST}"}}}}"#));
        let value = |text: &str| reply(format!(r#"{{"jsonrpc":"2.0","id":1,"result":"{text}"}}"#));
        let word = format!("0x{:064x}", 7);
        // One machine names a block that no other one gets to see. The next block reaches them late.
        let (address, asked) = serve(vec![
            head("0x10", HASH),
            lost(),
            lost(),
            lost(),
            lost(),
            head("0x11", NEWER),
            lost(),
            value("0x6001"),
            lost(),
            lost(),
            value(&word),
        ]);
        let (url, waiting) = (format!("http://{address}"), waiting());
        let ask = |method: &str, params: Value| exchange(&url, method, params);
        let call = |method: &str, params: Value| patient(&ask, &waiting, method, params);
        let snapshot = latest(ADDRESS, &call).unwrap();
        assert_eq!((&snapshot.code[..], snapshot.block.as_deref()), (&[0x60, 1][..], Some("0x11")));
        assert_eq!(snapshot.block_hash.as_deref(), Some(NEWER));
        assert_eq!(snapshot.observe_with("storage:1", &call).unwrap(), U256::from(7));
        let sent: Vec<_> = asked
            .try_iter()
            .map(|request| {
                let sent = json::parse(request.split_once("\r\n\r\n").unwrap().1.as_bytes()).unwrap();
                let block = sent["params"].as_array().unwrap().last().unwrap()["blockHash"].as_str();
                (sent["method"].as_str().unwrap().to_string(), block.unwrap_or_default().to_string())
            })
            .collect();
        let read = |method: &str, hash: &str, times| vec![(method.to_string(), hash.to_string()); times];
        let expected = [
            read("eth_getBlockByNumber", "", 1),
            read("eth_getCode", HASH, 4),
            read("eth_getBlockByNumber", "", 1),
            read("eth_getCode", NEWER, 2),
            read("eth_getStorageAt", NEWER, 3),
        ];
        assert_eq!(sent, expected.concat());
    }

    /// The answer to eth_config for this chain and fork, with more in it than is read.
    fn config(chain: &str, fork: &str) -> Value {
        json!({
            "current": {"activationTime": 1767747671, "blobSchedule": null, "chainId": chain, "forkId": fork},
            "next": {"activationTime": 1800974423, "chainId": chain, "forkId": "0xb58019c7"},
        })
    }

    #[test]
    fn the_fork_of_a_chain() {
        assert_eq!(current(MAINNET, &config("0x1", "0x07c9462e")).as_deref(), Some("0x07c9462e"));
        assert_eq!(current(MAINNET, &config("0x1", "0x07C9462E")).as_deref(), Some("0x07c9462e"));
        for wrong in ["", "0x", "0x7c9462e", "0x007c9462e", "07c9462e", "0x07c9462g", "0x07c9462\u{e9}"] {
            assert_eq!(current(MAINNET, &config("0x1", wrong)), None, "{wrong}");
        }
        // About another chain, or about none.
        for chain in ["0xa4b1", "1", "0x01", "", "0x"] {
            assert_eq!(current(MAINNET, &config(chain, "0x07c9462e")), None, "{chain}");
        }
        for wrong in [json!({}), json!({"current": null}), json!({"current": "0x1"}), json!({"next": {}})] {
            assert_eq!(current(MAINNET, &wrong), None, "{wrong}");
        }
    }

    #[test]
    fn another_service_names_the_fork_of_mainnet_only() {
        // The service of the user has this chain ID, and knows eth_config or not. How often is each side asked?
        let ask = |chain: &'static str, own: Option<Value>, other: Option<&str>| {
            let (inside, outside) = (Cell::new(0), Cell::new(0));
            let call = |method: &str, params: Value| {
                if method == "eth_chainId" {
                    return Ok(json!(chain));
                }
                assert_eq!((method, params), ("eth_config", json!([])));
                inside.set(inside.get() + 1);
                own.clone().ok_or_else(|| refusal("eth_config", "the method does not exist"))
            };
            let others = || {
                outside.set(outside.get() + 1);
                other.map(String::from)
            };
            let snapshot = snapshot();
            let fork = snapshot.fork_with(&call, &others);
            // The answer is kept, also if it is none.
            assert_eq!(snapshot.fork_with(&call, &others), fork);
            (fork, inside.get(), outside.get())
        };
        let fork = |id: &str| Some(id.to_string());
        assert_eq!(ask("0x1", Some(config("0x1", "0x07c9462e")), Some("0x00000000")), (fork("0x07c9462e"), 1, 0));
        assert_eq!(ask("0x1", None, Some("0x07c9462e")), (fork("0x07c9462e"), 1, 1));
        assert_eq!(ask("0x1", Some(json!({})), Some("0x07c9462e")), (fork("0x07c9462e"), 1, 1));
        assert_eq!(ask("0x1", None, None), (None, 1, 1));
        // The public services know mainnet and nothing else.
        assert_eq!(ask("0xa4b1", Some(config("0xa4b1", "0x92f58d00")), None), (fork("0x92f58d00"), 1, 0));
        assert_eq!(ask("0xa4b1", None, Some("0x07c9462e")), (None, 1, 0));
        // A runtime file is on no chain.
        let none = |_: &str, _: Value| -> Result<Value> { panic!("nobody is asked") };
        assert_eq!(Snapshot::local(vec![0]).fork_with(&none, &|| panic!("nobody is asked")), None);
    }

    #[test]
    fn the_quickest_service_answers() {
        let ask = |url: &str| {
            let (wait, said) = url.split_once(' ').unwrap();
            thread::sleep(Duration::from_millis(wait.parse().unwrap()));
            (said != "none").then(|| said.to_string())
        };
        let quick = |urls: &[&'static str], time| quickest(urls, Duration::from_millis(time), ask);
        assert_eq!(quick(&["9000 late", "20 b", "0 none"], 5000).as_deref(), Some("b"));
        // Nobody waits for more than all answers, or longer than the time.
        let began = Instant::now();
        assert_eq!(quick(&["0 none", "10 none"], 60_000), None);
        assert_eq!(quick(&["9000 late"], 50), None);
        assert_eq!(quick(&[], 60_000), None);
        assert!(began.elapsed() < Duration::from_secs(5), "{:?}", began.elapsed());
    }

    #[test]
    fn runtimes() {
        let full = format!("0x{}", "00".repeat(CONTRACT));
        assert_eq!(runtime(&full).unwrap().len(), CONTRACT);
        for bad in ["0x", "0x1", "00", "0x0 0", "0xzz", "", &format!("{full}00")] {
            assert!(runtime(bad).is_err());
        }
        let folder = TempDir::new().unwrap();
        let path = folder.path().join("runtime.hex");
        std::fs::write(&path, format!("{full}\r\n")).unwrap();
        let local = subject(&Target::File(path)).unwrap();
        assert_eq!((local.code.len(), local.provenance()), (CONTRACT, "source=runtime".into()));
        assert_eq!(local.observe("address").unwrap_err().text, "address requires a deployed address");
        assert!(local.dependency("code:0").is_err() && local.at(ADDRESS).is_err());
    }

    #[test]
    fn observations_are_read_once() {
        let (snapshot, count) = (snapshot(), Cell::new(0));
        let word = format!("0x{:064x}", 7);
        let call = |method: &str, params: Value| {
            count.set(count.get() + 1);
            Ok(match method {
                "eth_chainId" => json!("0x2105"),
                "eth_getStorageAt" => {
                    assert_eq!(params, json!([ADDRESS, "0x100", {"blockHash": HASH, "requireCanonical": true}]));
                    json!(word)
                }
                _ => panic!("{method}"),
            })
        };
        for _ in 0..2 {
            for (source, value) in [("address", 0xaa), ("chainid", 0x2105), ("storage:256", 7)] {
                assert_eq!(snapshot.observe_with(source, &call).unwrap(), U256::from(value));
            }
        }
        assert_eq!(count.get(), 2);
        for bad in ["storage:-1", "storage:01", "storage:", "wallet:a", "code:0", ""] {
            assert!(snapshot.observe_with(bad, &call).is_err(), "{bad}");
        }
        assert_eq!(count.get(), 2);
        for (source, bad) in [
            ("storage:1", json!("0x7")),
            ("storage:1", json!(&word[2..])),
            ("storage:1", json!(format!("{word}0"))),
            ("storage:1", json!(7)),
            ("chainid", json!("0x01")),
            ("chainid", json!("0x")),
            ("chainid", json!(format!("0x1{}", "0".repeat(64)))),
        ] {
            assert!(super::tests::snapshot().observe_with(source, &|_, _| Ok(bad.clone())).is_err(), "{source} {bad}");
        }
    }

    #[test]
    fn dependencies() {
        let read = |word: String| snapshot().dependency_with("code:3", &|_, _| Ok(json!(format!("0x{word:0>64}"))));
        assert_eq!(read("Bb".into()).unwrap(), format!("0x{:0>40}", "bb"));
        assert_eq!(read("f".repeat(40)).unwrap(), format!("0x{}", "f".repeat(40)));
        for bad in ["0".into(), "aa".into(), format!("1{}", "0".repeat(40)), format!("1{:0>63}", "bb")] {
            assert_eq!(read(bad).unwrap_err().text, "Expected a nonzero, distinct implementation address");
        }
    }
}
