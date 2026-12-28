//! Look up the one record of a domain: a DNSLink under etho.<domain>, or a text record of an ENS name. It names the
//! document of a publisher. Never follow offchain redirects.
use crate::{
    dnssec::{self, Status},
    ens::{self, Said},
    error::Result,
    ethereum::{self, Times},
    invalid, ipfs, need, publisher, sys,
};
use serde_json::{Value, json};
use std::{
    fmt::Display,
    net::IpAddr,
    process::Command,
    sync::{Arc, mpsc},
    thread,
    time::{Duration, Instant},
};

/// What stands before the CID of a document in the text record of an ENS name.
const IPFS: &str = "ipfs://";
const PUBLIC_DNS: &str = "1.1.1.1";
const TIMEOUT: Duration = Duration::from_secs(12);
/// How long the resolver of the user has alone in a lookup for notices before a public one is asked beside it. It can
/// take delv all of its time to see that nobody answers, and no check waits for that.
const HEAD_START: Duration = Duration::from_secs(1);
/// After this time an answer that proves nothing ends a lookup for notices. The public resolver has this time from the
/// answer of the user's own, which takes longer in a slow network. A check that waits for the list waits a little longer
/// than this. If the lookup takes still longer, the next one gets more time.
const ENOUGH: Duration = Duration::from_secs(3);
/// For the services that say what an ENS name has. There the first answer has this time for a second one.
pub const SOON: Times = Times { silent: HEAD_START, alone: ENOUGH, all: TIMEOUT };
const CALM: Times = Times { alone: TIMEOUT, ..SOON };

/// Check a domain. Returns the name that has its record: an ENS name itself, and in DNS the one below _dnslink.
pub fn name(domain: &str) -> Result<String> {
    let labels: Vec<_> = domain.split('.').collect();
    let last = labels.last().copied().unwrap_or_default();
    let plain = |label: &&str| {
        (1..=63).contains(&label.len())
            && label.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
            && !label.starts_with('-')
            && !label.ends_with('-')
    };
    need!(
        labels.len() >= 2
            && domain.len() <= LONGEST
            && labels.iter().all(plain)
            && !last.bytes().all(|c| c.is_ascii_digit())
            && !(last == "eth" && labels.iter().any(|label| label.get(2..4) == Some("--"))),
        "Expected a lowercase ASCII domain or ENS name"
    );
    Ok(if last == "eth" { domain.into() } else { format!("etho.{domain}") })
}

/// The longest domain whose record still has a name in DNS, with 253 characters.
const LONGEST: usize = 239;

/// Instructions for pointing a domain at a document.
pub fn record(domain: &str, key: &str) -> Result<String> {
    let host = name(domain)?;
    if !host.ends_with(".eth") {
        return Ok(format!("_dnslink.{host}. IN TXT \"dnslink=/ipfs/{key}\""));
    }
    Ok(format!(
        "Name:   {host}\nKey:    {}\nValue:  {IPFS}{key}\n\
         This is a text record of the name itself, so it needs no subname. The ENS app can set it.",
        ens::KEY
    ))
}

/// The CID that a domain names, and whether that is proved. browse accepts unsigned DNS after a warning.
pub fn resolve(domain: &str, browse: bool) -> Result<(String, bool)> {
    let host = name(domain)?;
    if !host.ends_with(".eth") {
        return dns()?.link(&host, browse);
    }
    match chain(&host, CALM)? {
        Record::Link(key) => Ok((key, true)),
        Record::Nothing { .. } => Err(invalid!("Nothing is published at {host}. Check the name.")),
    }
}

/// What the record of a domain says.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Record {
    /// The CID that it names. Only its block says whether that is a document.
    Link(String),
    /// The domain has no record. `proved`: a signed answer says so, or the services that are trusted for ENS. Otherwise
    /// anybody on the way could have said it.
    Nothing { proved: bool },
}

/// The record of a domain for its notices, soon enough for a check that waits for them. An answer without a signature
/// is an error, whatever it says.
pub fn soon(domain: &str) -> Result<Record> {
    let host = name(domain)?;
    if host.ends_with(".eth") { chain(&host, SOON) } else { dns()?.soon(&host, HEAD_START, ENOUGH) }
}

/// The same for somebody who is about to replace the record, with all the time that a lookup takes.
pub fn present(domain: &str) -> Result<Record> {
    let host = name(domain)?;
    if host.ends_with(".eth") { chain(&host, CALM) } else { dns()?.present(&host) }
}

/// DNS the way the settings of the user say.
fn dns() -> Result<Dns> {
    let server = match sys::setting("DNS_SERVER").filter(|server| !server.is_empty()) {
        Some(server) => Some(address(&server)?),
        None => None,
    };
    let installed = sys::which("delv").is_some();
    Ok(Dns {
        delv: if installed { Some(Arc::new(delv)) } else { None },
        builtin: Arc::new(|query, server| {
            dnssec::lookup(query, server.map(String::from).or_else(dnssec::system_resolver).as_deref())
        }),
        server,
        private: ipfs::use_kubo(),
    })
}

/// The records in delv's notation, and whether they are signed.
type Answer = (Status, Vec<String>);

/// What one way of asking says about a name.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Reply {
    Records(Answer),
    /// A signed answer that the name has no such record.
    Denied,
    /// No record, and nothing proves that there is none.
    Unproved,
    /// Records without a signature, and nothing proves that the domain has none.
    Unsigned,
}

impl Reply {
    /// Whether nobody else needs to be asked. A signature says so, or delv proves that there can be none.
    fn settled(&self) -> bool {
        matches!(self, Self::Records(_) | Self::Denied)
    }
}

/// Takes the query and the server.
type Ask<T> = Arc<dyn Fn(&str, Option<&str>) -> Option<T> + Send + Sync>;

#[derive(Clone)]
struct Dns {
    /// Whether BIND delv succeeded, and its output.
    delv: Option<Ask<(bool, String)>>,
    builtin: Ask<Answer>,
    /// The user's choice.
    server: Option<String>,
    /// Never tell a public resolver what the user looks up.
    private: bool,
}

fn address(text: &str) -> Result<String> {
    // IPv6 addresses of the local network can name the interface.
    let (plain, scope) = text.split_once('%').map_or((text, None), |(plain, scope)| (plain, Some(scope)));
    let valid = match plain.parse() {
        Ok(IpAddr::V4(_)) => scope.is_none(),
        Ok(IpAddr::V6(_)) => scope.is_none_or(|scope| !scope.is_empty() && !scope.contains('%')),
        Err(_) => false,
    };
    need!(valid, "ETHOTYPE_DNS_SERVER must be the IP address of a DNSSEC-capable resolver");
    Ok(text.into())
}

fn delv(query: &str, server: Option<&str>) -> Option<(bool, String)> {
    let mut command = Command::new("delv");
    command.args(server.map(|server| format!("@{server}")));
    command.args(["+nottl", "+noclass", "+nodnssec", "+trust", "-q", query, "-t", "TXT"]);
    let output = sys::run(&mut command, b"", TIMEOUT, sys::Limits::default()).ok()?;
    // delv escapes everything else, so other bytes are no answer of delv.
    Some((output.status.success(), String::from_utf8(output.stdout).ok().filter(|text| text.is_ascii())?))
}

/// Separate the first word from the rest.
fn word(text: &str) -> (&str, &str) {
    let text = text.trim_start();
    let (word, rest) = text.split_once(char::is_whitespace).unwrap_or((text, ""));
    (word, rest.trim_start())
}

impl Dns {
    /// Ask one resolver and check the signatures here. None means the answer did not validate.
    fn delv(&self, query: &str, server: Option<&str>) -> Option<Reply> {
        let (success, output) = self.delv.as_ref().and_then(|delv| delv(query, server))?;
        let mut lines = output.lines();
        let status = match lines.next() {
            Some("; negative response, fully validated") => return Some(Reply::Denied),
            // Accept a direct TXT record only. Associate the trust marker with its own RRset.
            Some("; fully validated") => Status::Validated,
            Some("; unsigned answer") => Status::Unsigned,
            _ => return None,
        };
        success.then(|| Reply::Records((status, lines.map(String::from).collect())))
    }

    /// The same without delv. It cannot prove that a domain is unsigned, so it never returns such an answer.
    fn builtin(&self, query: &str, server: Option<&str>) -> Option<Reply> {
        match (self.builtin)(query, server) {
            Some(answer) if answer.0 == Status::Validated => Some(Reply::Records(answer)),
            Some((Status::Missing, _)) => Some(Reply::Unproved),
            Some(_) if server.is_some() => Some(Reply::Unsigned),
            _ => None,
        }
    }

    /// Either check may accept an answer. macOS brings a delv that cannot verify anything.
    fn ask(&self, query: &str, server: Option<&str>) -> Option<Reply> {
        self.delv(query, server).or_else(|| self.builtin(query, server))
    }

    /// Ask the resolver of the user, and a public one if that leaves the question open.
    fn reply(&self, query: &str) -> Option<Reply> {
        let answer = self.ask(query, self.server.as_deref());
        // Many routers and Ubuntu's default resolver drop signatures. So it is no answer that they have no record. A
        // public resolver only carries the signed answer, but it sees the name. Never ask it in private mode or
        // against a choice.
        let open = matches!(answer, None | Some(Reply::Unproved));
        if open && self.server.is_none() && !self.private { self.ask(query, Some(PUBLIC_DNS)) } else { answer }
    }

    /// The same for notices, for which no check waits long. The public resolver is asked as soon as that of
    /// the user has no answer or has had its time alone, and then the first settled answer of the two counts. One
    /// that proves nothing counts when both have ended, or when enough time is over. For the public resolver that
    /// begins with the answer of the user's own.
    fn reply_soon(&self, query: &str, alone: Duration, enough: Duration) -> Option<Reply> {
        if self.server.is_some() || self.private {
            return self.ask(query, self.server.as_deref());
        }
        let started = Instant::now();
        let (send, receive) = mpsc::channel();
        let begin = |server: Option<&'static str>| {
            let (dns, query, send) = (self.clone(), query.to_string(), send.clone());
            // Without a thread this resolver gives no answer.
            let _ = thread::Builder::new().spawn(move || send.send((server, dns.ask(&query, server))));
        };
        begin(None);
        let mut held = receive.recv_timeout(alone).ok().and_then(|(_, reply)| reply);
        if held.as_ref().is_some_and(Reply::settled) {
            return held;
        }
        begin(Some(PUBLIC_DNS));
        drop(send);
        let mut end = if held.is_some() { started.elapsed() + enough } else { enough };
        loop {
            let left = held.as_ref().map(|_| end.saturating_sub(started.elapsed()));
            // Who waits for a list gives up by itself, so without any answer there is no hurry here.
            let next = left.map_or_else(|| receive.recv().ok(), |left| receive.recv_timeout(left).ok());
            let Some((server, reply)) = next else { return held };
            match reply {
                Some(reply) if reply.settled() => return Some(reply),
                // The public resolver passes signatures on, so its word about a missing one is worth more.
                Some(reply) if server.is_some() || held.is_none() => {
                    held = Some(reply);
                    if server.is_none() {
                        end = started.elapsed() + enough;
                    }
                }
                _ => {}
            }
        }
    }

    /// The CIDs that the DNSLinks in these records name.
    fn links(query: &str, lines: &[String]) -> Result<Vec<String>> {
        let mut found = Vec::new();
        for line in lines {
            let (owner, rest) = word(line);
            let (kind, value) = word(rest);
            need!(
                owner.eq_ignore_ascii_case(query) && kind == "TXT" && !value.is_empty(),
                "Expected direct TXT records at {query}"
            );
            let value = value.replace("\" \"", "");
            if let Some(link) = value.strip_prefix("\"dnslink=") {
                let key = link.strip_prefix("/ipfs/").and_then(|link| link.strip_suffix('"'));
                let key = key.filter(|key| publisher::is_key(key));
                found.push(
                    key.ok_or_else(|| invalid!("Expected a direct DNSLink to the CID of a document"))?.to_string(),
                );
            }
        }
        Ok(found)
    }

    fn link(&self, host: &str, browse: bool) -> Result<(String, bool)> {
        let query = format!("_dnslink.{host}.");
        let (status, lines) = match self.reply(&query) {
            Some(Reply::Records(answer)) => answer,
            Some(Reply::Denied) => {
                return Err(invalid!("Nothing is published at {query} Check the domain name."));
            }
            // The usual resolver alone says nothing about a record that it does not have.
            Some(Reply::Unproved) if self.server.is_some() || !self.private => {
                return Err(invalid!("Nothing found at {query} Check the domain name."));
            }
            Some(Reply::Unsigned) => {
                return Err(invalid!(
                    "The answer for {query} is not signed and may be forged. Ask the publisher to enable \
                     DNSSEC, install BIND delv to browse unsigned domains, or use the CID of a reviewed document."
                ));
            }
            Some(Reply::Unproved) | None => {
                return Err(invalid!(
                    "No validated DNS response for {query} Set ETHOTYPE_DNS_SERVER to a \
                     DNSSEC-capable resolver IP or use the CID of a reviewed document."
                ));
            }
        };
        let proved = status == Status::Validated;
        if !proved {
            need!(browse, "Unsigned DNSLink. Verify the CID independently or enable DNSSEC");
            sys::progress("WARNING unsigned DNSLink, verify the CID independently");
        }
        match &Self::links(&query, &lines)?[..] {
            [key] => Ok((key.clone(), proved)),
            _ => Err(invalid!("Expected one DNSLink at {query}")),
        }
    }

    /// The record in a reply. Only a signed answer names a document. A signed answer without a DNSLink says that the domain
    /// has none.
    fn signed(query: &str, reply: Option<Reply>) -> Result<Record> {
        let lines = match reply {
            Some(Reply::Records((Status::Validated, lines))) => lines,
            Some(Reply::Denied) => return Ok(Record::Nothing { proved: true }),
            Some(Reply::Unproved) => return Ok(Record::Nothing { proved: false }),
            Some(_) => return Err(invalid!("The answer for {query} is not signed and may be forged")),
            None => return Err(invalid!("No validated DNS response for {query}")),
        };
        match &Self::links(query, &lines)?[..] {
            [] => Ok(Record::Nothing { proved: true }),
            [key] => Ok(Record::Link(key.clone())),
            _ => Err(invalid!("Expected one DNSLink at {query}")),
        }
    }

    fn soon(&self, host: &str, alone: Duration, enough: Duration) -> Result<Record> {
        let query = format!("_dnslink.{host}.");
        Self::signed(&query, self.reply_soon(&query, alone, enough))
    }

    /// Publishing needs a Kubo node, and that is private mode. So nobody but the resolver of the user is asked, and many
    /// of them drop signatures. Then another one is the only way on.
    fn present(&self, host: &str) -> Result<Record> {
        let query = format!("_dnslink.{host}.");
        let reply = self.reply(&query);
        let advice = match &reply {
            None => " Set ETHOTYPE_DNS_SERVER to a DNSSEC-capable resolver IP",
            Some(Reply::Unsigned | Reply::Records((Status::Unsigned, _))) => {
                ". The domain needs DNSSEC. If it has that, set ETHOTYPE_DNS_SERVER to a DNSSEC-capable resolver IP"
            }
            _ => "",
        };
        Self::signed(&query, reply).map_err(|err| invalid!("{err}{advice}"))
    }
}

/// Asks the Ethereum service at an address.
type Rpc = Arc<dyn Fn(&str, &str, Value) -> Result<Value> + Send + Sync>;

/// The record of an ENS name. Only ENS_RPC_URL names a service for that. ETH_RPC_URL serves the chain that the
/// contracts are on, and that can be a local copy of mainnet, which has the same number and says what was true long ago.
fn chain(host: &str, times: Times) -> Result<Record> {
    chain_with(host, ethereum::endpoint("ENS_RPC_URL"), times, Arc::new(ethereum::exchange))
}

/// An empty text or no resolver means that the name has no record. The service of the user is trusted for that, or two
/// public ones that say the same, as for every answer about ENS. Everything else is a lookup that failed, and no
/// message repeats what somebody wrote there.
pub fn chain_with(host: &str, own: Option<String>, times: Times, rpc: Rpc) -> Result<Record> {
    let record = format!("text record {} of {host}", ens::KEY);
    let unread = |why: &dyn Display| invalid!("The {record} could not be read. {why}");
    let (name, call) = (host.to_string(), rpc.clone());
    let ask = move |url: &str| {
        ens::text(&name, &|params| Ok(call(url, "eth_call", params)?.as_str().unwrap_or_default().to_string()))
    };
    let said = match own {
        Some(url) => {
            let failed = |err| unread(&format!("ENS_RPC_URL: {err}"));
            let mainnet = rpc(&url, "eth_chainId", json!([])).map_err(failed)? == "0x1";
            need!(mainnet, "{}", unread(&"ENS_RPC_URL must point to Ethereum mainnet"));
            ask(&url).map_err(failed)?
        }
        None => ethereum::agreed(&ethereum::PUBLIC, times, &format!("the {record}"), ask)?,
    };
    match said {
        Said::Text(text) if text.is_empty() => Ok(Record::Nothing { proved: true }),
        Said::Text(text) => match text.strip_prefix(IPFS).filter(|key| publisher::is_key(key)) {
            Some(key) => Ok(Record::Link(key.into())),
            None => Err(invalid!("Expected {IPFS} and the CID of a document, and nothing else, in the {record}")),
        },
        Said::Unreadable(why) => Err(unread(&why)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        ens::tests::response,
        error::Error,
    };
    use std::sync::Mutex;

    const DOMAIN: &str = "example.org";
    const QUERY: &str = "_dnslink.etho.example.org.";
    /// The CID of a folder, which is no document.
    const FILES: &str = "bafybeif6iliens3nlox4d34avzp3jhnwpqio4ctbrs5u66ky44daivzalq";

    fn key() -> String {
        cid(b"{}", Codec::Raw)
    }

    fn txt() -> String {
        format!("{QUERY} TXT \"dnslink=/ipfs/{}\"", key())
    }

    fn servers(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    /// Both ways to ask, with prepared answers. Returns the result and the servers that were asked.
    fn run(
        delv: Option<&[Option<&str>]>,
        builtin: &[Option<Answer>],
        browse: bool,
        server: Option<&str>,
        private: bool,
    ) -> (std::result::Result<String, String>, Vec<String>, Vec<String>) {
        type Log = Arc<Mutex<Vec<String>>>;
        let (one, two) = (Log::default(), Log::default());
        let log = |list: &Log, query: &str, server: Option<&str>| {
            assert_eq!(query, QUERY);
            let mut list = list.lock().unwrap();
            list.push(server.unwrap_or("system").to_string());
            list.len() - 1
        };
        let run = delv.map(|answers| -> Ask<(bool, String)> {
            let (one, answers) = (one.clone(), answers.iter().map(|text| text.map(String::from)).collect::<Vec<_>>());
            Arc::new(move |query, server| {
                answers.get(log(&one, query, server)).cloned().flatten().map(|text| (true, text))
            })
        });
        let (asked, answers) = (two.clone(), builtin.to_vec());
        let lookup =
            move |query: &str, server: Option<&str>| answers.get(log(&asked, query, server)).cloned().flatten();
        let dns = Dns { delv: run, builtin: Arc::new(lookup), server: server.map(String::from), private };
        // What nothing proves gets a mark here.
        let marked = |(key, proved)| if proved { key } else { format!("unproved {key}") };
        let found = dns.link(&name(DOMAIN).unwrap(), browse).map(marked).map_err(|err| err.text);
        let asked = |log: Log| log.lock().unwrap().clone();
        (found, asked(one), asked(two))
    }

    #[test]
    fn names() {
        assert_eq!(name("a-b.example.org").unwrap(), "etho.a-b.example.org");
        assert!(name("xn--test.org").is_ok() && name(&format!("{}.com", "a".repeat(63))).is_ok());
        for bad in [
            "test",
            "",
            ".",
            "example.org.",
            "@server.org",
            "bad..name",
            "a/example.org",
            "127.0.0.1",
            "xn--test.eth",
            "ab--c.eth",
            "-a.org",
            "a-.org",
            "XX.eth",
            "a_b.org",
            "ä.org",
            "a.org\n",
            &format!("{}.com", "a".repeat(64)),
            &format!("{}com", "a.".repeat(119)),
        ] {
            assert!(name(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn records() {
        assert_eq!(record(DOMAIN, &key()).unwrap(), txt().replace(" TXT", " IN TXT"));
        let lines =
            format!("Name:   example.eth\nKey:    eth.ethotype\nValue:  ipfs://{}\nThis is a text record", key());
        assert!(record("example.eth", &key()).unwrap().starts_with(&lines));
        assert!(record("etho", &key()).is_err() && record("test", &key()).is_err());
    }

    #[test]
    fn strict_records() {
        let read = |text: &str, browse| run(Some(&[Some(text)]), &[], browse, Some("192.0.2.1"), false).0;
        let (valid, unsigned) = (format!("; fully validated\n{}", txt()), format!("; unsigned answer\n{}", txt()));
        assert_eq!(read(&valid, false), Ok(key()));
        let split = valid.replace(&key(), &format!("{}\" \"{}", &key()[..30], &key()[30..]));
        assert_eq!(read(&split, false), Ok(key()));
        assert_eq!(read(&format!("{valid}\n{QUERY}\tTXT  \"v=spf1\""), false), Ok(key()));
        assert_eq!(read(&valid.replace("example.org", "Example.ORG"), false), Ok(key()));
        assert_eq!(read(&unsigned, true), Ok(format!("unproved {}", key())));
        let document = cid(b"{}", Codec::Dag);
        assert_eq!(read(&valid.replace(&key(), &document), false), Ok(document));
        for bad in [
            unsigned.clone(),
            txt(),
            format!("{valid}\n{}", txt()),
            valid.replace("/ipfs/", "/ipns/"),
            valid.replace(&key(), &format!("{}/file", key())),
            valid.replace(&key(), FILES),
            valid.replace(&key(), &key().to_uppercase()),
            valid.replace(DOMAIN, "wrong.org"),
            valid.replace(" TXT ", " CNAME "),
            valid.replace(" TXT ", " IN TXT "),
            format!("; fully validated\n; unsigned answer\n{}", txt()),
            format!("; fully validated\n{QUERY} TXT"),
            format!("; fully validated\n{QUERY} TXT \"v=spf1\""),
            "; fully validated".into(),
        ] {
            assert!(read(&bad, false).is_err(), "{bad}");
        }
    }

    /// A resolver that drops signatures must not end the lookup or weaken the check.
    #[test]
    fn servers_with_delv() {
        let (valid, unsigned) = (format!("; fully validated\n{}", txt()), format!("; unsigned answer\n{}", txt()));
        let missing = "; negative response, fully validated\n";
        let ask = |replies: &[Option<&str>], server, private| {
            let (found, asked, _) = run(Some(replies), &[], false, server, private);
            (found, asked)
        };
        let both = servers(&["system", PUBLIC_DNS]);
        assert_eq!(ask(&[Some(&valid)], None, false), (Ok(key()), both[..1].to_vec()));
        for first in [Some(""), Some(&*txt()), None] {
            assert_eq!(ask(&[first, Some(&valid)], None, false), (Ok(key()), both.clone()));
        }
        for (second, reason) in [
            (Some(""), "No validated"),
            (Some(&*txt()), "No validated"),
            (None, "No validated"),
            (Some(&*unsigned), "Unsigned"),
            (Some(missing), "Nothing is published"),
        ] {
            let (found, asked) = ask(&[Some(""), second], None, false);
            assert!(found.unwrap_err().starts_with(reason));
            assert_eq!(asked, both);
        }
        // A signed "no such record" is final. Private mode and an explicit choice stay private.
        assert!(ask(&[Some(missing)], None, false).0.unwrap_err().starts_with("Nothing is published"));
        for (server, private, asked) in [(Some("192.0.2.1"), false, "192.0.2.1"), (None, true, "system")] {
            let (found, servers) = ask(&[Some(""), Some(&valid)], server, private);
            assert!(found.unwrap_err().starts_with("No validated DNS response"));
            assert_eq!(servers, [asked]);
        }
        // The output of a failed delv does not count.
        let failed = move |_: &str, _: Option<&str>| Some((false, valid.clone()));
        let dns = Dns { delv: Some(Arc::new(failed)), builtin: Arc::new(|_, _| None), server: None, private: true };
        assert!(dns.link("etho.example.org", true).is_err());
    }

    #[test]
    fn servers_without_delv() {
        let good = Some((Status::Validated, vec![txt()]));
        let unsigned = Some((Status::Unsigned, vec![txt()]));
        let missing = Some((Status::Missing, vec![]));
        let ask = |replies: &[Option<Answer>], browse, server, private| {
            let (found, _, asked) = run(None, replies, browse, server, private);
            (found, asked)
        };
        let both = servers(&["system", PUBLIC_DNS]);
        assert_eq!(ask(std::slice::from_ref(&good), false, None, false), (Ok(key()), both[..1].to_vec()));
        for first in [&None, &unsigned, &missing] {
            assert_eq!(ask(&[first.clone(), good.clone()], false, None, false), (Ok(key()), both.clone()));
        }
        // Without delv nothing proves that a domain is unsigned, so browsing refuses it as well.
        for browse in [false, true] {
            for (second, reason) in [(&None, "No validated"), (&unsigned, "may be forged"), (&missing, "Nothing found")]
            {
                let (found, asked) = ask(&[None, second.clone()], browse, None, false);
                assert!(found.unwrap_err().contains(reason));
                assert_eq!(asked, both);
            }
            let (found, _) = ask(std::slice::from_ref(&unsigned), browse, Some("192.0.2.1"), false);
            assert!(found.unwrap_err().contains("may be forged"));
        }
        for (server, private, asked) in [(Some("192.0.2.1"), false, "192.0.2.1"), (None, true, "system")] {
            let (found, servers) = ask(&[None, good.clone()], false, server, private);
            assert!(found.unwrap_err().starts_with("No validated"));
            assert_eq!(servers, [asked]);
        }
        // What /usr/bin/delv does on every Mac must not end the lookup.
        let broken = [Some(";; none:29: no crypto support\n")];
        let (found, _, asked) = run(Some(&broken), &[good], false, Some("192.0.2.1"), false);
        assert_eq!((found, asked), (Ok(key()), servers(&["192.0.2.1"])));
    }

    /// What the two ways to ask say about the record of the domain, whichever server they ask. A lookup for notices and
    /// one before a publication say the same.
    fn told(delv: Option<&str>, builtin: Option<Answer>, server: Option<&str>) -> std::result::Result<Record, String> {
        let delv = delv.map(|text| -> Ask<(bool, String)> {
            let text = text.to_string();
            Arc::new(move |asked, _| {
                assert_eq!(asked, QUERY);
                Some((true, text.clone()))
            })
        });
        let lookup = move |asked: &str, _: Option<&str>| {
            assert_eq!(asked, QUERY);
            builtin.clone()
        };
        let dns = Dns { delv, builtin: Arc::new(lookup), server: server.map(String::from), private: false };
        let host = name(DOMAIN).unwrap();
        let found = dns.soon(&host, HEAD_START, ENOUGH).map_err(|err| err.text);
        match (&found, dns.present(&host).map_err(|err| err.text)) {
            // Who publishes is also told how to ask another resolver, if that can help.
            (Err(why), Err(text)) => {
                let advice = text.strip_prefix(why.as_str()).unwrap();
                let open = why.starts_with("No validated") || why.contains("may be forged");
                assert_eq!(advice.contains("et ETHOTYPE_DNS_SERVER to a DNSSEC-capable resolver IP"), open, "{text}");
                assert!(open || advice.is_empty(), "{text}");
            }
            (_, present) => assert_eq!(present, found),
        }
        found
    }

    /// What a resolver says about the record of the domain.
    #[derive(Clone, Copy, PartialEq)]
    enum Says {
        /// The record, with a signature.
        Signed,
        /// The same after so many milliseconds.
        Late(u64),
        /// That there is no record, without a proof.
        Missing,
        /// The same after so many milliseconds.
        LateMissing(u64),
        /// Records without a signature.
        Unsigned,
        /// Nothing that can be used.
        Fails,
        /// Nothing at all before a test is over.
        Silent,
    }

    /// The answer of a lookup for notices when the resolver of the user and the public one say this, and who was asked.
    fn two(
        own: Says,
        public: Says,
        (server, private): (Option<&str>, bool),
        [alone, enough]: [u64; 2],
    ) -> (std::result::Result<Record, String>, Vec<String>) {
        let asked = Arc::new(Mutex::new(vec![]));
        let (log, chosen) = (asked.clone(), server.map(String::from));
        let lookup = move |query: &str, server: Option<&str>| {
            log.lock().unwrap().push(server.unwrap_or("system").to_string());
            let record = format!("{query} TXT \"dnslink=/ipfs/{}\"", key());
            let says = if server == chosen.as_deref() { own } else { public };
            match says {
                Says::Late(time) | Says::LateMissing(time) => thread::sleep(Duration::from_millis(time)),
                Says::Silent => thread::sleep(Duration::from_secs(600)),
                _ => {}
            }
            match says {
                Says::Signed | Says::Late(_) => Some((Status::Validated, vec![record])),
                Says::Missing | Says::LateMissing(_) => Some((Status::Missing, vec![])),
                Says::Unsigned => Some((Status::Unsigned, vec![record])),
                Says::Fails | Says::Silent => None,
            }
        };
        let dns = Dns { delv: None, builtin: Arc::new(lookup), server: server.map(String::from), private };
        let (began, time) = (Instant::now(), Duration::from_millis);
        let found = dns.soon(&name(DOMAIN).unwrap(), time(alone), time(enough));
        // Nobody waits for a resolver that says nothing.
        assert!(began.elapsed() < Duration::from_secs(60));
        let mut asked = asked.lock().unwrap().clone();
        asked.sort();
        (found.map_err(|err| err.text), asked)
    }

    #[test]
    fn every_domain_has_a_name_for_its_record() {
        // DNS has names of up to 253 characters.
        let longest = format!("{}com", "a.".repeat(118));
        assert_eq!(format!("_dnslink.{}", name(&longest).unwrap()).len(), 253);
        assert!(name(&format!("{}comm", "a.".repeat(118))).is_err());
        assert!(soon("Example.org").is_err() && present("test").is_err());
    }

    #[test]
    fn only_a_signed_answer_counts_for_notices_and_before_a_publication() {
        let record = txt();
        let signed = format!("; fully validated\n{record}");
        let (nothing, unproved) = (Record::Nothing { proved: true }, Record::Nothing { proved: false });
        let server = Some("192.0.2.1");
        assert_eq!(told(Some(&signed), None, server), Ok(Record::Link(key())));
        assert_eq!(told(None, Some((Status::Validated, vec![record.clone()])), server), Ok(Record::Link(key())));
        // A signed answer can also say that there is none. Without delv nothing proves that.
        assert_eq!(told(Some("; negative response, fully validated\n"), None, server), Ok(nothing.clone()));
        assert_eq!(told(Some(&signed.replace("dnslink=/ipfs/", "v=spf1 ")), None, server), Ok(nothing));
        for server in [server, None] {
            assert_eq!(told(None, Some((Status::Missing, vec![])), server), Ok(unproved.clone()));
        }
        for (delv, builtin, reason) in [
            (Some(format!("; unsigned answer\n{record}")), None, "may be forged"),
            (None, Some((Status::Unsigned, vec![record.clone()])), "may be forged"),
            (Some(record.clone()), None, "No validated DNS response"),
            (None, None, "No validated DNS response"),
            (Some(format!("{signed}\n{record}")), None, "Expected one DNSLink"),
            (Some(signed.replace("/ipfs/", "/ipns/")), None, "Expected a direct DNSLink to the CID of a document"),
            (Some(signed.replace(&key(), FILES)), None, "Expected a direct DNSLink to the CID"),
            (Some(signed.replace("etho", "notices.etho")), None, "Expected direct TXT records"),
        ] {
            let found = told(delv.as_deref(), builtin, server);
            assert!(found.as_ref().is_err_and(|text| text.contains(reason)), "{found:?}");
        }
    }

    #[test]
    fn a_silent_resolver_does_not_use_up_the_time_of_a_check() {
        use Says::*;
        const LONG: u64 = 300_000;
        let (record, unproved) = (Ok(Record::Link(key())), Ok(Record::Nothing { proved: false }));
        let usual = (None, false);
        let (one, both) = (servers(&["system"]), servers(&[PUBLIC_DNS, "system"]));
        // The public resolver is asked beside the one of the user, and at once if that one has no answer.
        assert_eq!(two(Silent, Signed, usual, [20, LONG]), (record.clone(), both.clone()));
        for own in [Fails, Missing, Unsigned] {
            assert_eq!(two(own, Signed, usual, [LONG, LONG]), (record.clone(), both.clone()));
        }
        // It does not see the name if the resolver of the user has the answer in time. After that the first
        // answer with a signature counts, of whichever it is.
        assert_eq!(two(Signed, Silent, usual, [LONG, LONG]), (record.clone(), one));
        for public in [Silent, Fails, Missing, Unsigned] {
            assert_eq!(two(Late(200), public, usual, [20, LONG]), (record.clone(), both.clone()));
        }
        // An answer without a proof counts when nobody else is left, or when there is no more time for the other.
        for (own, public, enough) in
            [(Missing, Fails, LONG), (Fails, Missing, LONG), (Missing, Silent, 50), (Silent, Missing, 50)]
        {
            assert_eq!(two(own, public, usual, [20, enough]).0, unproved);
        }
        // In a slow network the resolver of the user takes long to say it, and the public one takes as long.
        assert_eq!(two(LateMissing(700), Late(900), usual, [20, 500]).0, record);
        assert_eq!(two(LateMissing(700), Silent, usual, [20, 500]).0, unproved);
        let (found, _) = two(Missing, Unsigned, usual, [20, LONG]);
        assert!(found.unwrap_err().contains("may be forged"));
        let (found, _) = two(Fails, Fails, usual, [20, LONG]);
        assert!(found.unwrap_err().starts_with("No validated DNS response"));
        // A check that waits for the list still waits then.
        assert!(HEAD_START < ENOUGH && ENOUGH < crate::notices::PATIENCE);
    }

    /// Nobody else is asked then, so this is all that anybody will say about the domain.
    #[test]
    fn private_mode_and_a_chosen_server_learn_that_a_domain_has_no_record() {
        for (setting, asked) in [((None, true), "system"), ((Some("192.0.2.1"), false), "192.0.2.1")] {
            let ask = |own| two(own, Says::Signed, setting, [0, 0]);
            let asked = servers(&[asked]);
            assert_eq!(ask(Says::Late(200)), (Ok(Record::Link(key())), asked.clone()));
            assert_eq!(ask(Says::Missing), (Ok(Record::Nothing { proved: false }), asked.clone()));
            for own in [Says::Fails, Says::Unsigned] {
                let (found, servers) = ask(own);
                assert!(found.is_err() && servers == asked, "{found:?} {servers:?}");
            }
        }
        // Who only reads is told how to ask somebody who can prove more.
        let missing = Some((Status::Missing, vec![]));
        let (found, _, asked) = run(None, &[missing], false, None, true);
        assert!(found.unwrap_err().starts_with("No validated DNS response for _dnslink.etho.example.org."));
        assert_eq!(asked, ["system"]);
    }

    /// Publishing needs IPFS_PATH, and then nobody but the resolver of the user is asked. The settings belong to all tests
    /// of this process, so this one runs in another.
    #[test]
    fn a_publisher_whose_resolver_drops_signatures() {
        const TEST: &str = "domains::tests::a_publisher_whose_resolver_drops_signatures";
        if std::env::var_os("ETHOTYPE_TEST_CHILD").is_none() {
            for server in [None, Some("192.0.2.1")] {
                let mut child = Command::new(std::env::current_exe().unwrap());
                child.args([TEST, "--exact"]).env("ETHOTYPE_TEST_CHILD", "1").env("IPFS_PATH", "/nowhere");
                child.env_remove("ETHOTYPE_DNS_SERVER").envs(server.map(|server| ("ETHOTYPE_DNS_SERVER", server)));
                let done = child.output().unwrap();
                assert!(
                    done.status.success() && String::from_utf8_lossy(&done.stdout).contains("1 passed"),
                    "{done:?}"
                );
            }
            return;
        }
        let asked = Arc::new(Mutex::new(vec![]));
        let log = asked.clone();
        // The resolver of this machine passes records on without their signatures. The chosen one passes on all.
        let lookup = move |_: &str, server: Option<&str>| {
            log.lock().unwrap().push(server.unwrap_or("system").to_string());
            Some((if server.is_some() { Status::Validated } else { Status::Unsigned }, vec![txt()]))
        };
        let dns = Dns { delv: None, builtin: Arc::new(lookup), ..dns().unwrap() };
        let found = dns.present(&name(DOMAIN).unwrap()).map_err(|err| err.text);
        let wanted = match &dns.server {
            Some(_) => Ok(Record::Link(key())),
            None => Err(format!(
                "No validated DNS response for {QUERY} Set ETHOTYPE_DNS_SERVER to a DNSSEC-capable resolver IP"
            )),
        };
        assert_eq!(found, wanted);
        assert_eq!(*asked.lock().unwrap(), [dns.server.as_deref().unwrap_or("system")]);
    }

    #[test]
    fn chosen_servers() {
        for good in ["192.0.2.1", "::1", "fe80::1%eth0"] {
            assert_eq!(address(good).unwrap(), good);
        }
        for bad in [
            "localhost",
            "192.0.2.1:53",
            "192.0.2.01",
            "192.0.2.1%eth0",
            "fe80::1%",
            "fe80::1%a%b",
            "[::1]",
            " ::1",
            "+x",
        ] {
            assert!(address(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn ens_names() {
        let good = format!("ipfs://{}", key());
        let whole = response(good.as_bytes());
        let ask = |own: Option<&str>, chain: &'static str| {
            let (calls, whole) = (Arc::new(Mutex::new(vec![])), whole.clone());
            let log = calls.clone();
            let rpc = move |url: &str, method: &str, _: Value| {
                log.lock().unwrap().push(format!("{method} {url}"));
                Ok(json!(if method == "eth_chainId" { chain } else { &whole }))
            };
            let found = chain_with("example.eth", own.map(String::from), SOON, Arc::new(rpc));
            let mut calls = calls.lock().unwrap().clone();
            calls.sort();
            (found.map_err(|err| err.text), calls)
        };
        let link = || Ok(Record::Link(key()));
        let mut public: Vec<_> = ethereum::PUBLIC[..2].iter().map(|url| format!("eth_call {url}")).collect();
        public.sort();
        // The service of the user is the only one that is asked. Without one it is two of the public ones.
        assert_eq!(ask(Some("ens"), "0x1"), (link(), servers(&["eth_call ens", "eth_chainId ens"])));
        assert_eq!(ask(None, ""), (link(), public));
        // It has to be on mainnet, and nobody else is asked if it is not.
        let (found, calls) = ask(Some("ens"), "0x5");
        assert!(found.unwrap_err().ends_with("ENS_RPC_URL must point to Ethereum mainnet"));
        assert_eq!(calls, ["eth_chainId ens"]);
        // Everything but an empty text and the one form is a lookup that failed, and never a name without a record.
        let chain = |answer: Result<&str>| {
            let answer = answer.map(|answer| json!(answer));
            let say = |ens: Option<String>| {
                let (answer, own) = (answer.clone(), ens.is_some());
                let rpc = move |_: &str, method: &str, _: Value| {
                    if own && method == "eth_chainId" { Ok(json!("0x1")) } else { answer.clone() }
                };
                chain_with("example.eth", ens, SOON, Arc::new(rpc)).map_err(|err| err.text)
            };
            (say(Some("ens".into())), say(None))
        };
        let nothing = || Ok(Record::Nothing { proved: true });
        assert_eq!(chain(Ok(&whole)), (link(), link()));
        assert_eq!(chain(Ok(&response(b""))), (nothing(), nothing()));
        let mut unset = whole.clone();
        unset.replace_range(2 + 64..2 + 128, &"0".repeat(64));
        assert_eq!(chain(Ok(&unset)), (nothing(), nothing()));
        let unread = "The text record eth.ethotype of example.eth could not be read. ";
        let nobody = "No public Ethereum service gave the text record eth.ethotype of example.eth. Set ENS_RPC_URL to use your own";
        // A service that does not know what the chain says is not the same as a chain that has no text.
        for (answer, why) in [
            (Ok("0x".into()), "Invalid ENS response"),
            (Ok(whole[..whole.len() - 64].to_string()), "Invalid ENS response"),
            (Err(invalid!("eth_call failed: timeout")), "eth_call failed: timeout"),
        ] {
            let said = chain(answer.as_deref().map_err(Error::clone));
            assert_eq!(said, (Err(format!("{unread}ENS_RPC_URL: {why}")), Err(nobody.into())));
        }
        for (answer, why) in [
            (Ok(response(b"ipfs://\xff")), "It is no valid UTF-8"),
            (Ok(response(good.repeat(4).as_bytes())), "It has 264 bytes, and at most 256 are read"),
            (
                Err(invalid!("eth_call failed: execution reverted")),
                "The call reverted. The name can be unknown, or have no resolver on the chain",
            ),
        ] {
            let said = || Err(format!("{unread}{why}"));
            assert_eq!(chain(answer.as_deref().map_err(Error::clone)), (said(), said()));
        }
        let document = cid(b"{}", Codec::Dag);
        let named = || Ok(Record::Link(document.clone()));
        assert_eq!(chain(Ok(&response(format!("ipfs://{document}").as_bytes()))), (named(), named()));
        let other = FILES;
        for wrong in [
            key(),
            other.into(),
            format!("ipfs://{other}"),
            format!("ipns://{}", key()),
            format!("/ipfs/{}", key()),
            format!("IPFS://{}", key()),
            format!("https://ipfs.io/ipfs/{}", key()),
            format!("dnslink=/ipfs/{}", key()),
            format!("{good}/"),
            format!("{good}/rules"),
            format!("{good}\n"),
            format!(" {good}"),
            format!("{good} {good}"),
            "ipfs://".into(),
            " ".into(),
            "\u{1b}[2J".into(),
        ] {
            let said = || {
                Err("Expected ipfs:// and the CID of a document, and nothing else, in the text record eth.ethotype of \
                     example.eth"
                    .to_string())
            };
            assert_eq!(chain(Ok(&response(wrong.as_bytes()))), (said(), said()), "{wrong:?}");
        }
    }
}
