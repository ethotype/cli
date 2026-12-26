//! Look up a single catalog under pcc.<domain>, and a list of notices under notices.pcc.<domain>. Never follow
//! offchain redirects.
use crate::{
    content::{Codec, binary, hex, text, valid},
    dnssec::{self, Status},
    ens,
    error::Result,
    ethereum, invalid, ipfs, need, sys,
};
use serde_json::{Value, json};
use std::{
    net::IpAddr,
    process::Command,
    sync::{Arc, mpsc},
    thread,
    time::{Duration, Instant},
};

const IPFS_NS: [u8; 2] = [0xe3, 0x01]; // ERC-1577 IPFS multicodec
const PUBLIC_DNS: &str = "1.1.1.1";
const TIMEOUT: Duration = Duration::from_secs(12);
/// How long the resolver of the user has alone for a list of notices before a public one is asked beside it. It can
/// take delv all of its time to see that nobody answers, and no check waits for that.
const HEAD_START: Duration = Duration::from_secs(1);
/// After this time an answer that proves nothing is enough for a list of notices. A check that waits for the list
/// waits a little longer.
const ENOUGH: Duration = Duration::from_secs(3);

/// Check and normalize a domain.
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
            && domain.len() <= 240
            && labels.iter().all(plain)
            && !last.bytes().all(|c| c.is_ascii_digit())
            && !(last == "eth" && labels.iter().any(|label| label.get(2..4) == Some("--"))),
        "Expected a lowercase ASCII domain or ENS name"
    );
    Ok(format!("pcc.{domain}"))
}

/// The longest domain whose list of notices still has a name in DNS.
const LONGEST_WITH_NOTICES: usize = 232;

/// Where a domain publishes its list of notices: beside its catalog, one label further down.
pub fn notices_name(domain: &str) -> Result<String> {
    let host = name(domain)?;
    need!(domain.len() <= LONGEST_WITH_NOTICES, "This domain is too long for a record of a list of notices");
    Ok(format!("notices.{host}"))
}

/// Instructions for pointing a domain at a catalog.
pub fn record(domain: &str, key: &str) -> Result<String> {
    record_at(&name(domain)?, key)
}

/// Instructions for pointing a domain at a list of notices.
pub fn notices_record(domain: &str, key: &str) -> Result<String> {
    record_at(&notices_name(domain)?, key)
}

fn record_at(host: &str, key: &str) -> Result<String> {
    if !host.ends_with(".eth") {
        return Ok(format!("_dnslink.{host}. IN TXT \"dnslink=/ipfs/{key}\""));
    }
    let value = binary(key).ok_or_else(|| invalid!("Expected a catalog CID"))?;
    Ok(format!("{host} contenthash ipfs://{key} (0x{})", hex(&[&IPFS_NS[..], &value].concat())))
}

/// The CID of the domain's catalog. browse accepts unsigned DNS after a warning.
pub fn resolve(domain: &str, browse: bool) -> Result<String> {
    let host = name(domain)?;
    if host.ends_with(".eth") {
        return catalog(&host, ethereum::endpoint("ENS_RPC_URL"), ethereum::endpoint("ETH_RPC_URL"), &rpc);
    }
    dns()?.link(&host, browse)
}

/// What a domain says about its list of notices.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Listed {
    /// The CID of the list.
    Link(String),
    /// The domain has no record of a list. `proved`: a signed answer says so, or the service that is trusted for
    /// ENS. Otherwise anybody on the way could have said it.
    Nothing { proved: bool },
}

/// The list of notices that a domain publishes beside its catalog, found the same way. Only a signed answer
/// names a list.
pub fn notices(domain: &str) -> Result<Listed> {
    name(domain)?;
    // A name that DNS cannot have has no list.
    let Ok(host) = notices_name(domain) else { return Ok(Listed::Nothing { proved: true }) };
    if host.ends_with(".eth") {
        return listed(&host, ethereum::endpoint("ENS_RPC_URL"), ethereum::endpoint("ETH_RPC_URL"), &rpc);
    }
    dns()?.notices(&host, HEAD_START, ENOUGH)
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
        // The usual resolver drops signatures. That it has no record is no answer about a catalog.
        let answer = answer.filter(|reply| self.server.is_some() || *reply != Reply::Unproved);
        // Many routers and Ubuntu's default resolver drop signatures. A public resolver only carries
        // the signed answer, but it sees the name. Never ask it in private mode or against a choice.
        if answer.is_none() && self.server.is_none() && !self.private {
            return self.ask(query, Some(PUBLIC_DNS));
        }
        answer
    }

    /// The same for a list of notices, for which no check waits long. The public resolver is asked as soon as that of
    /// the user has no answer or has had its time alone, and then the first settled answer of the two counts. One
    /// that proves nothing counts when both have ended, or when enough time is over.
    fn soon(&self, query: &str, alone: Duration, enough: Duration) -> Option<Reply> {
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
        loop {
            let left = held.as_ref().map(|_| enough.saturating_sub(started.elapsed()));
            // Who waits for a list gives up by itself, so without any answer there is no hurry here.
            let next = left.map_or_else(|| receive.recv().ok(), |left| receive.recv_timeout(left).ok());
            let Some((server, reply)) = next else { return held };
            match reply {
                Some(reply) if reply.settled() => return Some(reply),
                // The public resolver passes signatures on, so its word about a missing one is worth more.
                Some(reply) if server.is_some() || held.is_none() => held = Some(reply),
                _ => {}
            }
        }
    }

    /// The CIDs that the DNSLinks in these records name.
    fn links(query: &str, lines: &[String], what: &str) -> Result<Vec<String>> {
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
                let key = key.filter(|key| valid(key, Codec::Raw));
                found.push(key.ok_or_else(|| invalid!("Expected a direct DNSLink to {what}"))?.to_string());
            }
        }
        Ok(found)
    }

    fn link(&self, host: &str, browse: bool) -> Result<String> {
        let query = format!("_dnslink.{host}.");
        let (status, lines) = match self.reply(&query) {
            Some(Reply::Records(answer)) => answer,
            Some(Reply::Denied) => {
                return Err(invalid!("No catalog is published at {query} Check the domain name."));
            }
            Some(Reply::Unproved) => return Err(invalid!("No catalog found at {query} Check the domain name.")),
            Some(Reply::Unsigned) => {
                return Err(invalid!(
                    "The answer for {query} is not signed and may be forged. Ask the publisher to enable \
                     DNSSEC, install BIND delv to browse unsigned domains, or use a reviewed catalog CID."
                ));
            }
            None => {
                return Err(invalid!(
                    "No validated DNS response for {query} Set ETHOTYPE_DNS_SERVER to a \
                     DNSSEC-capable resolver IP or use a reviewed catalog CID."
                ));
            }
        };
        if status != Status::Validated {
            need!(browse, "Unsigned DNSLink. Verify the CID independently or enable DNSSEC");
            sys::progress("WARNING unsigned DNSLink, verify the CID independently");
        }
        match &Self::links(&query, &lines, "an Ethotype catalog CID")?[..] {
            [key] => Ok(key.clone()),
            _ => Err(invalid!("Expected one DNSLink at {query}")),
        }
    }

    /// The list of notices at a name. Only a signed answer names one. A signed answer without a DNSLink says
    /// that the domain has none.
    fn notices(&self, host: &str, alone: Duration, enough: Duration) -> Result<Listed> {
        let query = format!("_dnslink.{host}.");
        let lines = match self.soon(&query, alone, enough) {
            Some(Reply::Records((Status::Validated, lines))) => lines,
            Some(Reply::Denied) => return Ok(Listed::Nothing { proved: true }),
            Some(Reply::Unproved) => return Ok(Listed::Nothing { proved: false }),
            Some(_) => return Err(invalid!("The answer for {query} is not signed and may be forged")),
            None => return Err(invalid!("No validated DNS response for {query}")),
        };
        match &Self::links(&query, &lines, "the CID of a list of notices")?[..] {
            [] => Ok(Listed::Nothing { proved: true }),
            [key] => Ok(Listed::Link(key.clone())),
            _ => Err(invalid!("Expected one DNSLink at {query}")),
        }
    }
}

/// Asks an Ethereum service, or the public one that this command uses.
type Rpc<'a> = &'a dyn Fn(&str, Value, Option<&str>) -> Result<Value>;

fn rpc(method: &str, params: Value, url: Option<&str>) -> Result<Value> {
    let url = match url {
        Some(url) => url,
        None => ethereum::public()?,
    };
    ethereum::rpc(method, params, Some(url))
}

fn contenthash(host: &str, ens: Option<String>, eth: Option<String>, rpc: Rpc) -> Result<Vec<u8>> {
    let chosen = ens.is_some();
    let mut url = ens.or(eth);
    if url.is_some() && rpc("eth_chainId", json!([]), url.as_deref())? != "0x1" {
        need!(!chosen, "ENS_RPC_URL must point to Ethereum mainnet");
        url = None; // ETH_RPC_URL serves the contract's chain. ENS lives on mainnet.
    }
    ens::contenthash(host, &|params| {
        Ok(rpc("eth_call", params, url.as_deref())?.as_str().unwrap_or_default().to_string())
    })
}

/// The list of notices behind an ENS name. A name without a resolver or without a record has none. The service
/// is trusted for that, as for every answer about ENS.
fn listed(host: &str, ens: Option<String>, eth: Option<String>, rpc: Rpc) -> Result<Listed> {
    let content = match contenthash(host, ens, eth, rpc) {
        Ok(content) => content,
        Err(err) if err.text.starts_with("No ENS resolver") => return Ok(Listed::Nothing { proved: true }),
        // A call that reverts can mean a name that nobody has set up, or a resolver that is broken.
        Err(err) if err.text.to_ascii_lowercase().contains("revert") => return Ok(Listed::Nothing { proved: false }),
        Err(err) => return Err(invalid!("The ENS record of {host} could not be read. {err}")),
    };
    if content.is_empty() {
        return Ok(Listed::Nothing { proved: true });
    }
    let key = content.strip_prefix(&IPFS_NS).map(text).filter(|key| valid(key, Codec::Raw));
    Ok(Listed::Link(
        key.ok_or_else(|| invalid!("Expected the ENS contenthash of {host} to point to a list of notices"))?,
    ))
}

fn catalog(host: &str, ens: Option<String>, eth: Option<String>, rpc: Rpc) -> Result<String> {
    let content = contenthash(host, ens, eth, rpc)
        .map_err(|err| invalid!("No catalog found at {host}, or its ENS record could not be read. {err}"))?;
    need!(!content.is_empty(), "No catalog is published at {host}. Check the name.");
    content
        .strip_prefix(&IPFS_NS)
        .map(text)
        .filter(|key| valid(key, Codec::Raw))
        .ok_or_else(|| invalid!("Expected ENS contenthash to point to an Ethotype catalog CID"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::cid, ens::tests::response};
    use std::{cell::RefCell, sync::Mutex};

    const DOMAIN: &str = "example.org";
    const QUERY: &str = "_dnslink.pcc.example.org.";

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
        let found = dns.link(&name(DOMAIN).unwrap(), browse).map_err(|err| err.text);
        let asked = |log: Log| log.lock().unwrap().clone();
        (found, asked(one), asked(two))
    }

    #[test]
    fn names() {
        assert_eq!(name("a-b.example.org").unwrap(), "pcc.a-b.example.org");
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
        let expected =
            format!("pcc.example.eth contenthash ipfs://{0} (0xe301{1})", key(), hex(&binary(&key()).unwrap()));
        assert_eq!(record("example.eth", &key()).unwrap(), expected);
        assert!(record("example.eth", "x").is_err() && record("test", &key()).is_err());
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
        assert_eq!(read(&unsigned, true), Ok(key()));
        for bad in [
            unsigned.clone(),
            txt(),
            format!("{valid}\n{}", txt()),
            valid.replace("/ipfs/", "/ipns/"),
            valid.replace(&key(), &format!("{}/file", key())),
            valid.replace(&key(), &cid(b"{}", Codec::Dag)),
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
            (Some(missing), "No catalog"),
        ] {
            let (found, asked) = ask(&[Some(""), second], None, false);
            assert!(found.unwrap_err().starts_with(reason));
            assert_eq!(asked, both);
        }
        // A signed "no such record" is final. Private mode and an explicit choice stay private.
        assert!(ask(&[Some(missing)], None, false).0.unwrap_err().starts_with("No catalog is published"));
        for (server, private, asked) in [(Some("192.0.2.1"), false, "192.0.2.1"), (None, true, "system")] {
            let (found, servers) = ask(&[Some(""), Some(&valid)], server, private);
            assert!(found.unwrap_err().starts_with("No validated DNS response"));
            assert_eq!(servers, [asked]);
        }
        // The output of a failed delv does not count.
        let failed = move |_: &str, _: Option<&str>| Some((false, valid.clone()));
        let dns = Dns { delv: Some(Arc::new(failed)), builtin: Arc::new(|_, _| None), server: None, private: true };
        assert!(dns.link("pcc.example.org", true).is_err());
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
            for (second, reason) in [(&None, "No validated"), (&unsigned, "may be forged"), (&missing, "No catalog")] {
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

    /// What the two ways to ask say about the list of notices of the domain, whichever server they ask.
    fn list(delv: Option<&str>, builtin: Option<Answer>, server: Option<&str>) -> std::result::Result<Listed, String> {
        let query = "_dnslink.notices.pcc.example.org.";
        let delv = delv.map(|text| -> Ask<(bool, String)> {
            let text = text.to_string();
            Arc::new(move |asked, _| {
                assert_eq!(asked, query);
                Some((true, text.clone()))
            })
        });
        let lookup = move |asked: &str, _: Option<&str>| {
            assert_eq!(asked, query);
            builtin.clone()
        };
        let dns = Dns { delv, builtin: Arc::new(lookup), server: server.map(String::from), private: false };
        dns.notices(&notices_name(DOMAIN).unwrap(), HEAD_START, ENOUGH).map_err(|err| err.text)
    }

    /// What a resolver says about the list of notices of the domain.
    #[derive(Clone, Copy, PartialEq)]
    enum Says {
        /// The list, with a signature.
        List,
        /// The same after a while.
        Late,
        /// That there is no record, without a proof.
        Missing,
        /// Records without a signature.
        Unsigned,
        /// Nothing that can be used.
        Fails,
        /// Nothing at all before a test is over.
        Silent,
    }

    /// The answer about the list when the resolver of the user and the public one say this, and who was asked.
    fn two(
        own: Says,
        public: Says,
        (server, private): (Option<&str>, bool),
        [alone, enough]: [u64; 2],
    ) -> (std::result::Result<Listed, String>, Vec<String>) {
        let asked = Arc::new(Mutex::new(vec![]));
        let (log, chosen) = (asked.clone(), server.map(String::from));
        let lookup = move |query: &str, server: Option<&str>| {
            log.lock().unwrap().push(server.unwrap_or("system").to_string());
            let record = format!("{query} TXT \"dnslink=/ipfs/{}\"", key());
            let says = if server == chosen.as_deref() { own } else { public };
            match says {
                Says::Late => thread::sleep(Duration::from_millis(200)),
                Says::Silent => thread::sleep(Duration::from_secs(600)),
                _ => {}
            }
            match says {
                Says::List | Says::Late => Some((Status::Validated, vec![record])),
                Says::Missing => Some((Status::Missing, vec![])),
                Says::Unsigned => Some((Status::Unsigned, vec![record])),
                Says::Fails | Says::Silent => None,
            }
        };
        let dns = Dns { delv: None, builtin: Arc::new(lookup), server: server.map(String::from), private };
        let (began, time) = (Instant::now(), Duration::from_millis);
        let found = dns.notices(&notices_name(DOMAIN).unwrap(), time(alone), time(enough));
        // Nobody waits for a resolver that says nothing.
        assert!(began.elapsed() < Duration::from_secs(60));
        let mut asked = asked.lock().unwrap().clone();
        asked.sort();
        (found.map_err(|err| err.text), asked)
    }

    #[test]
    fn a_list_of_notices_has_its_own_record() {
        let link = format!("dnslink=/ipfs/{}", key());
        assert_eq!(
            notices_record(DOMAIN, &key()).unwrap(),
            format!("_dnslink.notices.pcc.example.org. IN TXT \"{link}\"")
        );
        let expected =
            format!("notices.pcc.example.eth contenthash ipfs://{0} (0xe301{1})", key(), hex(&binary(&key()).unwrap()));
        assert_eq!(notices_record("example.eth", &key()).unwrap(), expected);
        // DNS has no name for such a record of the longest domains. They have no list.
        let (fits, long) = (format!("{}comm", "a.".repeat(114)), format!("{}com", "a.".repeat(115)));
        assert!(notices_name(&fits).is_ok() && name(&long).is_ok());
        assert!(notices_name(&long).is_err() && notices_record(&long, &key()).is_err());
        assert_eq!(notices(&long).unwrap(), Listed::Nothing { proved: true });
        assert!(notices("Example.org").is_err() && notices_name("test").is_err());
    }

    #[test]
    fn only_a_signed_answer_names_a_list_of_notices() {
        let record = format!("_dnslink.notices.pcc.example.org. TXT \"dnslink=/ipfs/{}\"", key());
        let signed = format!("; fully validated\n{record}");
        let (nothing, unproved) = (Listed::Nothing { proved: true }, Listed::Nothing { proved: false });
        let server = Some("192.0.2.1");
        assert_eq!(list(Some(&signed), None, server), Ok(Listed::Link(key())));
        assert_eq!(list(None, Some((Status::Validated, vec![record.clone()])), server), Ok(Listed::Link(key())));
        // A signed answer can also say that there is none. Without delv nothing proves that.
        assert_eq!(list(Some("; negative response, fully validated\n"), None, server), Ok(nothing.clone()));
        assert_eq!(list(Some(&signed.replace("dnslink=/ipfs/", "v=spf1 ")), None, server), Ok(nothing));
        for server in [server, None] {
            assert_eq!(list(None, Some((Status::Missing, vec![])), server), Ok(unproved.clone()));
        }
        for (delv, builtin, reason) in [
            (Some(format!("; unsigned answer\n{record}")), None, "may be forged"),
            (None, Some((Status::Unsigned, vec![record.clone()])), "may be forged"),
            (Some(record.clone()), None, "No validated DNS response"),
            (None, None, "No validated DNS response"),
            (Some(format!("{signed}\n{record}")), None, "Expected one DNSLink"),
            (Some(signed.replace("/ipfs/", "/ipns/")), None, "Expected a direct DNSLink to the CID of a list"),
            (Some(signed.replace(&key(), &cid(b"{}", Codec::Dag))), None, "Expected a direct DNSLink to the CID"),
            (Some(signed.replace("notices.pcc", "pcc")), None, "Expected direct TXT records"),
        ] {
            let found = list(delv.as_deref(), builtin, server);
            assert!(found.as_ref().is_err_and(|text| text.contains(reason)), "{found:?}");
        }
    }

    #[test]
    fn a_silent_resolver_does_not_use_up_the_time_of_a_check() {
        use Says::*;
        const LONG: u64 = 300_000;
        let (list, unproved) = (Ok(Listed::Link(key())), Ok(Listed::Nothing { proved: false }));
        let usual = (None, false);
        let (one, both) = (servers(&["system"]), servers(&[PUBLIC_DNS, "system"]));
        // The public resolver is asked beside the one of the user, and at once if that one has no answer.
        assert_eq!(two(Silent, List, usual, [20, LONG]), (list.clone(), both.clone()));
        for own in [Fails, Missing, Unsigned] {
            assert_eq!(two(own, List, usual, [LONG, LONG]), (list.clone(), both.clone()));
        }
        // It does not see the name if the resolver of the user has the answer in time. After that the first
        // answer with a signature counts, of whichever it is.
        assert_eq!(two(List, Silent, usual, [LONG, LONG]), (list.clone(), one));
        for public in [Silent, Fails, Missing, Unsigned] {
            assert_eq!(two(Late, public, usual, [20, LONG]), (list.clone(), both.clone()));
        }
        // An answer without a proof counts when nobody else is left, or when there is no more time for the other.
        for (own, public, enough) in
            [(Missing, Fails, LONG), (Fails, Missing, LONG), (Missing, Silent, 50), (Silent, Missing, 50)]
        {
            assert_eq!(two(own, public, usual, [20, enough]).0, unproved);
        }
        let (found, _) = two(Missing, Unsigned, usual, [20, LONG]);
        assert!(found.unwrap_err().contains("may be forged"));
        let (found, _) = two(Fails, Fails, usual, [20, LONG]);
        assert!(found.unwrap_err().starts_with("No validated DNS response"));
        // A check that waits for the list still waits then.
        assert!(HEAD_START < ENOUGH && ENOUGH < crate::notices::PATIENCE);
    }

    /// Nobody else is asked then, so this is all that anybody will say about the list.
    #[test]
    fn private_mode_and_a_chosen_server_learn_that_a_domain_has_no_list() {
        for (setting, asked) in [((None, true), "system"), ((Some("192.0.2.1"), false), "192.0.2.1")] {
            let ask = |own| two(own, Says::List, setting, [0, 0]);
            let asked = servers(&[asked]);
            assert_eq!(ask(Says::Late), (Ok(Listed::Link(key())), asked.clone()));
            assert_eq!(ask(Says::Missing), (Ok(Listed::Nothing { proved: false }), asked.clone()));
            for own in [Says::Fails, Says::Unsigned] {
                let (found, servers) = ask(own);
                assert!(found.is_err() && servers == asked, "{found:?} {servers:?}");
            }
        }
        // For a catalog a missing record is no answer of the usual resolver, as before.
        let missing = Some((Status::Missing, vec![]));
        let (found, _, asked) = run(None, &[missing], false, None, true);
        assert!(found.unwrap_err().starts_with("No validated DNS response for _dnslink.pcc.example.org."));
        assert_eq!(asked, ["system"]);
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
        let content = [&IPFS_NS[..], &binary(&key()).unwrap()].concat();
        let whole = response(&content);
        let ask = |ens: Option<&str>, eth: Option<&str>, chain: &str, answer: &str| {
            let calls = RefCell::new(vec![]);
            let rpc = |method: &str, _, url: Option<&str>| {
                calls.borrow_mut().push(format!("{method} {}", url.unwrap_or("public")));
                Ok(json!(if method == "eth_chainId" { chain } else { answer }))
            };
            let found = catalog("pcc.example.eth", ens.map(String::from), eth.map(String::from), &rpc);
            (found.map_err(|err| err.text), calls.into_inner())
        };
        let calls = |chain: &str, used: &str| vec![format!("eth_chainId {chain}"), format!("eth_call {used}")];
        // Another chain's endpoint is no reason to fail, but an explicit ENS endpoint must be right.
        assert_eq!(ask(Some("ens"), Some("node"), "0x1", &whole), (Ok(key()), calls("ens", "ens")));
        assert_eq!(ask(None, Some("node"), "0x1", &whole), (Ok(key()), calls("node", "node")));
        assert_eq!(ask(None, Some("node"), "0x2105", &whole), (Ok(key()), calls("node", "public")));
        assert_eq!(ask(None, None, "", &whole), (Ok(key()), vec!["eth_call public".into()]));
        let (found, asked) = ask(Some("ens"), Some("node"), "0x5", &whole);
        assert!(found.unwrap_err().ends_with("ENS_RPC_URL must point to Ethereum mainnet"));
        assert_eq!(asked, ["eth_chainId ens"]);
        let error = |answer: &str| ask(None, None, "", answer).0.unwrap_err();
        assert_eq!(error(&response(b"")), "No catalog is published at pcc.example.eth. Check the name.");
        assert_eq!(
            error("0x"),
            "No catalog found at pcc.example.eth, or its ENS record could not be read. Invalid ENS response"
        );
        let other = [&IPFS_NS[..], &binary(&cid(b"{}", Codec::Dag)).unwrap()].concat();
        for bad in
            [[b"\xe5", &content[1..]].concat(), content[..37].to_vec(), [&content[..], b"\0"].concat(), other.clone()]
        {
            let text = "Expected ENS contenthash to point to an Ethotype catalog CID";
            assert_eq!(error(&response(&bad)), text);
        }
        // A list of notices is one label further down. A name without a record has none.
        let notices = |answer: Result<&str>| {
            let rpc = |_: &str, _: Value, _: Option<&str>| answer.clone().map(|answer| json!(answer));
            listed("notices.pcc.example.eth", None, None, &rpc).map_err(|err| err.text)
        };
        assert_eq!(notices(Ok(&whole)), Ok(Listed::Link(key())));
        assert_eq!(notices(Ok(&response(b""))), Ok(Listed::Nothing { proved: true }));
        let reverted = notices(Err(invalid!("eth_call failed: execution reverted")));
        assert_eq!(reverted, Ok(Listed::Nothing { proved: false }));
        assert!(notices(Err(invalid!("eth_call failed: timeout"))).unwrap_err().contains("could not be read"));
        assert!(notices(Ok(&response(&other))).unwrap_err().contains("to point to a list of notices"));
    }
}
