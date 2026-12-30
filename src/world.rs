//! Everything a command needs from outside this program. Tests bring their own answers.
use crate::{
    cache,
    catalog::Catalog,
    content::Codec,
    domains::{self, Record},
    error::{Error, Result},
    ethereum::{self, Snapshot, Target},
    http,
    index::Listing,
    ipfs, lean, library, limits,
    models::Rule,
    notices::{self, Answer, Source},
    project::{self, Parcel, Terms},
    property_dag, sys, toolchain,
    uint::U256,
    verifier::{self, Evidence, Verdict},
};
use std::{
    path::{Path, PathBuf},
    sync::mpsc::Receiver,
    time::Duration,
};

pub trait World {
    /// The folder with ethotype.toml. The empty path is the current one and keeps messages short.
    fn folder(&self) -> &Path {
        Path::new("")
    }

    /// Whether ethotype.toml in this directory names Lean files.
    fn authored(&self) -> Result<bool> {
        project::authored()
    }

    /// The rules of the author project in this directory. build compiles them if they changed.
    fn terms(&self, build: bool) -> Result<Terms> {
        if build { project::current() } else { project::read() }
    }

    fn described(&self, terms: &Terms) -> Result<Catalog> {
        project::described(terms)
    }

    /// The CID that a domain names, and whether that is proved. Without a proof it is an error unless browse is set.
    fn domain(&self, domain: &str, browse: bool) -> Result<(String, bool)> {
        domains::resolve(domain, browse)
    }

    /// The record of a domain that somebody is about to replace.
    fn present(&self, domain: &str) -> Result<Record> {
        domains::present(domain)
    }

    /// A block that the project in this directory has built, or a published one.
    fn get(&self, key: &str, limit: usize) -> Result<Vec<u8>> {
        project::get(key, limit)
    }

    /// Fail early if there is no node to publish with.
    fn publisher(&self) -> Result {
        ipfs::require_publisher()
    }

    fn put(&self, data: &[u8], codec: Codec) -> Result<String> {
        ipfs::put(data, codec)
    }

    /// Publish a block with links after what it links. Returns its CID, and why something behind it is missing.
    fn keep(&self, data: &[u8]) -> Result<(String, Option<Error>)> {
        ipfs::keep(data)
    }

    /// Whether the node that publishes has this block already.
    fn holds(&self, key: &str) -> bool {
        ipfs::holds(key)
    }

    /// Hand a document to the indexer at this address, with the domains that have published its rules. Returns its
    /// answer.
    fn hand_over(&self, address: &str, names: &[String], document: &[u8]) -> Result<Vec<u8>> {
        let names: Vec<_> = names.iter().map(|name| format!("name={name}")).collect();
        let query = if names.is_empty() { String::new() } else { format!("?{}", names.join("&")) };
        http::send(&format!("{address}/document{query}"), document, limits::BLOCK)
    }

    /// The folder with what this user has published for a domain. None if someone else could change it.
    fn pending(&self) -> Option<PathBuf> {
        cache::notes("documents")
    }

    /// What publish sends for the project in this directory.
    fn parcel(&self) -> Result<Parcel> {
        project::parcel()
    }

    /// Fetch a rule by its property CID.
    fn rule(&self, key: &str) -> Result<Rule> {
        property_dag::read(&|key, limit| self.get(key, limit), key)
    }

    /// CIDs of the proofs that one source lists, until visit returns false. Returns why a part of it could not be read.
    fn discover(
        &self,
        source: &str,
        prop: &str,
        digest: &str,
        visit: &mut dyn FnMut(String) -> Result<bool>,
    ) -> Result<Option<Error>> {
        ipfs::discover(source, &ipfs::listing, prop, digest, visit)
    }

    /// Who a search asks now. The user, a publisher that was read or ethotype.eth names them.
    fn sources(&self) -> Result<Vec<String>> {
        ipfs::sources(&library::sources())
    }

    /// The same. A test can also have proofs without saying who lists them.
    fn searched(&self) -> Result<Vec<String>> {
        self.sources()
    }

    /// Whether a check can ask services that the user has not named. Whoever has chosen a node, turns the gateways off or
    /// names their own places wants none.
    fn asks_indexers(&self) -> bool {
        let gateways = !ipfs::use_kubo() && sys::setting("GATEWAYS").is_none_or(|gateways| gateways != "none");
        gateways && sys::setting("INDEXES").is_none()
    }

    /// Everything that one of these lists.
    fn index(&self, source: &str) -> Result<Listing> {
        ipfs::listing(source)
    }

    /// Whether a search has a source to ask.
    fn indexed(&self) -> Result<bool> {
        Ok(!self.sources()?.is_empty())
    }

    fn subject(&self, target: &Target) -> Result<Snapshot> {
        ethereum::subject(target)
    }

    fn provenance(&self, snapshot: &Snapshot) -> String {
        snapshot.provenance()
    }

    fn observe(&self, snapshot: &Snapshot, source: &str) -> Result<U256> {
        snapshot.observe(source)
    }

    /// The ID of the fork that the chain of this contract runs now, if a service names it.
    fn fork(&self, snapshot: &Snapshot) -> Option<String> {
        snapshot.fork()
    }

    fn dependency(&self, snapshot: &Snapshot, source: &str) -> Result<String> {
        snapshot.dependency(source)
    }

    fn at(&self, snapshot: &Snapshot, address: &str) -> Result<Snapshot> {
        snapshot.at(address)
    }

    /// ETHOTYPE_NOTICES: the sources of notices about models in place of the usual ones, or the word for none.
    fn notice_setting(&self) -> Option<String> {
        sys::setting("NOTICES")
    }

    /// Start to read what a source says about notices. The answer comes later, or never.
    fn notices(&self, source: &Source) -> Receiver<Answer> {
        notices::ask(source)
    }

    /// How long a command waits for the documents with notices, counted from the start of their lookups.
    fn patience(&self) -> Duration {
        notices::PATIENCE
    }

    /// The Unix time of this machine. It says how old the copy of a document is.
    fn now(&self) -> u64 {
        sys::now()
    }

    /// Make sure that Lean is there.
    fn require(&self) -> Result {
        toolchain::require()
    }

    fn inspect(&self, rule: &Rule, name: Option<&str>) -> Result<String> {
        lean::inspect(rule, name)
    }

    /// The CID of the names for the definitions of a rule, from the last build here or from a catalog.
    fn names(&self, key: &str) -> Option<String> {
        project::names(key).or_else(|| library::names(key))
    }

    /// The rule with these names, or why they are not for it.
    fn named(&self, rule: &Rule, names: &[u8]) -> Result<std::result::Result<String, String>> {
        lean::named(rule, names)
    }

    /// Proofs in this directory.
    fn saved(&self, reference: &str, code: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
        project::proofs(reference, code)
    }

    fn verify(&self, prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], evidence: &[Evidence]) -> Result<Vec<Verdict>> {
        verifier::verify(prop, codes, rows, evidence)
    }

    /// Whether a person reads the output.
    fn terminal(&self) -> bool {
        sys::terminal()
    }

    fn write(&self, data: &[u8]) -> Result {
        sys::out_bytes(data)
    }

    /// One text with a line break at the end.
    fn print(&self, text: &str) -> Result {
        self.write(format!("{text}\n").as_bytes())
    }

    fn progress(&self, text: &str) {
        sys::progress(text);
    }
}

pub struct Real;

impl World for Real {}

#[cfg(test)]
pub mod fake {
    use super::*;
    use crate::{
        content::{cid, hex, sha256, valid},
        document::{self, Document},
        error::{Error, Kind},
        identity,
        index::Listed,
        invalid,
        verifier::Verdict,
    };
    use std::{
        cell::{Cell, RefCell},
        collections::{BTreeMap, VecDeque},
        sync::{
            Arc,
            mpsc::{self, Sender},
        },
        thread,
    };

    /// The record of a domain, from any thread.
    pub type Lookup = Arc<dyn Fn(&str) -> Result<Record> + Send + Sync>;

    /// What verify was asked: the property, the codes, the rows and the evidence.
    pub type Asked = (String, Vec<Vec<u8>>, Vec<Vec<U256>>, Vec<Evidence>);

    /// An empty folder of its own.
    pub struct Folder(sys::TempDir);

    impl Default for Folder {
        fn default() -> Self {
            Self(sys::TempDir::new().unwrap())
        }
    }

    impl std::ops::Deref for Folder {
        type Target = sys::TempDir;

        fn deref(&self) -> &sys::TempDir {
            &self.0
        }
    }

    /// Stands in for whoever lists the proofs of `offer`.
    const NOBODY: &str = "nobody in particular";

    /// Fixed answers instead of network, Lean and the real cache. What it does not know fails.
    #[derive(Default)]
    pub struct Fake {
        pub folder: Folder,
        /// Whether stdout is a terminal.
        pub people: bool,
        pub terms: Option<Terms>,
        /// What the last build has made, if all of it passed.
        pub parcel: Option<Parcel>,
        /// The name of the user's own index.
        pub name: Option<String>,
        /// What the record of a domain names, by domain.
        pub domains: BTreeMap<String, String>,
        /// Domains whose record has no signature.
        pub unsigned: Vec<String>,
        /// Domains whose record is not there, with a proof.
        pub absent: Vec<String>,
        /// Domains that have no record, which nothing proves.
        pub unproved: Vec<String>,
        /// Where the documents that were published for a domain are remembered, if they are.
        pub pending: Option<PathBuf>,
        pub blocks: RefCell<BTreeMap<String, Vec<u8>>>,
        /// What indexers say when they get a document, by address.
        pub answers: BTreeMap<String, Vec<u8>>,
        /// Rules by property CID, for tests with made-up CIDs. The others are read from blocks.
        pub rules: BTreeMap<String, Rule>,
        /// Proof CIDs by property CID and hash of the code.
        pub proofs: BTreeMap<(String, String), Vec<String>>,
        /// Whether somebody is known who lists proofs. offer brings one.
        pub indexed: bool,
        /// The user's own indexes, like ETHOTYPE_INDEXES. Then the remembered ones are not asked.
        pub chosen: Option<String>,
        /// Indexes that cannot be read.
        pub broken: Vec<String>,
        /// The sources that were asked, in their order.
        pub asked: RefCell<Vec<String>>,
        /// Blocks that only this source delivers, once it was asked for its list.
        pub hosts: BTreeMap<String, String>,
        /// What else a source names, by the source.
        pub pages: BTreeMap<String, Vec<String>>,
        /// Proofs that only an index lists, by the CID of the index. Nobody finds them before a catalog names it.
        pub indexes: BTreeMap<String, BTreeMap<(String, String), Vec<String>>>,
        /// Contracts by address.
        pub contracts: BTreeMap<String, Snapshot>,
        /// Values and dependencies by address and source.
        pub values: BTreeMap<(String, String), U256>,
        pub links: BTreeMap<(String, String), String>,
        /// The ID of the fork that the services report, if one does.
        pub fork: Option<String>,
        /// How many times the service loses the block before it answers a read of a value.
        pub lost: Cell<u32>,
        /// The same for a read of another contract at the block of the first one.
        pub astray: Cell<u32>,
        /// How many blocks it has lost. A snapshot after that is of a newer block.
        pub newer: Cell<u32>,
        pub saved: Vec<(PathBuf, Vec<u8>)>,
        /// ETHOTYPE_NOTICES. A new world asks nobody, so that only a test about notices has any.
        pub notices: Option<String>,
        /// What the record of a domain names for a lookup for notices. Such a lookup reaches no other domain, so that it
        /// can fail beside one for rules.
        pub noticed: BTreeMap<String, String>,
        /// A lookup that runs beside the command, in place of one in lists, and the time that a command waits for it.
        pub slowly: Option<(Lookup, Duration)>,
        /// Sources that do not answer in time. Their lookups stay open here.
        pub silent: Vec<String>,
        pub open: RefCell<Vec<Sender<Answer>>>,
        /// The Unix time of this machine.
        pub clock: Cell<u64>,
        /// The verdicts of the next calls of verify, one for each row.
        pub rows: RefCell<VecDeque<Vec<Verdict>>>,
        /// After them one verdict for all rows of each call. Then it is unknown.
        pub verdicts: RefCell<VecDeque<Verdict>>,
        pub verified: RefCell<Vec<Asked>>,
        /// Every request that would leave this program, in order.
        pub calls: RefCell<Vec<String>>,
        pub out: RefCell<Vec<u8>>,
        pub err: RefCell<String>,
    }

    impl Fake {
        /// Nothing is known yet. The library forgets what an earlier test did in this thread.
        pub fn new() -> Self {
            library::start(None);
            Self { notices: Some("none".into()), ..Self::default() }
        }

        pub fn block(&self, data: &[u8], codec: Codec) -> String {
            let key = cid(data, codec);
            self.blocks.borrow_mut().insert(key.clone(), data.to_vec());
            key
        }

        /// A published document with these rules, which names these older pages. Returns its CID.
        pub fn document(&self, rules: &Catalog, older: &[String]) -> String {
            let get = |key: &str, _| self.blocks.borrow().get(key).cloned().ok_or_else(|| invalid!("No block {key}"));
            // A rule with a made-up CID has a model with one.
            let model = |key: &str| {
                let rule = property_dag::read(&get, key).ok().or_else(|| self.rules.get(key).cloned());
                rule.map_or_else(|| cid(b"model", Codec::Dag), |rule| identity::model_cid(rule.model()))
            };
            let row = |(name, key): (&String, &String)| {
                let text = |kind: &str| rules.notes.get(name).and_then(|note| note.get(kind)).cloned();
                document::Rule {
                    name: name.clone(),
                    rule: key.clone(),
                    model: model(key),
                    summary: text("summary"),
                    fail: text("fail"),
                    details: text("details"),
                    names: rules.names.get(name).cloned(),
                    ..document::Rule::default()
                }
            };
            let word = |(model, note): (&String, &crate::catalog::Note)| document::Model {
                model: model.clone(),
                name: note["name"].clone(),
                summary: note.get("summary").cloned(),
                gaps: note.get("gaps").cloned(),
                details: note.get("details").cloned(),
                ..document::Model::default()
            };
            let (models, rules) = (rules.models.iter().map(word).collect(), rules.entries.iter().map(row).collect());
            let mut document = Document { rules, models, older: older.to_vec(), ..Document::default() };
            document.sort();
            self.block(&document.raw().unwrap(), Codec::Dag)
        }

        /// What a domain says, if it can be reached.
        fn record(&self, domain: &str, named: Option<&String>) -> Result<Record> {
            let has = |list: &[String]| list.iter().any(|known| known == domain);
            match named {
                Some(key) => Ok(Record::Link(key.clone())),
                None if has(&self.absent) => Ok(Record::Nothing { proved: true }),
                None if has(&self.unproved) => Ok(Record::Nothing { proved: false }),
                None => Err(invalid!("offline")),
            }
        }

        /// A published rule. Returns its property CID.
        pub fn publish(&self, rule: &Rule) -> String {
            property_dag::publish_models(&|data, codec| Ok(self.block(data, codec)), &[&**rule.model()]).unwrap();
            self.block(rule, Codec::Raw);
            self.block(&identity::predicate(rule).unwrap(), Codec::Dag)
        }

        /// A published proof. Returns its CID.
        pub fn offer(&mut self, prop: &str, code: &[u8], proof: &[u8]) -> String {
            let key = self.block(proof, Codec::Raw);
            self.proofs.entry((prop.into(), hex(&sha256(code)))).or_default().push(key.clone());
            self.indexed = true;
            key
        }

        /// A proof that only this index lists. Returns its CID.
        pub fn list(&mut self, index: &str, prop: &str, code: &[u8], proof: &[u8]) -> String {
            let key = self.block(proof, Codec::Raw);
            let listed = self.indexes.entry(index.into()).or_default();
            listed.entry((prop.into(), hex(&sha256(code)))).or_default().push(key.clone());
            key
        }

        /// What a source lists: one that is only a name here, or a real block. Others have nothing.
        fn listing(&self, source: &str) -> Result<Listing> {
            self.asked.borrow_mut().push(source.into());
            crate::need!(!self.broken.iter().any(|known| known == source), "It is gone");
            if let Some(known) = self.indexes.get(source) {
                let rows = known.iter().flat_map(|((property, digest), proofs)| {
                    let row = |proof: &String| Listed {
                        property: property.clone(),
                        digest: digest.clone(),
                        proof: proof.clone(),
                    };
                    proofs.iter().map(row).collect::<Vec<_>>()
                });
                let more = self.pages.get(source).cloned().unwrap_or_default();
                return Ok(Listing { proofs: rows.collect(), more });
            }
            let known = self.blocks.borrow().contains_key(source);
            if known { self.index(source) } else { Ok(Listing::default()) }
        }

        /// Write a file into the folder and return its path as an argument.
        pub fn file(&self, name: &str, data: impl AsRef<[u8]>) -> String {
            let path = self.folder.path().join(name);
            std::fs::write(&path, data).unwrap();
            path.to_str().unwrap().into()
        }

        /// What was printed since the last call.
        pub fn printed(&self) -> String {
            String::from_utf8(self.out.take()).unwrap()
        }

        /// The calls that start with this word, since the last call.
        pub fn called(&self, word: &str) -> usize {
            self.calls.take().iter().filter(|call| call.starts_with(word)).count()
        }

        fn call(&self, text: String) {
            self.calls.borrow_mut().push(text);
        }

        /// Fail if the service still has a block to lose.
        fn lose(&self, left: &Cell<u32>, method: &str) -> Result {
            if left.get() == 0 {
                return Ok(());
            }
            left.set(left.get() - 1);
            self.newer.set(self.newer.get() + 1);
            Err(Error::new(Kind::Behind, format!("{method} failed: hash is not currently canonical")))
        }

        fn key(snapshot: &Snapshot, source: &str) -> (String, String) {
            (snapshot.address.clone().unwrap_or_default(), source.into())
        }
    }

    impl World for Fake {
        fn folder(&self) -> &Path {
            self.folder.path()
        }

        fn authored(&self) -> Result<bool> {
            Ok(self.terms.is_some())
        }

        fn terms(&self, _: bool) -> Result<Terms> {
            self.terms.clone().ok_or_else(|| invalid!("No project"))
        }

        fn described(&self, terms: &Terms) -> Result<Catalog> {
            let entries = terms.iter().map(|(name, rule)| Ok((name.clone(), identity::property_id(rule)?)));
            Catalog::new(entries.collect::<Result<_>>()?, BTreeMap::new(), BTreeMap::new())
        }

        fn domain(&self, domain: &str, browse: bool) -> Result<(String, bool)> {
            self.call(format!("domain {domain}"));
            let proved = !self.unsigned.iter().any(|known| known == domain);
            crate::need!(proved || browse, "Unsigned");
            self.domains.get(domain).map(|key| (key.clone(), proved)).ok_or_else(|| invalid!("offline"))
        }

        fn present(&self, domain: &str) -> Result<Record> {
            self.call(format!("present {domain}"));
            self.record(domain, self.domains.get(domain))
        }

        fn get(&self, key: &str, limit: usize) -> Result<Vec<u8>> {
            self.call(format!("get {key}"));
            let there = self.hosts.get(key).is_none_or(|host| self.asked.borrow().contains(host));
            let data = self.blocks.borrow().get(key).cloned();
            data.filter(|data| there && data.len() <= limit)
                .ok_or_else(|| crate::error::Error::new(crate::error::Kind::Ipfs, format!("No block {key}")))
        }

        fn pending(&self) -> Option<PathBuf> {
            self.pending.clone()
        }

        fn publisher(&self) -> Result {
            self.call("publisher".into());
            Ok(())
        }

        fn parcel(&self) -> Result<Parcel> {
            self.parcel.clone().ok_or_else(|| invalid!("Run ethotype build again"))
        }

        fn put(&self, data: &[u8], codec: Codec) -> Result<String> {
            let key = self.block(data, codec);
            self.call(format!("put {key}"));
            Ok(key)
        }

        fn keep(&self, data: &[u8]) -> Result<(String, Option<Error>)> {
            self.put(data, Codec::Dag).map(|key| (key, None))
        }

        fn holds(&self, key: &str) -> bool {
            self.blocks.borrow().contains_key(key)
        }

        fn hand_over(&self, address: &str, names: &[String], document: &[u8]) -> Result<Vec<u8>> {
            self.call(format!("hand over {address} {}", names.join(" ")).trim_end().into());
            self.block(document, Codec::Dag);
            self.answers.get(address).cloned().ok_or_else(|| invalid!("offline"))
        }

        fn rule(&self, key: &str) -> Result<Rule> {
            self.call(format!("rule {key}"));
            let read = || property_dag::read(&|key, limit| self.get(key, limit), key);
            self.rules.get(key).cloned().map_or_else(read, Ok)
        }

        fn discover(
            &self,
            source: &str,
            prop: &str,
            digest: &str,
            visit: &mut dyn FnMut(String) -> Result<bool>,
        ) -> Result<Option<Error>> {
            let direct = self.proofs.get(&(prop.to_string(), digest.to_string()));
            if source != NOBODY {
                // The real search, unless this world has a proof without saying who lists it.
                let ask = |source: &str| self.listing(source);
                return if direct.is_some() { Ok(None) } else { ipfs::discover(source, &ask, prop, digest, visit) };
            }
            self.call(format!("discover {prop}"));
            for key in direct.into_iter().flatten() {
                if !visit(key.clone())? {
                    break;
                }
            }
            Ok(None)
        }

        fn searched(&self) -> Result<Vec<String>> {
            Ok([vec![NOBODY.into()], self.sources()?].concat())
        }

        fn sources(&self) -> Result<Vec<String>> {
            ipfs::indexes(self.chosen.as_deref(), &library::sources())
        }

        fn asks_indexers(&self) -> bool {
            self.chosen.is_none()
        }

        fn index(&self, source: &str) -> Result<Listing> {
            if self.indexes.contains_key(source) || self.broken.iter().any(|known| known == source) {
                return self.listing(source);
            }
            let raw = self.get(source, crate::limits::BLOCK)?;
            if valid(source, Codec::Raw) { Listing::raw(&raw) } else { Listing::decode(&raw) }
        }

        fn indexed(&self) -> Result<bool> {
            // One that is down is a place to look all the same.
            let known = |source: &String| {
                self.indexes.contains_key(source)
                    || self.blocks.borrow().contains_key(source)
                    || self.broken.contains(source)
            };
            Ok(self.indexed || self.sources()?.iter().any(known))
        }

        fn subject(&self, target: &Target) -> Result<Snapshot> {
            match target {
                Target::Address(address) => {
                    self.call(format!("subject {address}"));
                    let found = self.contracts.get(address).cloned();
                    let mut found = found.ok_or_else(|| invalid!("No contract at {address}"))?;
                    if self.newer.get() > 0 {
                        found.block_hash = found.block_hash.map(|hash| format!("{hash}{}", self.newer.get()));
                    }
                    Ok(found)
                }
                Target::File(path) => Ok(Snapshot::local(lean::runtime::read_runtime(path)?)),
            }
        }

        fn provenance(&self, snapshot: &Snapshot) -> String {
            if snapshot.block_hash.is_some() { "source=ethereum" } else { "source=runtime" }.into()
        }

        fn observe(&self, snapshot: &Snapshot, source: &str) -> Result<U256> {
            let key = Self::key(snapshot, source);
            self.call(format!("observe {} {source}", key.0));
            self.lose(&self.lost, "eth_getStorageAt")?;
            self.values.get(&key).copied().ok_or_else(|| invalid!("Cannot observe {source}"))
        }

        fn fork(&self, snapshot: &Snapshot) -> Option<String> {
            self.call(format!("fork {}", Self::key(snapshot, "").0));
            self.fork.clone()
        }

        fn dependency(&self, snapshot: &Snapshot, source: &str) -> Result<String> {
            let key = Self::key(snapshot, source);
            self.call(format!("dependency {} {source}", key.0));
            self.links.get(&key).cloned().ok_or_else(|| invalid!("Cannot follow {source}"))
        }

        fn at(&self, snapshot: &Snapshot, address: &str) -> Result<Snapshot> {
            self.call(format!("at {address}"));
            self.lose(&self.astray, "eth_getCode")?;
            let mut found = self.contracts.get(address).cloned().ok_or_else(|| invalid!("Not deployed"))?;
            (found.block_hash, found.time) = (snapshot.block_hash.clone(), snapshot.time);
            Ok(found)
        }

        fn notice_setting(&self) -> Option<String> {
            self.notices.clone()
        }

        fn notices(&self, source: &Source) -> Receiver<Answer> {
            self.call(format!("notices {source}"));
            let (send, receive) = mpsc::channel();
            if self.silent.contains(&source.to_string()) {
                self.open.borrow_mut().push(send);
                return receive;
            }
            if let Some((lookup, _)) = self.slowly.clone() {
                let (source, blocks, now) = (source.clone(), self.blocks.borrow().clone(), self.clock.get());
                let get = move |key: &str, _| blocks.get(key).cloned().ok_or_else(|| invalid!("offline"));
                thread::spawn(move || drop(send.send(notices::read(&source, &*lookup, &get, &|| now))));
                return receive;
            }
            let lookup = |domain: &str| self.record(domain, self.noticed.get(domain));
            let answer = notices::read(source, &lookup, &|key, limit| self.get(key, limit), &|| self.clock.get());
            send.send(answer).unwrap();
            receive
        }

        fn patience(&self) -> Duration {
            self.slowly.as_ref().map_or(Duration::from_millis(5), |(_, patience)| *patience)
        }

        fn now(&self) -> u64 {
            self.clock.get()
        }

        fn require(&self) -> Result {
            Ok(())
        }

        fn inspect(&self, rule: &Rule, name: Option<&str>) -> Result<String> {
            self.call(format!("inspect {}", identity::property_id(rule)?));
            Ok(name.unwrap_or("True").into())
        }

        fn names(&self, key: &str) -> Option<String> {
            library::names(key)
        }

        fn named(&self, rule: &Rule, names: &[u8]) -> Result<std::result::Result<String, String>> {
            self.call(format!("named {}", identity::property_id(rule)?));
            let text = String::from_utf8_lossy(names).into_owned();
            Ok(if text.starts_with("ethotype-names-v1") { Ok(text) } else { Err("they are something else".into()) })
        }

        fn saved(&self, reference: &str, _: &[u8]) -> Vec<(PathBuf, Vec<u8>)> {
            let label = format!(".{}.", reference.rsplit('/').next().unwrap());
            self.saved.iter().filter(|(path, _)| path.to_string_lossy().contains(&label)).cloned().collect()
        }

        fn verify(
            &self,
            prop: &str,
            codes: &[Vec<u8>],
            rows: &[Vec<U256>],
            evidence: &[Evidence],
        ) -> Result<Vec<Verdict>> {
            self.verified.borrow_mut().push((prop.into(), codes.into(), rows.into(), evidence.into()));
            if let Some(found) = self.rows.borrow_mut().pop_front() {
                return Ok(found);
            }
            let verdict = self.verdicts.borrow_mut().pop_front().unwrap_or(Verdict::Unknown);
            Ok(vec![verdict; rows.len()])
        }

        fn terminal(&self) -> bool {
            self.people
        }

        fn write(&self, data: &[u8]) -> Result {
            self.out.borrow_mut().extend(data);
            Ok(())
        }

        fn progress(&self, text: &str) {
            *self.err.borrow_mut() += &format!("{text}\n");
        }
    }
}
