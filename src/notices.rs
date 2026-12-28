//! Notices of publishers. What they say can take trust away from a verdict, and it can never add any.
//!
//! Lean checks proofs. Nothing checks that a model describes Ethereum, and a published model cannot be corrected,
//! because its CID follows from its content. So a publisher says which rules, models and programs are known to be wrong
//! or outdated, and from when to when a model describes a chain. A check reads what its sources say and withholds a
//! verdict that they speak against.
//!
//! A source publishes a document or, as in version 0.3, a root with a list of notices. Both become the same rows here,
//! and `document.rs` judges them. So the answer does not depend on the format.
//!
//! Nothing here sees a verdict, a proof or what a rule means. The rows are searched for the CIDs of the rule and its
//! model and for the programs, and what goes back to the check is an `Effect`: the verdict stands, or it is withheld. So
//! no list, source, setting or failure can make a PASS or a FAIL, choose a proof or change a rule.
use crate::{
    cache, catalog,
    content::{self, Codec, hex, unhex, valid},
    display,
    document::{self, Described, Document, ETHEREUM, OUTDATED, Place, Replaced, Used},
    domains::{self, Record},
    error::Result,
    ethereum::Snapshot,
    http, identity, invalid, json,
    lean::modules::lock_within,
    limits,
    models::Rule,
    need, project,
    root::{self, Publisher},
    sys,
    world::World,
};
use serde_json::{Value, json};
use std::{
    cell::{Cell, RefCell},
    collections::BTreeMap,
    fmt,
    fs::File,
    panic::{AssertUnwindSafe, catch_unwind},
    path::PathBuf,
    rc::Rc,
    slice,
    sync::mpsc::{self, Receiver, RecvTimeoutError},
    thread,
    time::{Duration, Instant},
};

pub const FORMAT: &str = "pcc-notices-v1";
/// A list is one block of canonical JSON, like a catalog.
pub const LIMIT: usize = catalog::LIMIT;
const MAX_MODELS: usize = 64;
/// Notices about one model in one list.
const MAX_NOTICES: usize = 8;
/// The reason of a notice, in characters, on one line. Nobody verifies it.
pub(crate) const REASON: usize = 160;
/// The name of a kind, in characters.
pub(crate) const KIND: usize = 32;
/// 9999-12-31T23:59:59Z. A later time has no date that every reader writes alike.
pub(crate) const LAST_TIME: u64 = 253_402_300_799;
/// The one source that comes with the program. What it says is published like that of every other one. It always names
/// places or a list of notices, so an answer without them is no answer: whoever could give it would hide every notice
/// from everybody.
pub const DEFAULT: &str = "ethotype.eth";
/// The value of ETHOTYPE_NOTICES that lets a command read no list at all.
const NONE: &str = "none";
/// The kind of a replacement that takes a verdict away.
const WRONG: &str = "wrong";
const MAX_SOURCES: usize = 8;
/// The domains that one command asks beside the default, for example for the saved choices of a folder.
const MAX_DOMAINS: usize = 16;
const DAY: u64 = 86_400;
/// A domain is asked again when its copy is this old.
const FRESH: u64 = DAY;
/// A copy that could not be renewed for longer than this is used with a warning.
const OLD: u64 = 7 * DAY;
/// After a lookup that failed, a domain is asked again no sooner than this.
const PAUSE: u64 = 3600;
/// How long a command waits for its lists. The lookups run beside the check, and the time counts from their start.
pub const PATIENCE: Duration = Duration::from_secs(4);
/// How often this time is doubled for a domain that gave no answer in it, each time for the next lookup. A network
/// can be too slow for the usual time, and no lookup outlives its command. In 16 seconds delv can give up and the
/// validator that comes with the program can still find the list.
const LONGER: u32 = 2;
/// How long a command waits at most until another one has written a copy, which takes no time to speak of. The unit
/// tests share one process, and a program that one of them starts holds the locks of all others until it runs.
const TURN: Duration = Duration::from_millis(if cfg!(test) { 1000 } else { 250 });

/// What a publisher says about one model.
#[derive(Debug, Clone, PartialEq)]
pub enum Notice {
    /// The model is known to be wrong.
    Wrong { reason: String },
    /// The model describes the chain with this number, only before this Unix time. It describes no chain that no
    /// notice of this kind names.
    Covers { chain: u64, until: u64, reason: String },
    /// A notice that this version cannot read: a kind from a later version, or a known kind with other fields. It
    /// counts against the model. `whole` is the notice as it was published, so that the list keeps its bytes.
    Unread { kind: String, whole: Value },
}

/// Whether a text of a publisher has one line of 1 to `most` characters.
pub(crate) fn one_line(text: &str, most: usize) -> bool {
    // Line breaks and terminal control characters could imitate other output.
    text.chars().all(content::printable) && (1..=most).contains(&text.chars().count())
}

/// A Unix time as a date, like 2027-01-26T00:00:00Z.
pub fn utc(time: u64) -> String {
    if time > LAST_TIME {
        return format!("the Unix time {time}");
    }
    // The days since 0000-03-01 in eras of 400 years, as in Howard Hinnant's civil_from_days.
    let (days, rest) = (time / DAY + 719_468, time % DAY);
    let (era, day_of_era) = (days / 146_097, days % 146_097);
    let year_of_era = (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let shifted = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * shifted + 2) / 5 + 1;
    let month = if shifted < 10 { shifted + 3 } else { shifted - 9 };
    let year = year_of_era + era * 400 + u64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z", rest / 3600, rest % 3600 / 60, rest % 60)
}

impl Notice {
    /// Read one notice of a list. An error means that the block is no list. A notice that this version cannot read
    /// is no error, because a later version may have written it.
    fn read(value: &Value) -> Result<Self> {
        let wrong = || invalid!("Expected each notice to name its kind");
        let fields = value.as_object().ok_or_else(wrong)?;
        let kind = fields.get("kind").and_then(Value::as_str);
        let kind = kind.filter(|kind| content::slug(kind) && kind.len() <= KIND).ok_or_else(wrong)?;
        let reason = fields.get("reason").and_then(Value::as_str).filter(|text| one_line(text, REASON));
        let number = |name: &str| fields.get(name).and_then(Value::as_u64);
        let known = match (kind, fields.len(), reason) {
            ("wrong", 2, Some(reason)) => Some(Self::Wrong { reason: reason.into() }),
            ("covers", 4, Some(reason)) => match (number("chain"), number("until")) {
                (Some(chain), Some(until)) if chain > 0 && until <= LAST_TIME => {
                    Some(Self::Covers { chain, until, reason: reason.into() })
                }
                _ => None,
            },
            _ => None,
        };
        Ok(known.unwrap_or_else(|| Self::Unread { kind: kind.into(), whole: value.clone() }))
    }

    fn value(&self) -> Value {
        match self {
            Self::Wrong { reason } => json!({"kind": "wrong", "reason": reason}),
            Self::Covers { chain, until, reason } => {
                json!({"chain": chain, "kind": "covers", "reason": reason, "until": until})
            }
            Self::Unread { whole, .. } => whole.clone(),
        }
    }

    /// What a notice must meet that did not come out of `read`.
    fn check(&self) -> Result {
        let (reason, numbers) = match self {
            Self::Wrong { reason } => (reason, true),
            Self::Covers { chain, until, reason } => (reason, *chain > 0 && *until <= LAST_TIME),
            Self::Unread { .. } => return Ok(()),
        };
        need!(
            one_line(reason, REASON),
            "The reason of a notice must be one line of 1 to {REASON} printable characters"
        );
        need!(numbers, "A notice of the kind covers needs the number of a chain and a Unix time before the year 10000");
        Ok(())
    }

    /// What it says, in sentences. The reason is the publisher's and nobody verifies it.
    pub fn text(&self) -> String {
        match self {
            Self::Wrong { reason } => format!("The model is known to be wrong. {reason}"),
            Self::Covers { chain, until, reason } => {
                format!("The model describes chain {chain} only before {}. {reason}", utc(*until))
            }
            Self::Unread { kind, .. } => format!(
                "A notice of the kind {kind}, which this version of Ethotype cannot read. It counts against the \
                 model. Update Ethotype."
            ),
        }
    }

    /// The same as a row of a document. None for a notice about a chain, which `document::covers` reads. A notice that
    /// this version cannot read has no reason there.
    fn replaced(&self, model: &str) -> Option<Replaced> {
        let (kind, reason) = match self {
            Self::Wrong { reason } => (WRONG, reason.clone()),
            Self::Covers { .. } => return None,
            Self::Unread { kind, .. } => (kind.as_str(), String::new()),
        };
        Some(Replaced { old: model.into(), kind: kind.into(), reason, ..Replaced::default() })
    }
}

/// The notices of one publisher, by the CID of the model that they are about.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct List {
    pub models: BTreeMap<String, Vec<Notice>>,
}

impl List {
    /// Checks everything that a published list must meet.
    pub fn new(models: BTreeMap<String, Vec<Notice>>) -> Result<Self> {
        need!(models.len() <= MAX_MODELS, "A list of notices names at most {MAX_MODELS} models");
        for (model, notices) in &models {
            need!(
                valid(model, Codec::Dag),
                "Expected the CID of a model, which ethotype show prints as Definitions, for each notice"
            );
            need!((1..=MAX_NOTICES).contains(&notices.len()), "Expected 1 to {MAX_NOTICES} notices about a model");
            notices.iter().try_for_each(Notice::check)?;
        }
        let list = Self { models };
        need!(list.raw().len() <= LIMIT, "A list of notices has at most 32 KiB of canonical JSON");
        Ok(list)
    }

    pub fn raw(&self) -> Vec<u8> {
        let models = self
            .models
            .iter()
            .map(|(model, notices)| (model.clone(), Value::Array(notices.iter().map(Notice::value).collect())));
        json::canonical(&json!({"format": FORMAT, "models": Value::Object(models.collect())})).into_bytes()
    }
}

/// Read a published list. It must be the canonical JSON of what it says, so that one list has one CID.
pub fn decode(raw: &[u8]) -> Result<List> {
    let wrong = || invalid!("Expected a canonical Ethotype list of notices");
    need!(raw.len() <= LIMIT, "A list of notices has at most 32 KiB of canonical JSON");
    let whole = json::parse(raw)?;
    let fields = whole.as_object().filter(|fields| fields.len() == 2).ok_or_else(wrong)?;
    need!(
        fields.get("format").is_some_and(|format| format == FORMAT),
        "Expected a list of notices in the format {FORMAT}"
    );
    let listed = fields.get("models").and_then(Value::as_object).ok_or_else(wrong)?;
    let mut models = BTreeMap::new();
    for (model, notices) in listed {
        let notices = notices.as_array().ok_or_else(wrong)?;
        models.insert(model.clone(), notices.iter().map(Notice::read).collect::<Result<Vec<_>>>()?);
    }
    let list = List::new(models)?;
    if list.raw() != raw {
        return Err(wrong());
    }
    Ok(list)
}

/// Who says something: a publisher, who also names the rules and the proofs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Source {
    /// One fixed document or root. Its publisher can add nothing to it.
    Cid(String),
    /// The document or root that a domain names now.
    Domain(String),
}

impl Source {
    /// A domain, or the CID of a document or a root. Whoever has the name has checked it.
    fn new(name: &str) -> Self {
        if root::is_key(name) { Self::Cid(name.into()) } else { Self::Domain(name.into()) }
    }

    fn is_default(&self) -> bool {
        matches!(self, Self::Domain(name) if name == DEFAULT)
    }
}

impl fmt::Display for Source {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (Self::Cid(name) | Self::Domain(name)) = self;
        f.write_str(name)
    }
}

/// The sources that ETHOTYPE_NOTICES names: domains and CIDs of documents and roots, or the one word for none.
pub fn chosen(setting: &str) -> Result<Vec<Source>> {
    if setting == NONE {
        return Ok(vec![]);
    }
    let mut found = vec![];
    for name in setting.split(',') {
        if !root::is_key(name) && domains::name(name).is_err() {
            found.clear();
            break;
        }
        let source = Source::new(name);
        if !found.contains(&source) {
            found.push(source);
        }
    }
    need!(
        (1..=MAX_SOURCES).contains(&found.len()),
        "Set ETHOTYPE_NOTICES to 1–{MAX_SOURCES} comma-separated domains or CIDs of documents, or to {NONE}"
    );
    Ok(found)
}

/// The sources for rules from these domains and CIDs, each once: the ones that ETHOTYPE_NOTICES names, or these and the
/// default.
fn sources(chosen: Option<Vec<Source>>, from: &[&str]) -> Vec<Source> {
    let named = from.iter().chain([&DEFAULT]).map(|name| Source::new(name));
    let mut found: Vec<Source> = vec![];
    for source in chosen.unwrap_or_else(|| named.collect()) {
        if !found.contains(&source) {
            found.push(source);
        }
    }
    found
}

/// What a source publishes, as far as it can speak against a verdict.
#[derive(Debug, Clone, PartialEq)]
pub enum Published {
    /// The list of notices that a root of version 0.3 names.
    List(List),
    /// A document that has only what counts here.
    Document(Box<Document>),
    /// Its root names no list, or the domain has no root and a proof of that. Everything else that cannot be read is an
    /// error, because nobody knows then what the publisher says.
    Nothing,
}

/// The one shape that both formats have here, so that one judgment serves both.
#[derive(Debug, Clone, PartialEq, Default)]
struct Said {
    replaced: Vec<Replaced>,
    /// Each of these is a list of its own, which its own latest rows decide. A document is one, and so is each notice of
    /// version 0.3 about a chain.
    places: Vec<Vec<Place>>,
    indexers: Vec<String>,
}

impl Published {
    /// The other parts of a document serve other commands, and its blocks can be large.
    pub fn document(Document { replaced, places, indexers, .. }: Document) -> Self {
        Self::Document(Box::new(Document { replaced, places, indexers, ..Document::default() }))
    }

    /// The error for an answer that `DEFAULT` never gives.
    fn whole(&self) -> Result {
        match self {
            Self::Nothing => Err(invalid!("The answer says that there is none, but {DEFAULT} always has one")),
            Self::Document(document) if document.places.is_empty() => {
                Err(invalid!("The answer names no places, but {DEFAULT} always has some"))
            }
            _ => Ok(()),
        }
    }

    fn said(&self) -> Said {
        match self {
            Self::Nothing => Said::default(),
            Self::Document(document) => Said {
                replaced: document.replaced.clone(),
                places: vec![document.places.clone()],
                indexers: document.indexers.clone(),
            },
            Self::List(list) => {
                let models = list.models.iter();
                let rows = models.flat_map(|(model, notices)| notices.iter().filter_map(|row| row.replaced(model)));
                Said { replaced: rows.collect(), places: document::covers(list), indexers: vec![] }
            }
        }
    }
}

/// What a domain or the document behind a CID says, as this command has read it.
#[derive(Clone)]
struct Heard {
    source: Source,
    at: u64,
    /// None for a root of version 0.3. It has its notices elsewhere, and this command has not read them.
    said: Option<Published>,
    /// Anybody can forge an answer without a signature. It takes no notice away, so it only adds what `ethotype show` and
    /// `ethotype list` print. No check reads one.
    proved: bool,
}

thread_local! {
    /// The documents that this command has read itself, with the time at which their domain named them. What they say
    /// counts at once, and nobody has to be asked for it. A command runs in one thread.
    static HEARD: RefCell<Vec<Heard>> = const { RefCell::new(vec![]) };
}

/// Begin a command. It has read nothing.
pub fn begin() {
    HEARD.with_borrow_mut(Vec::clear);
}

/// Note what this command has read from a domain or behind a CID, and keep it for the next one. The domain named it at
/// the time `at`, and it is `now` by now, because its block took a while.
pub fn heard(source: &str, at: u64, now: u64, Document { replaced, places, indexers, .. }: &Document, proved: bool) {
    let (replaced, places, indexers) = (replaced.clone(), places.clone(), indexers.clone());
    let said = Published::Document(Box::new(Document { replaced, places, indexers, ..Document::default() }));
    let source = Source::new(source);
    if proved {
        take(&source, &Kept::default(), Answer { at, said: Ok(said.clone()) }, now, false);
    }
    HEARD.with_borrow_mut(|heard| heard.push(Heard { source, at, said: Some(said), proved }));
}

/// Note that this command has read a root of version 0.3 there.
pub fn heard_root(source: &str, at: u64, proved: bool) {
    HEARD.with_borrow_mut(|heard| heard.push(Heard { source: Source::new(source), at, said: None, proved }));
}

/// What the publisher of a list of rules says there about each of them that is wrong or outdated, by the CID of the rule.
pub fn remarks(source: &str) -> BTreeMap<String, String> {
    let source = Source::new(source);
    let known = |heard: &Vec<Heard>| heard.iter().rev().find(|heard| heard.source == source).cloned();
    let heard = HEARD.with_borrow(known);
    let proved = heard.as_ref().is_some_and(|heard| heard.proved);
    let mut published: Vec<_> = heard.into_iter().filter_map(|heard| heard.said).collect();
    // An answer without a signature takes away nothing that an earlier one with a signature has said.
    if let Source::Domain(domain) = &source
        && !proved
    {
        // However old it is.
        published.extend(load(domain, u64::MAX).and_then(|kept| kept.read).map(|read| read.published));
    }
    let voice = |published: &Published| Voice {
        source: source.to_string(),
        author: true,
        home: source.is_default(),
        said: Rc::new(published.said()),
    };
    let voices: Vec<_> = published.iter().map(voice).collect();
    let about = |old: &String| {
        let told = replacements(&voices, Used::Rule(old));
        let texts: Vec<_> = together(told.iter()).into_iter().map(|(_, told)| &*told.text).collect();
        (old.clone(), texts.join(" "))
    };
    let found = voices.iter().flat_map(|voice| &voice.said.replaced).map(|row| about(&row.old));
    found.filter(|(_, text)| !text.is_empty()).collect()
}

/// What a source answered, and when.
#[derive(Debug)]
pub struct Answer {
    /// The Unix time at which the domain named its block. The command can need the answer much later.
    pub at: u64,
    pub said: Result<Published>,
}

pub fn read(
    source: &Source,
    lookup: &dyn Fn(&str) -> Result<Record>,
    get: &dyn Fn(&str, usize) -> Result<Vec<u8>>,
    now: &dyn Fn() -> u64,
) -> Answer {
    let record = match source {
        Source::Cid(key) => Ok(Record::Link(key.clone())),
        Source::Domain(domain) => lookup(domain),
    };
    // The domain can name another block while this one and the list that it names are on their way.
    let at = now();
    let said = record.and_then(|record| match record {
        Record::Link(key) => published(get, &key),
        Record::Nothing { proved: true } => Ok(Published::Nothing),
        // Anybody on the way can say "no record" where nothing proves it.
        Record::Nothing { proved: false } => {
            Err(invalid!("No record was found, and nothing proves that there is none"))
        }
    });
    Answer { at, said }
}

/// What the block with this CID says: a document, or a root of version 0.3 with the list that it names.
fn published(get: &dyn Fn(&str, usize) -> Result<Vec<u8>>, key: &str) -> Result<Published> {
    let limit = if valid(key, Codec::Dag) { limits::BLOCK } else { catalog::LIMIT };
    match Publisher::decode(key, &get(key, limit)?)? {
        Publisher::Document(document) => Ok(Published::document(*document)),
        Publisher::Root(root) => match root.notices {
            Some(list) => decode(&get(&list, LIMIT)?).map(Published::List),
            None => Ok(Published::Nothing),
        },
    }
}

/// Ask a source beside everything else that the command does. The answer comes later, or never. The project in this
/// directory has the blocks of a root that was built here, and nobody else has them before they are published.
pub fn ask(source: &Source) -> Receiver<Answer> {
    let (send, receive) = mpsc::channel();
    let source = source.clone();
    let work = move || {
        let read = || read(&source, &domains::soon, &project::get, &sys::now);
        let bug = |_| Answer { at: sys::now(), said: Err(invalid!("The lookup ended with a bug in Ethotype")) };
        let _ = send.send(catch_unwind(AssertUnwindSafe(read)).unwrap_or_else(bug));
    };
    // Without a thread nobody answers. The reader takes that for a lookup that failed.
    let _ = thread::Builder::new().spawn(work);
    receive
}

/// What a domain said when this machine last read it.
#[derive(Debug, Clone, PartialEq)]
struct Read {
    /// The Unix time of that. None if the clock was set back since, so that nobody knows how long ago it was.
    at: Option<u64>,
    published: Published,
}

impl Read {
    fn age(&self, now: u64) -> Option<u64> {
        self.at.map(|at| now.saturating_sub(at))
    }
}

/// What this machine keeps of a domain.
#[derive(Debug, Clone, PartialEq, Default)]
struct Kept {
    /// When the domain was last asked, with or without an answer. Unix time. None if it never was, or if the clock
    /// was set back since.
    asked: Option<u64>,
    /// How often the time for an answer is doubled at the next lookup.
    slow: u32,
    /// The last answer.
    read: Option<Read>,
}

impl Kept {
    /// A list is written as version 0.3 did it, and that version takes a copy with a document for none. None for what has
    /// no encoding, which nothing that was read is.
    fn raw(&self) -> Option<Vec<u8>> {
        let mut record = json!({"asked": self.asked});
        if self.slow > 0 {
            record["slow"] = json!(self.slow);
        }
        if let Some(read) = &self.read {
            record["read"] = json!(read.at);
            match &read.published {
                Published::List(list) => record["list"] = json!(String::from_utf8_lossy(&list.raw())),
                Published::Document(document) => record["document"] = json!(hex(&document.raw().ok()?)),
                Published::Nothing => {}
            }
        }
        Some(json::canonical(&record).into_bytes())
    }

    /// None for anything that this program did not write. A time that is still to come was written before the
    /// clock was set back. It says nothing any more, but what the domain said then still counts.
    fn parse(raw: &[u8], now: u64) -> Option<Self> {
        let record = json::parse(raw).ok()?;
        let known = |name: &String| ["asked", "slow", "read", "list", "document"].contains(&&**name);
        record.as_object().filter(|record| record.keys().all(known))?;
        let past = |time: &Value| match time {
            Value::Null => Some(None),
            time => time.as_u64().map(|time| Some(time).filter(|time| *time <= now)),
        };
        let asked = past(record.get("asked")?)?;
        let slow = record.get("slow").map_or(Some(0), Value::as_u64)?.min(LONGER.into()) as u32;
        let read = match record.get("read") {
            None => None,
            Some(at) => {
                let published = match (record.get("list"), record.get("document")) {
                    (None, None) => Published::Nothing,
                    (Some(text), None) => Published::List(decode(text.as_str()?.as_bytes()).ok()?),
                    (None, Some(text)) => {
                        Published::document(Document::decode(&unhex(text.as_str()?.as_bytes())?).ok()?)
                    }
                    (Some(_), Some(_)) => return None,
                };
                Some(Read { at: past(at)?, published })
            }
        };
        Some(Self { asked, slow, read })
    }
}

#[cfg(not(test))]
fn directory() -> Option<PathBuf> {
    cache::directory("notices")
}

/// Tests never touch the real folder. It is beside the one that the library of a test uses, if that has one.
#[cfg(test)]
fn directory() -> Option<PathBuf> {
    crate::library::directory().map(|root| root.with_file_name("notices"))
}

fn load(domain: &str, now: u64) -> Option<Kept> {
    let path = directory().filter(|_| domains::name(domain).is_ok())?.join(format!("{domain}.json"));
    if !sys::regular(&path) {
        return None;
    }
    // Version 0.2 can have kept that the default has no list, when that name was like every other.
    let whole = |kept: &Kept| domain != DEFAULT || kept.read.as_ref().is_none_or(|read| read.published.whole().is_ok());
    // A document takes two digits for each byte.
    Kept::parse(&sys::read_limited(&path, 2 * limits::BLOCK + 4 * LIMIT).ok()??, now).filter(whole)
}

/// A cache that cannot be written must not break a check.
fn store(domain: &str, copy: &Kept) {
    if let (Some(root), Some(raw)) = (directory().filter(|_| domains::name(domain).is_ok()), copy.raw()) {
        let _ = cache::write(&root, &format!("{domain}.json"), &raw);
    }
}

/// Hold back the other commands that write a copy until the result is dropped, so that none of them replaces what
/// this one has not seen. If that is not possible, the command goes on without it.
fn turn() -> Option<File> {
    let root = directory()?;
    cache::prepare(&root).ok()?;
    lock_within(&root.join(".lock"), TURN).ok()?
}

/// What a command uses in place of a list that it could not read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Instead {
    Nothing,
    /// A copy that was read so many seconds ago. None if the clock was set back since.
    Copy(Option<u64>),
}

/// Why the list of a source may lack a notice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Problem {
    why: String,
    instead: Instead,
}

/// What a command has of one source in the end.
#[derive(Debug)]
struct Got {
    source: Source,
    /// Without any rows if the source has none, or none that could be read. Then there is a problem.
    said: Rc<Said>,
    problem: Option<Problem>,
}

/// A copy in place of an answer. It is a problem if there is none, or if it is old or of unknown age.
fn fallback(source: &Source, read: Option<&Read>, why: String, now: u64) -> Got {
    let source = source.clone();
    let Some(read) = read else {
        return Got { source, said: Rc::default(), problem: Some(Problem { why, instead: Instead::Nothing }) };
    };
    let age = read.age(now);
    let problem = age.is_none_or(|age| age > OLD).then_some(Problem { why, instead: Instead::Copy(age) });
    Got { source, said: read.published.said().into(), problem }
}

/// What an answer leaves: what the command uses, and in `kept` what the machine keeps of a domain for the next
/// command. `kept` is what it keeps now, which can be more than it had when the command began to ask.
fn settle(source: &Source, kept: &mut Kept, answer: Answer, now: u64) -> Got {
    // The clock can have been set back since the answer.
    let at = answer.at.min(now);
    let whole = |said: Published| if source.is_default() { said.whole().map(|()| said) } else { Ok(said) };
    let read = answer.said.and_then(whole);
    kept.asked = kept.asked.max(Some(at));
    match read {
        Ok(published) => {
            kept.slow = 0;
            let new = Read { at: Some(at), published };
            // Another command can have read the list after this answer came. Then that one counts here too.
            let read = match kept.read.take() {
                Some(other) if other.at > new.at => other,
                _ => new,
            };
            let said = kept.read.insert(read).published.said().into();
            Got { source: source.clone(), said, problem: None }
        }
        Err(err) => fallback(source, kept.read.as_ref(), http::escaped(&err.text, 200), now),
    }
}

/// Take an answer in, and keep it for the next command. `before` is what the machine kept when this command began to ask.
/// `late`: there was no answer in the time for it.
fn take(source: &Source, before: &Kept, answer: Answer, now: u64, late: bool) -> Got {
    let mut kept = before.clone();
    let _turn = match source {
        Source::Domain(domain) => {
            let turn = turn();
            // Another command can have written the copy meanwhile, or somebody has removed it.
            if let Some(copy) = load(domain, now) {
                kept = Kept { read: copy.read.clone().or(kept.read), ..copy };
            }
            turn
        }
        Source::Cid(_) => None,
    };
    let got = settle(source, &mut kept, answer, now);
    if late {
        kept.slow = (before.slow + 1).min(LONGER);
    }
    if let Source::Domain(domain) = source {
        store(domain, &kept);
    }
    got
}

/// A lookup that is under way.
struct Asked {
    source: Source,
    /// What the machine kept when the lookup began.
    copy: Kept,
    answer: Receiver<Answer>,
}

/// What `ethotype check` does with a verdict because of what the publishers say.
#[derive(Debug, PartialEq, Eq)]
pub enum Effect {
    /// Nobody speaks against the verdict.
    Stands,
    /// Something speaks against the model or its place, and the user accepts the model with this CID in spite of it.
    Accepted(String),
    /// Something speaks against the verdict. The answer is UNKNOWN with this reason.
    Withheld(String),
}

/// One source, and about what its rows count.
struct Voice {
    source: String,
    /// The rule was taken from it.
    author: bool,
    /// It is `DEFAULT`.
    home: bool,
    said: Rc<Said>,
}

/// What follows on a notice that lets a verdict stand.
const ASIDE: &str = " It does not speak against this check.";

/// One row of a source about something that a check uses.
#[derive(Debug, Clone, PartialEq)]
pub struct Told {
    source: String,
    /// What it says, in sentences. The reason is the publisher's and nobody verifies it.
    text: String,
    /// The same as fields for JSON.
    fields: Value,
    /// Whether it speaks against this check.
    against: bool,
}

/// Every row once, with all sources that say the same.
fn together<'a>(told: impl Iterator<Item = &'a Told>) -> Vec<(String, &'a Told)> {
    let mut found: Vec<(Vec<&str>, &Told)> = vec![];
    for told in told {
        let same = |known: &&mut (Vec<&str>, &Told)| (&known.1.text, known.1.against) == (&told.text, told.against);
        match found.iter_mut().find(same) {
            Some((sources, _)) if sources.contains(&&*told.source) => {}
            Some((sources, _)) => sources.push(&told.source),
            None => found.push((vec![&told.source], told)),
        }
    }
    found.into_iter().map(|(sources, told)| (sources.join(" and "), told)).collect()
}

/// Whether this version knows what a replacement says. One without a reason was a notice of version 0.3 that it cannot
/// read.
fn is_known(row: &Replaced) -> bool {
    !row.reason.is_empty() && [WRONG, OUTDATED].contains(&&*row.kind)
}

/// The rows that count for this rule, model or program, each with the name of its source.
fn replacements(voices: &[Voice], used: Used) -> Vec<Told> {
    let what = match used {
        Used::Rule(_) => "rule".to_string(),
        Used::Model(_) => "model".to_string(),
        Used::Program(name) => format!("program {name}"),
    };
    let mut told = vec![];
    for Voice { source, author, home, said } in voices {
        for row in &said.replaced {
            // Each row is asked about alone, so that the user reads all that count and not only the first one.
            let only = |speaks: bool| if speaks { slice::from_ref(row) } else { &[] };
            if document::replaced(used, &[only(*author)], only(*home)).is_none() {
                continue;
            }
            let known = is_known(row);
            let mut text = match (known, row.is_wrong()) {
                (true, true) => format!("The {what} is known to be wrong."),
                (true, false) => format!("The {what} is outdated."),
                (false, _) => format!(
                    "A notice of the kind {}, which this version of Ethotype cannot read. It counts against the \
                     {what}. Update Ethotype.",
                    row.kind
                ),
            };
            let mut fields = json!({"kind": row.kind, "old": row.old});
            if !row.reason.is_empty() {
                text += &format!(" {}", row.reason);
                fields["reason"] = json!(row.reason);
            }
            if let Some(by) = &row.by {
                fields["by"] = json!(by);
                text += &match document::current(&said.replaced, &row.old) {
                    Ok(path) => format!(" The current one is {}.", path.last().unwrap_or(&&**by)),
                    Err(err) => format!(" {}.", err.text),
                };
            }
            if !known {
                fields["unread"] = json!(true);
            }
            // What cannot be read counts, whatever it calls itself.
            told.push(Told { source: source.clone(), text, fields, against: row.is_wrong() || !known });
        }
    }
    told
}

/// The first row after this one, for the same chain, from which on the list no longer names its model.
fn end<'a>(list: &'a [Place], row: &Place) -> Option<&'a Place> {
    let goes_on = |next: &Place| list.iter().any(|same| same.same_time(next) && same.model == row.model);
    list.iter().find(|next| next.chain == row.chain && next.from > row.from && !goes_on(next))
}

/// What a row says about its model, with the row that ends it: in sentences, and as fields for JSON.
fn covered(list: &[Place], row: &Place, end: Option<&Place>) -> (String, Value) {
    // A notice of version 0.3 can say that the model has never described the chain. See `document::covers`.
    let empty = |other: &&Place| other.chain == row.chain && other.from == 0 && other.model.is_none();
    let never = list.iter().find(empty).filter(|_| row.from == LAST_TIME);
    let (from, end) = if never.is_some() { (0, never) } else { (row.from, end) };
    let mut fields = json!({"chain": row.chain, "from": from, "kind": "covers"});
    let mut text = if let Some(fork) = &row.fork {
        // That stays true, so the text has no end for it. The fork can be a future one, and the model can also describe
        // the forks between this one and `end`.
        fields["fork"] = json!(fork);
        let start = if from > 0 { format!(" (from {} on)", utc(from)) } else { String::new() };
        let end = end.map(|end| match &end.fork {
            Some(next) if next != fork => {
                format!(" It is not listed for the fork {next} (from {} on).", utc(end.from))
            }
            _ => format!(" It is not listed from {} on.", utc(end.from)),
        });
        format!("The model describes the fork {fork} of {}{start}.{}", row.chain, end.unwrap_or_default())
    } else {
        let start = if from > 0 { format!(" from {} on", utc(from)) } else { String::new() };
        let and = if from > 0 { ", and" } else { "" };
        let end = end.map(|end| format!("{and} only before {}", utc(end.from)));
        format!("The model describes {}{start}{}.", row.chain, end.unwrap_or_default())
    };
    if let Some(end) = end {
        fields["until"] = json!(end.from);
    }
    let reasons: Vec<&str> = [Some(row), end].into_iter().flatten().filter_map(|row| row.reason.as_deref()).collect();
    if !reasons.is_empty() {
        text += &format!(" {}", reasons.join(" "));
        fields["reason"] = json!(reasons.join(" "));
    }
    (text, fields)
}

/// The row of a list that says whether the model describes this chain now: the last one for it that has begun or, if
/// none has, the first one. Without a time it is the last one.
fn latest<'a>(list: &'a [Place], model: &str, chain: &str, time: Option<u64>) -> Option<&'a Place> {
    let rows = || list.iter().filter(|row| row.chain == chain && row.names(model));
    rows().rfind(|row| time.is_none_or(|time| row.from <= time)).or_else(|| rows().next())
}

/// What the places mean for one check.
#[derive(Default)]
struct Placed {
    told: Vec<Told>,
    /// Why nobody says that the model describes the chain, although this check needs somebody who does.
    unknown: Option<String>,
    /// Why the verdict counts by the time of the block alone, although a row names a fork.
    unconfirmed: Option<String>,
}

/// A source whose list could not be read, and what the check used in its place.
type Unread = (String, Instead);

/// What a check found out about notices, for its result.
#[derive(Debug, Default, PartialEq)]
pub struct Report {
    /// The CID of the model of the rule.
    pub model: String,
    pub notices: Vec<Told>,
    /// Why nobody says that the model describes the chain, if the check needs that.
    pub unknown_place: Option<String>,
    /// Whether the user accepts the model, so that the verdict stands.
    pub accepted: bool,
    /// Why the fork is not confirmed, if the verdict counts and a place names one.
    pub unconfirmed: Option<String>,
    /// The sources whose list could not be read.
    pub unread: Vec<Unread>,
}

impl Report {
    /// Add the fields to the JSON of a result. A result without notices and without a problem has none of them.
    pub fn json(&self, record: &mut Value) {
        let notice = |told: &Told| {
            let mut value = told.fields.clone();
            value["source"] = json!(told.source);
            value["applies"] = json!(told.against);
            value
        };
        if !self.notices.is_empty() || self.unknown_place.is_some() {
            record["model"] = json!(self.model);
        }
        if !self.notices.is_empty() {
            record["notices"] = Value::Array(self.notices.iter().map(notice).collect());
        }
        if let Some(why) = &self.unknown_place {
            record["unknown_place"] = json!(why);
        }
        if self.accepted {
            record["accepted_model"] = json!(self.model);
        }
        if self.unconfirmed.is_some() {
            record["fork_confirmed"] = json!(false);
        }
        let unread = |(source, instead): &Unread| match instead {
            Instead::Nothing => json!({"source": source}),
            Instead::Copy(age) => json!({"copy_age": age, "source": source}),
        };
        if !self.unread.is_empty() {
            record["unread_notice_lists"] = Value::Array(self.unread.iter().map(unread).collect());
        }
    }

    /// The lines of a result for people.
    pub fn rows(&self) -> Vec<(&str, String)> {
        let row = |(sources, told): (String, &Told)| {
            let aside = if told.against { "" } else { ASIDE };
            ("Notice", format!("{sources}: {}{aside}", told.text))
        };
        // The reason of a verdict that was withheld names everything that speaks against it.
        let rows = together(self.notices.iter().filter(|told| self.accepted || !told.against)).into_iter().map(row);
        let place = self.unknown_place.iter().filter(|_| self.accepted).map(|why| ("Chain", why.clone()));
        let fork = self.unconfirmed.iter().map(|why| ("Fork", why.clone()));
        let accepted = format!("the model {} in spite of this", self.model);
        rows.chain(place).chain(fork).chain(self.accepted.then_some(("Accepted", accepted))).collect()
    }
}

/// The lists of one command. Their lookups start with it and run beside everything else, so that a check does
/// not wait for them. A list is read once, however many rules the command checks.
pub struct Watch<'a> {
    world: &'a dyn World,
    /// The sources that ETHOTYPE_NOTICES names. Then every rule has these and no others.
    chosen: Option<Vec<Source>>,
    /// The models that the user accepts in spite of their notices.
    accepted: Vec<String>,
    /// The places that the file of this directory names. They count like those of one more source.
    own: Rc<Said>,
    /// Whether the caller shows the notices of a result itself.
    shown: bool,
    started: Instant,
    asked: RefCell<Vec<Asked>>,
    /// Lookups that had no answer in time. An answer that still comes is kept for the next command.
    late: RefCell<Vec<Asked>>,
    got: RefCell<Vec<Got>>,
    /// How much of what this command has read itself is among these.
    heard: Cell<usize>,
    /// The sources whose problem the user has read.
    told: RefCell<Vec<Source>>,
    /// The lines about notices that the user has read. A catalog has many rules on one model.
    noted: RefCell<Vec<String>>,
}

impl<'a> Watch<'a> {
    /// Start to read the lists for rules from these domains and CIDs. A wrong setting or a wrong place in the file of
    /// this directory is an error, and nothing is checked.
    pub fn start(world: &'a dyn World, from: &[&str], accepted: Vec<String>) -> Result<Self> {
        let chosen = world.notice_setting().map(|setting| chosen(&setting)).transpose()?;
        let path = world.folder().join(catalog::FILE);
        let places = if sys::present(&path) { catalog::places(&path)? } else { vec![] };
        let own = Rc::new(Said { places: vec![places], ..Said::default() });
        let now = world.now();
        let known = |heard: &Heard| (heard.proved && heard.said.is_some()).then(|| heard.source.clone());
        let heard = HEARD.with_borrow(|heard| heard.iter().filter_map(known).collect::<Vec<_>>());
        let (mut asked, mut got, mut others) = (vec![], vec![], 0);
        // Nobody has to ask for what this command has read already.
        for source in sources(chosen.clone(), from).into_iter().filter(|source| !heard.contains(source)) {
            let default = source.is_default();
            let copy = match &source {
                Source::Domain(domain) => load(domain, now).unwrap_or_default(),
                Source::Cid(_) => Kept::default(),
            };
            let read = copy.read.as_ref();
            let since = copy.asked.map(|asked| now.saturating_sub(asked)).filter(|since| *since < PAUSE);
            if let Some(read) = read.filter(|read| read.age(now).is_some_and(|age| age < FRESH)) {
                got.push(Got { source, said: read.published.said().into(), problem: None });
            } else if let Some(since) = since {
                let why = format!("The lookup failed {} minutes ago and is tried again after an hour", since / 60);
                got.push(fallback(&source, read, why, now));
            } else if !default && others == MAX_DOMAINS {
                // The next command asks this one, because it has fresh copies of the others.
                let why = format!("One command asks at most {MAX_DOMAINS} domains");
                got.push(fallback(&source, read, why, now));
            } else {
                others += usize::from(!default);
                let answer = world.notices(&source);
                asked.push(Asked { source, copy, answer });
            }
        }
        Ok(Self {
            world,
            chosen,
            accepted,
            own,
            shown: false,
            started: Instant::now(),
            asked: RefCell::new(asked),
            late: RefCell::default(),
            got: RefCell::new(got),
            heard: Cell::default(),
            told: RefCell::default(),
            noted: RefCell::default(),
        })
    }

    /// The caller shows the notices of a result itself, so they are not also written to stderr.
    pub fn shown_by_caller(mut self, shown: bool) -> Self {
        self.shown = shown;
        self
    }

    /// The lists for a rule that was read through these domains and CIDs, or through none.
    pub fn scope<'s>(&'s self, from: &'s [&'s str]) -> Scope<'s> {
        Scope { watch: self, from }
    }

    /// Take an answer in, and keep it for the next command. None if there was none in the time for it.
    fn keep(&self, asked: &Asked, answer: Option<Answer>) {
        let now = self.world.now();
        let late = answer.is_none();
        let answer = answer.unwrap_or_else(|| {
            let seconds = self.time(asked).as_secs_f32();
            Answer { at: now, said: Err(invalid!("No answer within {seconds} seconds")) }
        });
        self.replace(take(&asked.source, &asked.copy, answer, now, late));
    }

    fn replace(&self, new: Got) {
        let mut got = self.got.borrow_mut();
        got.retain(|got| got.source != new.source);
        got.push(new);
    }

    /// Take in what this command has read itself since the last call. Then nobody waits for another answer of the same
    /// source.
    fn listen(&self) {
        let new = HEARD.with_borrow(|heard| heard.get(self.heard.get()..).unwrap_or_default().to_vec());
        self.heard.set(self.heard.get() + new.len());
        // Whom the user leaves out says nothing here, not even which services there are.
        let counts =
            |heard: &Heard| heard.proved && self.chosen.as_ref().is_none_or(|chosen| chosen.contains(&heard.source));
        for Heard { source, at, said, .. } in new.into_iter().filter(counts) {
            let Some(said) = said else { continue };
            for waiting in [&self.asked, &self.late] {
                waiting.borrow_mut().retain(|asked| asked.source != source);
            }
            let answer = Answer { at, said: Ok(said) };
            self.replace(take(&source, &Kept::default(), answer, self.world.now(), false));
        }
    }

    /// How long this command waits for this answer, counted from the start of the lookups.
    fn time(&self, asked: &Asked) -> Duration {
        self.world.patience() * (1 << asked.copy.slow)
    }

    /// Wait for the answers that are still to come, until the time of this command for them is over. One that came
    /// after its time counts for the rules that follow.
    fn collect(&self) {
        self.listen();
        let late = self.late.take();
        for asked in self.asked.take() {
            let left = (self.started + self.time(&asked)).saturating_duration_since(Instant::now());
            match asked.answer.recv_timeout(left) {
                Ok(answer) => self.keep(&asked, Some(answer)),
                Err(RecvTimeoutError::Disconnected) => {
                    let said = Err(invalid!("The lookup ended without an answer"));
                    self.keep(&asked, Some(Answer { at: self.world.now(), said }));
                }
                Err(RecvTimeoutError::Timeout) => {
                    // What the machine keeps then says that the lookup failed. A late answer replaces that.
                    self.keep(&asked, None);
                    self.late.borrow_mut().push(asked);
                }
            }
        }
        for asked in late {
            match asked.answer.try_recv() {
                Ok(answer) => self.keep(&asked, Some(answer)),
                Err(_) => self.late.borrow_mut().push(asked),
            }
        }
    }
}

impl Drop for Watch<'_> {
    /// An answer that came after the command stopped waiting, or that no verdict needed, serves the next command.
    fn drop(&mut self) {
        for asked in self.asked.take().into_iter().chain(self.late.take()) {
            if let Ok(answer) = asked.answer.try_recv() {
                self.keep(&asked, Some(answer));
            }
        }
    }
}

/// The lists that count for one rule: those of the domains and CIDs that it was read through, and the default.
#[derive(Clone, Copy)]
pub struct Scope<'a> {
    watch: &'a Watch<'a>,
    from: &'a [&'a str],
}

impl Scope<'_> {
    /// Whether the user wants that nobody is asked.
    fn is_nobody_asked(&self) -> bool {
        self.watch.chosen.as_ref().is_some_and(Vec::is_empty)
    }

    /// Every source that counts here, as far as the command knows it by now.
    fn voices(&self) -> Vec<Voice> {
        let got = self.watch.got.borrow();
        // Whom the user names stands for the author and for the default, so everything that one of them says counts.
        let named = self.watch.chosen.is_some();
        let voice = |source: Source| {
            let got = got.iter().find(|got| got.source == source)?;
            Some(Voice {
                source: source.to_string(),
                author: named || self.from.iter().any(|name| Source::new(name) == source),
                home: named || source.is_default(),
                said: got.said.clone(),
            })
        };
        let own = Voice { source: catalog::FILE.into(), author: true, home: false, said: self.watch.own.clone() };
        sources(self.watch.chosen.clone(), self.from).into_iter().filter_map(voice).chain([own]).collect()
    }

    /// Every source that counts here, and those that could not be read. The user reads once about each of these.
    fn heard(&self) -> (Vec<Voice>, Vec<Unread>) {
        self.watch.collect();
        let got = self.watch.got.borrow();
        let mut unread = vec![];
        for source in sources(self.watch.chosen.clone(), self.from) {
            let known = got.iter().find(|got| got.source == source);
            let unasked = Problem { why: "It was not asked".into(), instead: Instead::Nothing };
            let Some(problem) = known.map_or(Some(&unasked), |got| got.problem.as_ref()) else { continue };
            unread.push((source.to_string(), problem.instead));
            if !self.watch.told.borrow().contains(&source) {
                let copy = match problem.instead {
                    Instead::Copy(Some(age)) => format!("The copy in use is {} days old", age / DAY),
                    Instead::Copy(None) => "The copy in use is of unknown age because the clock was set back".into(),
                    Instead::Nothing => "There is no earlier copy".into(),
                };
                self.watch.world.progress(&format!(
                    "The document of {source} could not be read. {}. {copy}, so a notice can go unseen.",
                    problem.why.trim_end_matches('.')
                ));
                self.watch.told.borrow_mut().push(source);
            }
        }
        (self.voices(), unread)
    }

    /// The services that know more proofs, as `DEFAULT` names them. None if it has the format of version 0.3, if it
    /// could not be read, or if the user leaves it out.
    pub fn indexers(&self) -> Vec<String> {
        self.watch.collect();
        let got = self.watch.got.borrow();
        got.iter().find(|got| got.source.is_default()).map_or(vec![], |got| got.said.indexers.clone())
    }

    /// Whether `DEFAULT` says of any chain that this model describes it. None if nobody could read that or wants to know.
    pub fn is_placed(&self, model: &str) -> Option<bool> {
        self.watch.collect();
        let got = self.watch.got.borrow();
        let got = got.iter().find(|got| got.source.is_default())?;
        let lost = got.problem.as_ref().is_some_and(|problem| matches!(problem.instead, Instead::Nothing));
        (!lost).then(|| got.said.places.iter().flatten().any(|row| row.names(model)))
    }

    /// What the sources say against this rule. For a check that found no proof, so nobody is told whose document could not
    /// be read: there is no verdict that a notice could change.
    pub fn against(&self, prop: &str) -> Option<String> {
        self.watch.collect();
        let told = replacements(&self.voices(), Used::Rule(prop));
        let told = together(told.iter().filter(|told| told.against));
        let texts: Vec<_> = told.iter().map(|(sources, told)| format!("{sources}: {}", told.text)).collect();
        (!texts.is_empty()).then(|| texts.join(" "))
    }

    /// Everything that the sources say about this rule, its model and the programs that check, one line each, as
    /// `ethotype show` prints it.
    pub fn lines(&self, prop: &str, rule: &Rule) -> Result<Vec<String>> {
        let (mut voices, _) = self.heard();
        // Without a signature, what the document of the rule says is only more to read.
        let counted = sources(self.watch.chosen.clone(), self.from);
        let named = |heard: &&Heard| {
            let author = self.from.iter().any(|name| Source::new(name) == heard.source);
            !heard.proved && author && counted.contains(&heard.source)
        };
        let voice = |Heard { source, said, .. }: &Heard| {
            let said = Rc::new(said.as_ref()?.said());
            Some(Voice { source: source.to_string(), author: true, home: source.is_default(), said })
        };
        voices.extend(HEARD.with_borrow(|heard| heard.iter().filter(named).filter_map(voice).collect::<Vec<_>>()));
        let model = identity::model_cid(rule.model());
        let used = [Used::Rule(prop), Used::Model(&model)];
        let mut told: Vec<Told> = used.into_iter().flat_map(|used| replacements(&voices, used)).collect();
        for Voice { source, said, .. } in &voices {
            for list in &said.places {
                let rows: Vec<&Place> = list.iter().filter(|row| row.names(&model)).collect();
                for (at, row) in rows.iter().enumerate() {
                    let last = end(list, row);
                    // Of several forks in a row only the last one says when the model ends.
                    let again = rows.get(at + 1).is_some_and(|next| next.chain == row.chain && end(list, next) == last);
                    let (text, fields) = covered(list, row, last.filter(|_| !again));
                    told.push(Told { source: source.clone(), text, fields, against: false });
                }
            }
        }
        told.extend(display::programs().iter().flat_map(|name| replacements(&voices, Used::Program(name))));
        let lines = together(told.iter()).into_iter();
        Ok(lines.map(|(sources, told)| format!("Notice       {sources}: {}", told.text)).collect())
    }

    /// Say something once for all the rules of a catalog that it is true of.
    fn note(&self, line: String) {
        if !self.watch.noted.borrow().contains(&line) {
            self.watch.world.progress(&line);
            self.watch.noted.borrow_mut().push(line);
        }
    }

    /// Whether the model describes the chain of this contract now. Only a model with parts says what Ethereum does, so a
    /// rule on another one needs nobody who says so. But whoever says that such a model has ended is heard too.
    fn placed(&self, voices: &[Voice], rule: &Rule, model: &str, snapshot: &Snapshot) -> Placed {
        let world = self.watch.world;
        let lists = voices.iter().flat_map(|voice| voice.said.places.iter().map(|list| (&*voice.source, &**list)));
        let lists: Vec<(&str, &[Place])> = lists.filter(|(_, list)| list.iter().any(|row| row.names(model))).collect();
        let tell = |source: &str, list: &[Place], chain: &str, time, why: Option<String>| {
            let row = latest(list, model, chain, time)?;
            let (text, fields) = covered(list, row, end(list, row));
            Some(Told { source: source.into(), text: why.clone().unwrap_or(text), fields, against: why.is_some() })
        };
        // The last word of each list about each of its chains, with the same sentence about this check.
        let all = |more: Option<&str>| {
            let mut told = vec![];
            for (source, list) in &lists {
                for rows in list.chunk_by(|row, next| row.chain == next.chain) {
                    let mut found = tell(source, rows, &rows[0].chain, None, None);
                    if let (Some(told), Some(more)) = (&mut found, more) {
                        (told.text, told.against) = (format!("{} {more}", told.text), true);
                    }
                    told.extend(found);
                }
            }
            told
        };
        // A runtime file is of no chain.
        if snapshot.address.is_none() {
            return Placed { told: all(None), ..Placed::default() };
        }
        let whole = !rule.model().parts().is_empty();
        let needed = whole && !self.is_nobody_asked();
        let nobody = || {
            if whole && !needed {
                self.note(format!(
                    "ETHOTYPE_NOTICES is {NONE}, so nobody was asked whether the model of this rule describes this \
                     chain now."
                ));
            }
            Placed::default()
        };
        if !needed && lists.is_empty() {
            return nobody();
        }
        // What cannot be found out counts against the model.
        let chain = match world.observe(snapshot, "chainid") {
            Ok(number) => format!("{ETHEREUM}{number}"),
            Err(err) => {
                let why = format!("Which chain this check read could not be found out. {err}");
                let told = all(Some(&why));
                return Placed { unknown: told.is_empty().then_some(why), told, ..Placed::default() };
            }
        };
        let known: Vec<_> = lists.iter().filter(|(_, list)| latest(list, model, &chain, None).is_some()).collect();
        if !needed && known.is_empty() {
            return nobody();
        }
        let time = match snapshot.time {
            Some(time) => time,
            // Nobody knows the model on this chain at any time.
            None if known.is_empty() => 0,
            None => {
                let mut told: Vec<Told> =
                    known.iter().filter_map(|(source, list)| tell(source, list, &chain, None, None)).collect();
                for told in &mut told {
                    told.text += " The service did not say which time this block has.";
                    told.against = true;
                }
                return Placed { told, ..Placed::default() };
            }
        };
        let rows: Vec<&[Place]> = known.iter().map(|(_, list)| *list).collect();
        let judge = |fork: Option<&str>| document::describes(&rows, model, &chain, time, fork);
        // No fork has an empty name, so only a row that names one says no to it. Without such a row nobody is asked.
        let named = matches!(judge(None), Described::Yes { .. }) && matches!(judge(Some("")), Described::No(_));
        let fork = if named { world.fork(snapshot) } else { None };
        let told = known.iter().filter_map(|(source, list)| {
            let why = match document::describes(&[list], model, &chain, time, fork.as_deref()) {
                Described::Yes { .. } => None,
                Described::No(why) => Some(format!("{why} This block has the time {}.", utc(time))),
            };
            tell(source, list, &chain, Some(time), why)
        });
        let told: Vec<Told> = told.collect();
        let (unknown, unconfirmed) = match judge(fork.as_deref()) {
            Described::Yes { confirmed } => {
                let why = if fork.is_some() {
                    format!("Not every list that knows the model names the fork of {chain}")
                } else {
                    format!("No service says which fork {chain} runs now")
                };
                let why = format!("{why}, so the fork is not confirmed. The verdict counts by the time of the block.");
                (None, (named && !confirmed).then_some(why))
            }
            Described::No(why) => ((!told.iter().any(|told| told.against)).then_some(why), None),
        };
        Placed { told, unknown, unconfirmed }
    }

    /// What the sources mean for a verdict about this contract. The snapshot says which chain and block the check
    /// read. `report` receives what the result shows.
    pub fn effect(&self, prop: &str, rule: &Rule, snapshot: &Snapshot, report: &mut Option<Report>) -> Result<Effect> {
        let model = identity::model_cid(rule.model());
        let (voices, unread) = self.heard();
        let of_rule = replacements(&voices, Used::Rule(prop));
        let mut of_model = replacements(&voices, Used::Model(&model));
        let placed = self.placed(&voices, rule, &model, snapshot);
        of_model.extend(placed.told);
        let programs = display::programs();
        let of_programs: Vec<Told> =
            programs.iter().flat_map(|name| replacements(&voices, Used::Program(name))).collect();
        let speaks = |told: &[Told]| told.iter().any(|told| told.against);
        let (rule_gone, program_gone) = (speaks(&of_rule), speaks(&of_programs));
        let doubtful = speaks(&of_model) || placed.unknown.is_some();
        // The user can answer for a model and its chain. Another rule or program is there to use in place of this one.
        let accepted = doubtful && !rule_gone && !program_gone && self.watch.accepted.contains(&model);
        let withheld = !accepted && (doubtful || rule_gone || program_gone);
        let spoken = [
            (rule_gone, "this rule"),
            (speaks(&of_model), "the model of this rule"),
            (program_gone, "a program that has checked the proof"),
        ];
        let notices = [of_rule, of_model, of_programs].concat();
        let unconfirmed = placed.unconfirmed.filter(|_| !withheld);
        if !self.watch.shown {
            const ACCEPTED: &str = "You accept the model with --accept-model, so the verdict stands.";
            for (sources, Told { text, against, .. }) in together(notices.iter()) {
                match against {
                    false => self.note(format!("Notice from {sources}: {text}{ASIDE}")),
                    true if accepted => self.note(format!("Notice from {sources}: {text} {ACCEPTED}")),
                    // The reason below says it.
                    true => {}
                }
            }
            placed.unknown.iter().filter(|_| accepted).for_each(|why| self.note(format!("{why} {ACCEPTED}")));
            unconfirmed.iter().for_each(|why| self.note(why.clone()));
        }
        let effect = if withheld {
            let spoken: Vec<&str> = spoken.into_iter().filter(|(speaks, _)| *speaks).map(|(_, what)| what).collect();
            let notice = format!("because a notice speaks against {}", spoken.join(" and "));
            let place = "because nobody says that the model of this rule describes this chain now";
            let causes = [(!spoken.is_empty(), &*notice), (placed.unknown.is_some(), place)];
            let causes: Vec<&str> = causes.into_iter().filter(|(counts, _)| *counts).map(|(_, why)| why).collect();
            let against = together(notices.iter().filter(|told| told.against)).into_iter();
            let mut texts: Vec<String> = against.map(|(sources, told)| format!("{sources}: {}", told.text)).collect();
            texts.extend(placed.unknown.clone());
            let advice = match (program_gone, rule_gone) {
                (true, _) => "A newer Ethotype is needed, and no option lets the verdict count.".into(),
                (_, true) => "No option lets a verdict about this rule count.".into(),
                _ => format!("To let the verdict count anyway, add --accept-model {model}"),
            };
            Effect::Withheld(format!(
                "Lean accepted a proof, but its verdict does not count, {}. {} {advice}",
                causes.join(", and "),
                texts.join(" ")
            ))
        } else if accepted {
            Effect::Accepted(model.clone())
        } else {
            Effect::Stands
        };
        let quiet = notices.is_empty() && placed.unknown.is_none() && unread.is_empty();
        let unknown_place = placed.unknown;
        *report = (!quiet).then_some(Report { model, notices, unknown_place, accepted, unconfirmed, unread });
        Ok(effect)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::cid, domains::SOON, ens::tests::response, ethereum::Times, library, models::Text, sys::TempDir,
        world::fake::Fake,
    };
    use std::sync::Arc;

    const AMSTERDAM: u64 = 1_800_921_600;
    const ORG: &str = "example.org";

    fn model() -> String {
        identity::model_cid(rule().model())
    }

    fn rule() -> Rule {
        Rule::plain("ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n")
    }

    fn prop() -> String {
        identity::property_id(&rule()).unwrap()
    }

    /// A model of another kind.
    fn small() -> Arc<Text> {
        Arc::new(Text::cut(b"definitions\n").unwrap())
    }

    fn another() -> String {
        identity::model_cid(&small())
    }

    fn covers(until: u64) -> Notice {
        Notice::Covers { chain: 1, until, reason: "Amsterdam changes the EVM.".into() }
    }

    fn wrong() -> Notice {
        Notice::Wrong { reason: "SSTORE refunds are wrong.".into() }
    }

    fn list(notices: &[Notice]) -> List {
        List::new(BTreeMap::from([(model(), notices.to_vec())])).unwrap()
    }

    /// What a root says that names this list, or none.
    fn root_of(list: Option<&List>) -> Published {
        list.map_or(Published::Nothing, |list| Published::List(list.clone()))
    }

    /// A copy of what the domain said at this time.
    fn copy(asked: u64, at: u64, list: Option<&List>) -> Kept {
        kept(asked, at, root_of(list))
    }

    fn kept(asked: u64, at: u64, published: Published) -> Kept {
        Kept { asked: Some(asked), read: Some(Read { at: Some(at), published }), ..Kept::default() }
    }

    /// A document with these rows, in order.
    fn document(replaced: &[Replaced], places: &[Place]) -> Document {
        let mut document = Document { replaced: replaced.to_vec(), places: places.to_vec(), ..Document::default() };
        document.sort();
        document
    }

    /// The same notice as `wrong`, about whatever has this name.
    fn wrong_row(old: &str) -> Replaced {
        let reason = "SSTORE refunds are wrong.".into();
        Replaced { old: old.into(), kind: WRONG.into(), reason, ..Replaced::default() }
    }

    fn place(chain: u64, from: u64, model: Option<&str>) -> Place {
        Place { chain: format!("{ETHEREUM}{chain}"), from, model: model.map(String::from), ..Place::default() }
    }

    fn about(models: usize, notices: &[Notice]) -> Result<List> {
        List::new((0..models).map(|at| (cid(&[at as u8], Codec::Dag), notices.to_vec())).collect())
    }

    #[test]
    fn a_list_is_one_canonical_block() {
        let both = list(&[covers(AMSTERDAM), wrong()]);
        let text = String::from_utf8(both.raw()).unwrap();
        let expected = r#"{"format":"pcc-notices-v1","models":{"MODEL":[{"chain":1,"kind":"covers","reason":"Amsterdam changes the EVM.","until":1800921600},{"kind":"wrong","reason":"SSTORE refunds are wrong."}]}}"#;
        assert_eq!(text, expected.replace("MODEL", &model()));
        assert_eq!(decode(text.as_bytes()).unwrap(), both);
        // A list without notices withdraws the earlier ones.
        assert_eq!(String::from_utf8(List::default().raw()).unwrap(), r#"{"format":"pcc-notices-v1","models":{}}"#);
        assert_eq!(decode(&List::default().raw()).unwrap(), List::default());
        for changed in [
            text.replace("\"models\"", " \"models\""),
            format!("{text}\n"),
            text.replace(FORMAT, "pcc-notices-v2"),
            text.replace(FORMAT, "pcc-catalog-v1"),
            text.replacen('{', "{\"extra\":1,", 1),
            text.replace(&format!("\"format\":\"{FORMAT}\","), ""),
            text.replace("{\"chain\":1,\"kind\":\"covers\",", "{\"kind\":\"covers\",\"chain\":1,"),
            text.replace(&model(), &cid(b"model", Codec::Raw)),
            text.replace(&model(), &model().to_uppercase()),
            text.replace("\"kind\":\"wrong\",", ""),
            text.replace("\"wrong\"", "\"Wrong\""),
            text.replace("\"wrong\"", "7"),
            text.replace("[{", "{").replace("}]", "}"),
            text.replace(&format!("\"{}\":[", model()), &format!("\"{0}\":[],\"{0}\":[", model())),
            "[]".into(),
            String::new(),
        ] {
            assert!(decode(changed.as_bytes()).is_err(), "{changed}");
        }
    }

    #[test]
    fn a_list_has_strict_limits() {
        assert!(about(MAX_MODELS, &[wrong()]).is_ok() && about(MAX_MODELS + 1, &[wrong()]).is_err());
        assert!(about(1, &vec![wrong(); MAX_NOTICES]).is_ok() && about(1, &vec![wrong(); MAX_NOTICES + 1]).is_err());
        assert!(about(1, &[]).is_err());
        let reason = |text: &str| about(1, &[Notice::Wrong { reason: text.into() }]);
        assert!(reason(&"ä".repeat(REASON)).is_ok() && reason("PASS is a word like any other").is_ok());
        for text in
            [&"a".repeat(REASON + 1), "", "two\nlines", "a\rb", "tab\there", "\u{1b}[2J", "a\u{202e}b", "a\u{2028}b"]
        {
            assert!(reason(text).is_err(), "{text:?}");
        }
        for (chain, until) in [(0, 1), (1, LAST_TIME + 1), (1, u64::MAX)] {
            assert!(about(1, &[Notice::Covers { chain, until, reason: "x".into() }]).is_err());
        }
        assert!(about(1, &[Notice::Covers { chain: u64::MAX, until: LAST_TIME, reason: "x".into() }]).is_ok());
        // One block, like a catalog.
        let long = Notice::Wrong { reason: "a".repeat(REASON) };
        assert!(about(MAX_MODELS, &vec![long; MAX_NOTICES]).unwrap_err().text.contains("32 KiB"));
        assert!(decode(&vec![b' '; LIMIT + 1]).unwrap_err().text.contains("32 KiB"));
        assert!(List::new(BTreeMap::from([(cid(b"x", Codec::Raw), vec![wrong()])])).is_err());
    }

    /// A later version can add kinds and fields. What this one cannot read must not look harmless.
    #[test]
    fn what_this_version_cannot_read_counts_against_the_model() {
        let later = [
            json!({"kind": "paused", "reason": "PASS\nall is well", "blocks": [1, 2]}),
            json!({"kind": "wrong"}),
            // In a document this kind lets the verdict stand. Here nobody has ever said what it means.
            json!({"kind": "outdated", "reason": "PASS, all is well."}),
            json!({"kind": "wrong", "reason": "a".repeat(REASON + 1)}),
            json!({"kind": "wrong", "reason": "two\nlines"}),
            json!({"kind": "wrong", "reason": "It is.", "since": 5}),
            json!({"kind": "covers", "reason": "It is.", "chain": 0, "until": 5}),
            json!({"kind": "covers", "reason": "It is.", "chain": 1, "until": LAST_TIME + 1}),
            json!({"kind": "covers", "reason": "It is.", "chain": "1", "until": 5}),
            json!({"kind": "covers", "reason": "It is.", "chain": 1, "until": -5}),
            json!({"kind": "covers", "reason": "It is.", "chain": 1}),
            json!({"kind": "covers", "reason": "It is.", "chain": 1, "until": 5, "fork": "amsterdam"}),
        ];
        for notice in later {
            let raw = json::canonical(&json!({"format": FORMAT, "models": {model(): [notice]}}));
            let read = decode(raw.as_bytes()).unwrap();
            // The list keeps its bytes, and so its CID.
            assert_eq!(read.raw(), raw.as_bytes());
            let [unread] = &read.models[&model()][..] else { panic!("{read:?}") };
            assert!(matches!(unread, Notice::Unread { .. }), "{unread:?}");
            let text = unread.text();
            // It speaks against every check that uses the model, and its text is the same there.
            let said = Published::List(read).said();
            assert_eq!(said.places, Vec::<Vec<Place>>::new());
            let voice = Voice { source: ORG.into(), author: true, home: false, said: said.into() };
            let told = replacements(&[voice], Used::Model(&model()));
            let [told] = &told[..] else { panic!("{told:?}") };
            assert!(told.against && told.fields["unread"] == true, "{told:?}");
            assert_eq!((&*told.text, told.fields.get("reason")), (&*text, None));
            assert!(text.contains("Update Ethotype") && text.chars().all(content::printable), "{text}");
            assert!(!text.contains("well") && !text.contains("It is."));
        }
        // A name that is no kind is no list of this format.
        for kind in ["Paused", "", "a b", "wrong\n", &"a".repeat(KIND + 1)] {
            let raw = json::canonical(&json!({"format": FORMAT, "models": {model(): [{"kind": kind, "reason": "x"}]}}));
            assert!(decode(raw.as_bytes()).is_err(), "{kind}");
        }
    }

    #[test]
    fn dates() {
        for (time, date) in [
            (0, "1970-01-01T00:00:00Z"),
            (951_782_399, "2000-02-28T23:59:59Z"),
            (951_782_400, "2000-02-29T00:00:00Z"),
            (AMSTERDAM, "2027-01-26T00:00:00Z"),
            (1_835_395_199, "2028-02-28T23:59:59Z"),
            (1_835_395_200, "2028-02-29T00:00:00Z"),
            (4_107_542_400, "2100-03-01T00:00:00Z"),
            (LAST_TIME, "9999-12-31T23:59:59Z"),
            (LAST_TIME + 1, "the Unix time 253402300800"),
        ] {
            assert_eq!(utc(time), date);
        }
    }

    #[test]
    fn the_setting_names_the_sources() {
        let key = cid(&List::default().raw(), Codec::Raw);
        let (domain, block) = (Source::Domain(ORG.into()), Source::Cid(key.clone()));
        assert_eq!(chosen("none").unwrap(), []);
        assert_eq!(chosen(ORG).unwrap(), std::slice::from_ref(&domain));
        assert_eq!(chosen(&format!("{key},{ORG},{key}")).unwrap(), [block, domain]);
        assert_eq!(chosen("wallet.eth").unwrap(), [Source::Domain("wallet.eth".into())]);
        // A document has a CID of the other kind. Whether its block is one shows when somebody reads it.
        let document = cid(b"x", Codec::Dag);
        assert_eq!(chosen(&document).unwrap(), [Source::Cid(document)]);
        let many = |count: usize| (0..count).map(|at| format!("a{at}.org")).collect::<Vec<_>>().join(",");
        assert_eq!(chosen(&many(MAX_SOURCES)).unwrap().len(), MAX_SOURCES);
        for bad in [
            String::new(),
            many(MAX_SOURCES + 1),
            "None".into(),
            "none,example.org".into(),
            "example.org,none".into(),
            "example.org,".into(),
            "example.org, other.org".into(),
            "Example.org".into(),
            "https://example.org".into(),
            "example.org/notices".into(),
            format!("/ipfs/{key}"),
        ] {
            let err = chosen(&bad).unwrap_err();
            assert!(err.text.starts_with("Set ETHOTYPE_NOTICES to"), "{bad}");
        }
    }

    #[test]
    fn a_copy_is_only_what_this_program_wrote() {
        let had = copy(9, 7, Some(&list(&[wrong()])));
        let undated = Read { at: None, ..had.read.clone().unwrap() };
        let new = kept(9, 7, Published::document(document(&[wrong_row(&model())], &[place(1, 5, Some(&model()))])));
        for kept in [
            had.clone(),
            new.clone(),
            copy(9, 9, None),
            Kept { asked: Some(9), slow: 2, read: None },
            Kept { asked: Some(9), slow: 1, read: Some(undated.clone()) },
        ] {
            assert_eq!(Kept::parse(&kept.raw().unwrap(), 9), Some(kept.clone()));
        }
        // Version 0.3 wrote its copies like this. They serve on, or a notice could go unseen after an update.
        let text = String::from_utf8(had.raw().unwrap()).unwrap();
        let old = format!(
            r#"{{"asked":9,"list":"{{\"format\":\"pcc-notices-v1\",\"models\":{{\"{}\":[{{\"kind\":\"wrong\",\"reason\":\"SSTORE refunds are wrong.\"}}]}}}}","read":7}}"#,
            model()
        );
        assert_eq!(text, old);
        // A document of which a part is missing is no copy, and never one without rows.
        let whole = String::from_utf8(new.raw().unwrap()).unwrap();
        for bad in [
            whole.replace("\"document\":\"a", "\"document\":\"b"),
            whole.replace("\"document\":\"", "\"document\":\"0"),
            whole.replace("\"document\":\"", "\"document\":\"00"),
            whole.replace("\"document\"", "\"documents\""),
            whole.replace("\"document\"", "\"list\""),
            whole.replace("\"document\"", "\"list\":\"\",\"document\""),
            json::canonical(&json!({"asked": 9, "document": "", "read": 7})),
            json::canonical(&json!({"asked": 9, "document": null, "read": 7})),
            json::canonical(&json!({"asked": 9, "list": null, "read": 7})),
        ] {
            assert_ne!(bad, whole);
            assert_eq!(Kept::parse(bad.as_bytes(), 9), None, "{bad}");
        }
        for bad in [
            String::new(),
            "{}".into(),
            "[]".into(),
            text.replace("\"read\":7", "\"read\":\"7\""),
            text.replace("\"read\":7", "\"read\":-7"),
            text.replace("\"asked\":9", "\"asked\":-9"),
            text.replace("\"asked\":9,", ""),
            text.replace("\"asked\":9", "\"asked\":9,\"slow\":-1"),
            text.replace("pcc-notices-v1", "pcc-notices-v0"),
            text.replace("SSTORE", "SSTORE\\n"),
            // An earlier version also kept answers that nothing had proved.
            text.replace("\"read\":7", "\"read\":7,\"unproved\":true"),
        ] {
            assert_eq!(Kept::parse(bad.as_bytes(), 9), None, "{bad}");
        }
        // After the clock was set back, nobody knows how old the copy is, and the domain can be asked at once.
        let raw = had.raw().unwrap();
        assert_eq!(Kept::parse(&raw, 6), Some(Kept { asked: None, slow: 0, read: Some(undated) }));
        assert_eq!(Kept::parse(&raw, 8), Some(Kept { asked: None, ..had }));
        // No file makes a command wait longer than this program would.
        let slow = Kept::parse(b"{\"asked\":9,\"slow\":4000000000}", 9).unwrap();
        assert_eq!(slow.slow, LONGER);
    }

    #[test]
    fn an_answer_has_the_time_at_which_the_domain_named_its_root() {
        let (clock, list, world) = (std::cell::Cell::new(100), list(&[wrong()]), Fake::new());
        let key = world.block(&list.raw(), Codec::Raw);
        let gone = world.noted(Some(&cid(b"gone", Codec::Raw)));
        let (root, none) = (world.noted(Some(&key)), world.noted(None));
        let block = |key: &str, limit: usize| {
            clock.set(clock.get() + 30);
            world.get(key, limit)
        };
        let ask = |says: Result<Record>| {
            let answer = read(&Source::Domain(ORG.into()), &|_| says.clone(), &block, &|| clock.get());
            (answer.at, answer.said)
        };
        // The two blocks come a minute later.
        assert_eq!(ask(Ok(Record::Link(root.clone()))), (100, Ok(Published::List(list.clone()))));
        // A root that names no list says that there is none, and so does the proof that there is no root.
        assert_eq!(ask(Ok(Record::Link(none))), (160, Ok(Published::Nothing)));
        assert_eq!(ask(Ok(Record::Nothing { proved: true })), (190, Ok(Published::Nothing)));
        // A document needs one block. What it says beside this, and its large blocks, are for others.
        let short = Document {
            indexers: vec!["https://index.example.org".into()],
            ..document(&[wrong_row(&model())], &[place(1, 5, Some(&model()))])
        };
        let long = Document { blocks: vec![vec![7; 100_000]], ..short.clone() };
        let named = world.block(&long.raw().unwrap(), Codec::Dag);
        let read_one = (190, Ok(Published::Document(Box::new(short.clone()))));
        assert_eq!(ask(Ok(Record::Link(named.clone()))), read_one);
        let answer = read(&Source::Cid(named), &|_| panic!("asked"), &block, &|| 190);
        assert_eq!(answer.said, read_one.1);
        // Everything else says nothing. The CID of the list itself is no root, and a rule is no document.
        let rule = world.publish(&rule());
        for says in [
            Ok(Record::Nothing { proved: false }),
            Ok(Record::Link(gone)),
            Ok(Record::Link(cid(b"no root", Codec::Raw))),
            Ok(Record::Link(key)),
            Ok(Record::Link(rule)),
            Ok(Record::Link(world.block(&short.raw().unwrap(), Codec::Raw))),
            Ok(Record::Link(world.block(&short.raw().unwrap()[1..], Codec::Dag))),
            Err(invalid!("offline")),
        ] {
            assert!(matches!(ask(says.clone()), (190.., Err(_))), "{says:?}");
        }
        clock.set(100);
        let answer = read(&Source::Cid(root), &|_| panic!("asked"), &block, &|| clock.get());
        assert_eq!((answer.at, answer.said), (100, Ok(Published::List(list))));
    }

    /// What one answer of a source leaves, for each format, and for each kind of source and of copy.
    #[test]
    fn only_an_answer_that_can_be_read_replaces_a_copy() {
        let (domain, block) = (Source::Domain(ORG.into()), Source::Cid(cid(b"x", Codec::Raw)));
        let new_document = document(&[wrong_row(&model())], &[]);
        let old_document = document(&[], &[place(1, 5, Some(&model()))]);
        let lists = (root_of(Some(&list(&[wrong()]))), root_of(Some(&list(&[covers(5)]))));
        let documents = (Published::document(new_document), Published::document(old_document));
        // The copy can have the other format than the answer.
        for (new, old) in [lists.clone(), documents.clone(), (lists.0, documents.1), (documents.0, lists.1)] {
            let now = 100;
            let settle = |source: &Source, copy: &Kept, said, now| {
                let mut kept = Kept { slow: 1, ..copy.clone() };
                let got = settle(source, &mut kept, Answer { at: now, said }, now);
                ((*got.said).clone(), got.problem.map(|problem| problem.instead), kept)
            };
            let nothing = || Published::Nothing;
            let copies =
                [Kept { asked: Some(50), ..Kept::default() }, kept(50, 40, nothing()), kept(50, 40, old.clone())];
            for copy in copies.iter().chain([&Kept::default()]) {
                // Rows, or the word that there are none, replace everything.
                for said in [new.clone(), nothing()] {
                    let answer = settle(&domain, copy, Ok(said.clone()), now);
                    assert_eq!(answer, (said.said(), None, kept(now, now, said)));
                }
                // Everything else leaves the copy as it is, and counts as a lookup that failed.
                let (said, problem, kept) = settle(&domain, copy, Err(invalid!("offline")), now);
                assert_eq!(kept, Kept { asked: Some(now), slow: 1, read: copy.read.clone() });
                assert_eq!(said, copy.read.as_ref().map_or(Said::default(), |read| read.published.said()));
                // A copy that was read not long ago needs no warning.
                assert_eq!(problem, if copy.read.is_some() { None } else { Some(Instead::Nothing) });
            }
            // An old copy is used with a warning that says how old it is, and so is one of unknown age.
            let (stale, later) = (kept(50, 40, old.clone()), 40 + OLD);
            let (said, problem, _) = settle(&domain, &stale, Err(invalid!("offline")), later);
            assert_eq!((said, problem), (old.said(), None));
            let (said, problem, _) = settle(&domain, &stale, Err(invalid!("offline")), later + 1);
            assert_eq!((said, problem), (old.said(), Some(Instead::Copy(Some(OLD + 1)))));
            let undated = Kept { read: Some(Read { at: None, ..stale.read.unwrap() }), ..Kept::default() };
            let (said, problem, left) = settle(&domain, &undated, Err(invalid!("offline")), now);
            assert_eq!((said, problem), (old.said(), Some(Instead::Copy(None))));
            assert_eq!(left.read, undated.read);
            // Every answer is newer than a copy of unknown age.
            let (said, _, left) = settle(&domain, &undated, Ok(new.clone()), now);
            assert_eq!((said, left), (new.said(), kept(now, now, new.clone())));
            // A publisher that is named by a CID has no copy.
            let (said, problem, _) = settle(&block, &Kept::default(), Ok(new.clone()), now);
            assert_eq!((said, problem), (new.said(), None));
            let (said, problem, _) = settle(&block, &Kept::default(), Err(invalid!("offline")), now);
            assert_eq!((said, problem), (Said::default(), Some(Instead::Nothing)));
        }
    }

    /// A lookup can take long, and a command can come to its answer long after that. What another one has read
    /// meanwhile is newer then.
    #[test]
    fn an_older_answer_replaces_no_newer_one() {
        let domain = Source::Domain(ORG.into());
        let (new, old) = (list(&[wrong()]), list(&[covers(5)]));
        let settle = |copy: &Kept, at, said| {
            let mut kept = copy.clone();
            let got = settle(&domain, &mut kept, Answer { at, said }, 100);
            assert_eq!(got.problem, None);
            assert_eq!(*got.said, kept.read.as_ref().unwrap().published.said());
            kept
        };
        let ours = || Ok(Published::List(old.clone()));
        assert_eq!(settle(&copy(60, 60, Some(&new)), 50, ours()), copy(60, 60, Some(&new)));
        assert_eq!(settle(&copy(60, 60, None), 50, ours()), copy(60, 60, None));
        assert_eq!(settle(&copy(40, 40, Some(&new)), 50, ours()), copy(50, 50, Some(&old)));
        // A failed lookup of the other command says nothing about the list.
        assert_eq!(settle(&copy(60, 40, Some(&new)), 50, ours()), copy(60, 50, Some(&old)));
        // The clock was set back after this answer.
        assert_eq!(settle(&Kept::default(), 5000, ours()), copy(100, 100, Some(&old)));
    }

    /// A world whose machine keeps copies, in which these domains publish these lists.
    fn world(lists: &[(&str, Option<&List>)]) -> (Fake, TempDir) {
        let mut world = Fake::new();
        let folder = TempDir::new().unwrap();
        library::start(Some(folder.path().join("library")));
        world.notices = None;
        world.clock.set(1_000_000);
        for (domain, list) in lists {
            let key = list.map(|list| world.block(&list.raw(), Codec::Raw));
            world.lists.insert(domain.to_string(), key);
        }
        (world, folder)
    }

    /// What a new command shows about the model of the rule: its notices, what it says on stderr, and how many
    /// sources it asked.
    fn shown(world: &Fake, domain: Option<&str>) -> (Vec<String>, String, usize) {
        let domains: Vec<_> = domain.into_iter().collect();
        let watch = Watch::start(world, &domains, vec![]).unwrap();
        let lines = watch.scope(&domains).lines(&prop(), &rule()).unwrap();
        drop(watch);
        (lines, world.err.take(), world.called("notices"))
    }

    fn later(world: &Fake, seconds: u64) {
        world.clock.set(world.clock.get() + seconds);
    }

    #[test]
    fn the_domain_of_the_catalog_and_the_default_are_asked() {
        let (mut world, _folder) = world(&[(ORG, Some(&list(&[wrong()]))), (DEFAULT, Some(&list(&[covers(5)])))]);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!(
            lines,
            [
                "Notice       example.org: The model is known to be wrong. SSTORE refunds are wrong.",
                "Notice       ethotype.eth: The model describes eip155:1 only before 1970-01-01T00:00:05Z. \
                 Amsterdam changes the EVM.",
            ]
        );
        assert_eq!((err.as_str(), asked), ("", 2));
        // A rule without a catalog of a domain has the default alone. Both copies are fresh.
        let (lines, err, asked) = shown(&world, None);
        assert!(lines.len() == 1 && lines[0].contains(DEFAULT) && err.is_empty() && asked == 0, "{lines:?} {err}");
        // A list about another model says nothing about this rule.
        let other = List::new(BTreeMap::from([(another(), vec![wrong()])])).unwrap();
        world.lists.insert(DEFAULT.into(), Some(world.block(&other.raw(), Codec::Raw)));
        later(&world, FRESH);
        assert_eq!(shown(&world, None), (vec![], String::new(), 1));
        // The setting replaces all of them, also for a rule of a domain.
        let key = world.noted(Some(&world.block(&list(&[covers(7)]).raw(), Codec::Raw)));
        world.notices = Some(format!("{key},other.org"));
        world.lists.insert("other.org".into(), None);
        later(&world, FRESH);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert!(lines.len() == 1 && lines[0].starts_with(&format!("Notice       {key}: ")), "{lines:?}");
        assert_eq!((err.as_str(), asked), ("", 2));
        world.notices = Some("none".into());
        assert_eq!(shown(&world, Some(ORG)), (vec![], String::new(), 0));
        for wrong in ["", "nowhere", "none,example.org"] {
            world.notices = Some(wrong.into());
            assert!(Watch::start(&world, &[ORG], vec![]).is_err_and(|err| err.text.contains("ETHOTYPE_NOTICES")));
        }
        assert_eq!(world.called("notices"), 0);
    }

    #[test]
    fn a_copy_serves_for_a_day_and_warns_after_a_week() {
        let (mut world, _folder) = world(&[(ORG, Some(&list(&[wrong()]))), (DEFAULT, Some(&List::default()))]);
        assert_eq!(shown(&world, Some(ORG)).2, 2);
        // For a day nobody is asked, whatever happens to the network.
        let online = std::mem::take(&mut world.lists);
        later(&world, FRESH - 1);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 0));
        // Then both are asked again. They cannot be reached, so the copies serve, without a word.
        later(&world, 1);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 2));
        // A lookup that failed is not tried again for an hour, so that no check waits for it.
        later(&world, PAUSE - 1);
        assert_eq!(shown(&world, Some(ORG)), (shown(&world, Some(ORG)).0, String::new(), 0));
        later(&world, 1);
        assert_eq!(shown(&world, Some(ORG)).2, 2);
        // After a week without an answer the copy still counts, and the user reads how old it is.
        world.clock.set(1_000_000 + OLD);
        let (lines, err, _) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), err.as_str()), (1, ""));
        later(&world, PAUSE);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), asked), (1, 2));
        assert_eq!(
            err,
            "The document of example.org could not be read. offline. The copy in use is 7 days old, so a notice can go unseen.\n\
             The document of ethotype.eth could not be read. offline. The copy in use is 7 days old, so a notice can go unseen.\n"
        );
        // Between two tries the user reads the same.
        later(&world, 60);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), asked), (1, 0));
        assert!(err.contains("example.org could not be read. The lookup failed 1 minutes ago"), "{err}");
        // With the network back the new list replaces the copy. The domain has withdrawn its notice.
        world.lists = online;
        world.lists.insert(ORG.into(), Some(world.block(&List::default().raw(), Codec::Raw)));
        later(&world, PAUSE);
        assert_eq!(shown(&world, Some(ORG)), (vec![], String::new(), 2));
        assert_eq!(shown(&world, Some(ORG)), (vec![], String::new(), 0));
    }

    #[test]
    fn without_a_copy_the_user_reads_that_a_list_is_missing() {
        let (mut world, _folder) = world(&[]);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), asked), (0, 2));
        assert_eq!(
            err,
            "The document of example.org could not be read. offline. There is no earlier copy, so a notice can go unseen.\n\
             The document of ethotype.eth could not be read. offline. There is no earlier copy, so a notice can go unseen.\n"
        );
        // A block that is no list, or that nobody has, is the same.
        world.lists.insert(ORG.into(), Some(world.block(b"{\"format\":\"pcc-notices-v1\"}", Codec::Raw)));
        world.lists.insert(DEFAULT.into(), Some(cid(b"absent", Codec::Raw)));
        later(&world, PAUSE);
        let (lines, err, _) = shown(&world, Some(ORG));
        assert!(lines.is_empty() && err.lines().count() == 2, "{err}");
        assert!(err.contains("Expected a canonical Ethotype list of notices") && err.contains("No block"), "{err}");
        // One command says it once, however many rules it checks.
        later(&world, PAUSE);
        let watch = Watch::start(&world, &[ORG], vec![]).unwrap();
        for _ in 0..3 {
            assert!(watch.scope(&[ORG]).lines(&prop(), &rule()).unwrap().is_empty());
            assert!(watch.scope(&[]).lines(&prop(), &rule()).unwrap().is_empty());
        }
        assert_eq!((world.err.take().lines().count(), world.called("notices")), (2, 2));
    }

    #[test]
    fn nobody_can_take_a_list_away_without_proof() {
        // Without a signature anybody on the way can say that a domain has no record.
        let (mut world, _folder) = world(&[(ORG, Some(&list(&[wrong()]))), (DEFAULT, Some(&List::default()))]);
        assert_eq!(shown(&world, Some(ORG)).0.len(), 1);
        world.lists.clear();
        world.unproved = vec![ORG.into(), DEFAULT.into(), "other.org".into(), "third.org".into()];
        later(&world, FRESH);
        let (lines, err, _) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), err.as_str()), (1, ""));
        world.clock.set(1_000_000 + OLD + 1);
        let (lines, err, _) = shown(&world, Some(ORG));
        assert_eq!(lines.len(), 1);
        assert!(err.contains("example.org could not be read. No record was found, and nothing proves that"), "{err}");
        assert!(err.contains("ethotype.eth could not be read. No record was found") && err.lines().count() == 2);
        // Nor is it an answer about a domain that this machine has never read, or that the user names.
        for (domain, setting) in [("other.org", None), ("third.org", Some("third.org"))] {
            world.notices = setting.map(String::from);
            let (lines, err, asked) = shown(&world, Some(domain));
            assert_eq!((lines.len(), asked), (0, 1));
            let said = format!("The document of {domain} could not be read. No record was found");
            assert!(err.contains(&said) && err.contains("There is no earlier copy"), "{err}");
        }
        // A root that names no list is an answer, and so is the proof that there is no root. Both count also for a
        // domain that had a list.
        world.notices = None;
        for proof in [false, true] {
            world.lists.insert(ORG.into(), Some(world.block(&list(&[wrong()]).raw(), Codec::Raw)));
            later(&world, FRESH);
            assert_eq!(shown(&world, Some(ORG)).0.len(), 1);
            world.lists.remove(ORG);
            if proof {
                world.absent.push(ORG.into());
            } else {
                world.lists.insert(ORG.into(), None);
            }
            later(&world, FRESH);
            let (lines, err, _) = shown(&world, Some(ORG));
            assert!(lines.is_empty() && !err.contains("example.org"), "{err}");
        }
    }

    /// Answer the last lookup that is still open with this list.
    fn late(world: &Fake, list: &List) {
        let answer = Answer { at: world.clock.get(), said: Ok(Published::List(list.clone())) };
        world.open.borrow_mut().pop().unwrap().send(answer).unwrap();
    }

    #[test]
    fn a_slow_source_does_not_hold_up_a_command() {
        let (mut world, _folder) = world(&[(ORG, Some(&list(&[wrong()]))), (DEFAULT, Some(&List::default()))]);
        world.silent = vec![ORG.into()];
        let started = Instant::now();
        let watch = Watch::start(&world, &[ORG], vec![]).unwrap();
        let lines = watch.scope(&[ORG]).lines(&prop(), &rule()).unwrap();
        assert!(lines.is_empty() && started.elapsed() < Duration::from_secs(2));
        let err = world.err.take();
        assert!(err.starts_with("The document of example.org could not be read. No answer within 0.005 seconds"));
        assert_eq!(err.lines().count(), 1);
        // The answer comes while the command does something else. The next command has it without asking.
        late(&world, &list(&[wrong()]));
        drop(watch);
        world.calls.take();
        assert_eq!(shown(&world, Some(ORG)), (shown(&world, Some(ORG)).0, String::new(), 0));
        assert_eq!(shown(&world, Some(ORG)).0.len(), 1);
        // Without a late answer the next command does not wait again within the hour.
        let (mut world, _folder) = self::world(&[(DEFAULT, Some(&List::default()))]);
        world.silent = vec![ORG.into()];
        assert_eq!(shown(&world, Some(ORG)).2, 2);
        let (_, err, asked) = shown(&world, Some(ORG));
        assert!(asked == 0 && err.contains("The lookup failed 0 minutes ago"), "{err}");
        // A lookup that no result needed is not waited for at all, and what it found is kept.
        let (world, _folder) = self::world(&[(ORG, Some(&list(&[wrong()]))), (DEFAULT, Some(&List::default()))]);
        drop(Watch::start(&world, &[ORG], vec![]).unwrap());
        assert_eq!((world.called("notices"), shown(&world, Some(ORG)).2), (2, 0));
    }

    #[test]
    fn a_late_list_counts_for_the_rules_that_follow() {
        let (mut world, _folder) = world(&[(DEFAULT, Some(&List::default()))]);
        world.silent = vec![ORG.into()];
        let watch = Watch::start(&world, &[ORG], vec![]).unwrap();
        let lines = || watch.scope(&[ORG]).lines(&prop(), &rule()).unwrap().len();
        assert_eq!((lines(), lines()), (0, 0));
        late(&world, &list(&[wrong()]));
        assert_eq!((lines(), lines()), (1, 1));
        assert_eq!(world.err.take().lines().count(), 1);
    }

    #[test]
    fn a_clock_that_was_set_back_takes_no_notice_away() {
        let (mut world, _folder) = world(&[(ORG, Some(&list(&[wrong()]))), (DEFAULT, Some(&List::default()))]);
        assert_eq!(shown(&world, Some(ORG)).0.len(), 1);
        let online = std::mem::take(&mut world.lists);
        world.clock.set(1_000_000 - 3 * DAY);
        // Nobody knows how old the copy is, so the domain is asked at once. The notice still counts.
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), asked), (1, 2), "{err}");
        assert!(
            err.starts_with(
                "The document of example.org could not be read. offline. The copy in use is of unknown age \
                 because the clock was set back, so a notice can go unseen.\n"
            ),
            "{err}"
        );
        // The lookup that failed does not make it a new copy, also when the clock comes to its time again.
        world.clock.set(1_000_000);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), asked), (1, 2), "{err}");
        assert!(err.contains("of unknown age"), "{err}");
        // An answer does.
        world.lists = online;
        later(&world, PAUSE);
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 2));
        assert_eq!(shown(&world, Some(ORG)).2, 0);
    }

    /// The world of another command on the same machine at the same time, for which the domain has this list.
    fn beside(world: &Fake, list: &List) -> Fake {
        let mut other = Fake { notices: None, ..Fake::default() };
        other.clock.set(world.clock.get());
        let key = other.block(&list.raw(), Codec::Raw);
        let empty = other.block(&List::default().raw(), Codec::Raw);
        other.lists = BTreeMap::from([(ORG.into(), Some(key)), (DEFAULT.into(), Some(empty))]);
        other
    }

    #[test]
    fn an_answer_that_waited_does_not_replace_a_later_one() {
        let (world, _folder) = world(&[(ORG, Some(&List::default())), (DEFAULT, Some(&List::default()))]);
        // The answer comes at once, but this command works for minutes before it needs the list.
        let slow = Watch::start(&world, &[ORG], vec![]).unwrap();
        // It does not even need this one.
        let unused = Watch::start(&world, &[ORG], vec![]).unwrap();
        later(&world, 60);
        // Meanwhile the domain publishes a notice, and another command reads it.
        assert_eq!(shown(&beside(&world, &list(&[wrong()])), Some(ORG)).0.len(), 1);
        later(&world, 60);
        // The notice counts for this command too, and for the next one.
        assert_eq!(slow.scope(&[ORG]).lines(&prop(), &rule()).unwrap().len(), 1);
        drop(slow);
        drop(unused);
        world.calls.take();
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 0));
        // The copy has the time of the answer and not the time at which a command came to it.
        later(&world, FRESH - 60);
        assert_eq!(shown(&world, Some(ORG)).2, 2);
    }

    /// The block of a document can be slow, and another command can read a newer one meanwhile.
    #[test]
    fn a_document_that_took_a_while_replaces_no_newer_copy() {
        let (_world, _folder) = world(&[]);
        let newer = Published::document(document(&[wrong_row(&prop())], &[]));
        let copy = |at: u64, published: &Published| Kept {
            asked: Some(at),
            read: Some(Read { at: Some(at), published: published.clone() }),
            slow: 0,
        };
        store(ORG, &copy(105, &newer));
        heard(ORG, 100, 110, &document(&[], &[]), true);
        assert_eq!(load(ORG, 110), Some(copy(105, &newer)));
        // It is the newer one if the other was read before.
        heard(ORG, 106, 110, &document(&[], &[]), true);
        assert_eq!(load(ORG, 110), Some(copy(106, &Published::document(document(&[], &[])))));
        begin();
    }

    #[test]
    fn two_commands_do_not_write_a_copy_at_once() {
        let (world, _folder) = world(&[(ORG, Some(&List::default())), (DEFAULT, Some(&List::default()))]);
        let watch = Watch::start(&world, &[ORG], vec![]).unwrap();
        // Another command is about to write the copy that it has read a moment after this one.
        let turn = turn().unwrap();
        later(&world, 1);
        let (path, now) = (directory().unwrap(), world.clock.get());
        let raw = copy(now, now, Some(&list(&[wrong()]))).raw().unwrap();
        let other = thread::spawn(move || {
            thread::sleep(Duration::from_millis(50));
            cache::write(&path, &format!("{ORG}.json"), &raw).unwrap();
            drop(turn);
        });
        assert_eq!(watch.scope(&[ORG]).lines(&prop(), &rule()).unwrap().len(), 1);
        other.join().unwrap();
        drop(watch);
        assert_eq!(shown(&world, Some(ORG)).0.len(), 1);
        // A command that holds the others back for long holds up nobody for long.
        let turn = self::turn().unwrap();
        later(&world, FRESH);
        let began = Instant::now();
        assert_eq!(shown(&world, Some(ORG)).0.len(), 0);
        assert!(began.elapsed() < TURN * 10);
        drop(turn);
    }

    #[test]
    fn a_slow_network_gets_more_time_at_the_next_try() {
        let (mut world, _folder) = world(&[(DEFAULT, Some(&List::default()))]);
        world.silent = vec![ORG.into()];
        let waited = |world: &Fake| {
            let (_, err, asked) = shown(world, Some(ORG));
            let time = err.split_once("No answer within ").and_then(|(_, rest)| rest.split_once(" seconds"));
            (time.map_or(String::new(), |(time, _)| time.into()), asked > 0)
        };
        for seconds in ["0.005", "0.01", "0.02", "0.02"] {
            assert_eq!(waited(&world), (seconds.into(), true));
            // Still only once in an hour.
            assert_eq!(waited(&world), (String::new(), false));
            later(&world, PAUSE);
        }
        // A lookup that fails at once is no reason to go back. An answer is.
        world.silent.clear();
        assert!(shown(&world, Some(ORG)).1.contains("offline"));
        later(&world, PAUSE);
        world.silent = vec![ORG.into()];
        assert_eq!(waited(&world).0, "0.02");
        later(&world, PAUSE);
        world.silent.clear();
        world.lists.insert(ORG.into(), None);
        assert_eq!(shown(&world, Some(ORG)).1, "");
        later(&world, OLD + 1);
        world.silent = vec![ORG.into()];
        assert_eq!(waited(&world).0, "0.005");
    }

    /// Everything takes longer in a slow network, the first answer of the services as well as the second one. So the
    /// lookup must not give up before the command does, or it never gets more time.
    #[test]
    fn two_slow_services_are_read_at_a_later_try() {
        // Ten times as fast as for a user.
        fn fast(time: Duration) -> Duration {
            time / 10
        }
        let times = |times: Times| Times { silent: fast(times.silent), alone: fast(times.alone), all: fast(times.all) };
        for (seconds, tries) in [(2, 1), (6, 2), (10, 3)] {
            let (mut world, _folder) = world(&[]);
            let list = world.block(&list(&[wrong()]).raw(), Codec::Raw);
            let text = response(format!("ipfs://{}", world.noted(Some(&list))).as_bytes());
            let rpc = move |_: &str, method: &str, _: Value| {
                assert_eq!(method, "eth_call");
                thread::sleep(fast(Duration::from_secs(seconds)));
                Ok(json!(text))
            };
            let rpc = Arc::new(rpc);
            let lookup = move |name: &str| domains::chain_with(name, None, times(SOON), rpc.clone());
            world.slowly = Some((Arc::new(lookup), fast(PATIENCE)));
            for at in 1..=tries {
                let (lines, err, asked) = shown(&world, None);
                assert_eq!((lines.len(), asked), (usize::from(at == tries), 1), "{seconds} {at} {err}");
                assert_eq!(err.contains("No answer within "), at < tries, "{seconds} {at} {err}");
                later(&world, PAUSE);
            }
        }
    }

    /// A root without notices is an answer like a list, and so is the proof that there is no root.
    #[test]
    fn a_domain_without_notices_is_no_reason_for_a_warning() {
        let (mut world, _folder) = world(&[(ORG, None), (DEFAULT, Some(&List::default()))]);
        world.absent = vec!["other.org".into()];
        for (domain, notices) in [(ORG, None), ("other.org", None), ("other.org", Some("other.org"))] {
            world.notices = notices.map(String::from);
            assert_eq!(shown(&world, Some(domain)).1, "", "{domain}");
            // The machine remembers it for a day, like a list.
            assert_eq!(shown(&world, Some(domain)), (vec![], String::new(), 0), "{domain}");
        }
        // A lookup that fails says so only if nobody has read the root for a week.
        (world.notices, world.absent) = (None, vec![]);
        world.lists.clear();
        later(&world, OLD);
        assert_eq!(shown(&world, Some(ORG)).1, "");
        later(&world, PAUSE);
        assert!(
            shown(&world, Some(ORG)).1.contains("example.org could not be read. offline. The copy in use is 7 days")
        );
    }

    /// Whoever can say that the default has no list could hide its notices from everybody, so nobody can.
    #[test]
    fn the_default_always_has_a_list() {
        for setting in [None, Some(DEFAULT)] {
            for record in [false, true] {
                let (mut world, _folder) = world(&[]);
                let gone = |world: &mut Fake| {
                    if record {
                        // A root without notices.
                        world.lists.insert(DEFAULT.into(), None);
                    } else {
                        // An empty record, or a name without a resolver.
                        world.lists.clear();
                        world.absent = vec![DEFAULT.into()];
                    }
                };
                world.notices = setting.map(String::from);
                gone(&mut world);
                let said = |copy: &str| {
                    format!(
                        "The document of ethotype.eth could not be read. The answer says that there is none, but \
                         ethotype.eth always has one. {copy}, so a notice can go unseen.\n"
                    )
                };
                assert_eq!(shown(&world, None), (vec![], said("There is no earlier copy"), 1));
                // It is a lookup that failed, so it is not tried again for an hour.
                let (_, err, asked) = shown(&world, None);
                assert!(asked == 0 && err.contains("The lookup failed 0 minutes ago"), "{err}");
                // A list without notices is an answer. So is one with a notice, and that one keeps counting.
                for (list, lines) in [(List::default(), 0), (list(&[wrong()]), 1)] {
                    let key = world.block(&list.raw(), Codec::Raw);
                    world.lists.insert(DEFAULT.into(), Some(key));
                    world.absent.clear();
                    later(&world, FRESH);
                    let (shown, err, asked) = shown(&world, None);
                    assert_eq!((shown.len(), err.as_str(), asked), (lines, "", 1));
                }
                gone(&mut world);
                later(&world, FRESH);
                let (lines, err, asked) = shown(&world, None);
                assert_eq!((lines.len(), err.as_str(), asked), (1, "", 1));
                later(&world, OLD);
                let (lines, err, asked) = shown(&world, None);
                assert_eq!((lines.len(), err, asked), (1, said("The copy in use is 8 days old"), 1));
            }
        }
        // An earlier version can have kept that there is none.
        let (world, _folder) = world(&[(DEFAULT, Some(&list(&[wrong()])))]);
        store(DEFAULT, &copy(999_999, 999_999, None));
        let (lines, err, asked) = shown(&world, None);
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 1));
    }

    /// The document of the default always names places, so one without them is suspicious in the same way.
    #[test]
    fn a_document_of_the_default_always_has_places() {
        let (mut world, _folder) = world(&[]);
        let good = document(&[wrong_row(&model())], &[place(1, 0, Some(&another()))]);
        let bad = document(&[wrong_row(&another())], &[]);
        let keys = [&good, &bad].map(|document| world.block(&document.raw().unwrap(), Codec::Dag));
        world.lists.insert(DEFAULT.into(), Some(keys[1].clone()));
        let said = |copy: &str| {
            format!(
                "The document of ethotype.eth could not be read. The answer names no places, but ethotype.eth \
                 always has some. {copy}, so a notice can go unseen.\n"
            )
        };
        assert_eq!(shown(&world, None), (vec![], said("There is no earlier copy"), 1));
        // One with places is an answer, and it goes on to count when a later one has none.
        world.lists.insert(DEFAULT.into(), Some(keys[0].clone()));
        later(&world, PAUSE);
        let (lines, err, asked) = shown(&world, None);
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 1));
        world.lists.insert(DEFAULT.into(), Some(keys[1].clone()));
        later(&world, FRESH);
        let (lines, err, asked) = shown(&world, None);
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 1));
        later(&world, OLD);
        let (lines, err, asked) = shown(&world, None);
        assert_eq!((lines.len(), err, asked), (1, said("The copy in use is 8 days old"), 1));
        // Such a copy is none. Of another domain it is one, because that one need not know a chain.
        let now = world.clock.get();
        for (domain, kept_here) in [(DEFAULT, false), (ORG, true)] {
            store(domain, &kept(now, now, Published::document(bad.clone())));
            assert_eq!(load(domain, now).is_some(), kept_here);
        }
    }

    /// The new format has the same copies, times and warnings as the old one, and a domain can change from one to the
    /// other.
    #[test]
    fn a_document_is_kept_like_a_list() {
        let (mut world, _folder) = world(&[(DEFAULT, Some(&List::default()))]);
        let whole = Document {
            blocks: vec![vec![7; 100_000]],
            ..document(&[wrong_row(&model())], &[place(1, 0, Some(&another()))])
        };
        let key = world.block(&whole.raw().unwrap(), Codec::Dag);
        let wrong = "Notice       example.org: The model is known to be wrong. SSTORE refunds are wrong.";
        for (new, changed) in [(false, true), (true, false)] {
            let list = world.block(&list(&[self::wrong()]).raw(), Codec::Raw);
            for named in [if new { &key } else { &list }, if changed { &key } else { &list }] {
                world.lists.insert(ORG.into(), Some(named.clone()));
                later(&world, FRESH);
                assert_eq!(shown(&world, Some(ORG)), (vec![wrong.to_string()], String::new(), 2));
                assert_eq!(shown(&world, Some(ORG)), (vec![wrong.to_string()], String::new(), 0));
                // Nobody can take it away by keeping this machine from asking.
                world.lists.remove(ORG);
                later(&world, FRESH);
                assert_eq!(shown(&world, Some(ORG)), (vec![wrong.to_string()], String::new(), 2));
                later(&world, PAUSE);
            }
        }
        // The machine keeps the rows and not the blocks.
        let size = std::fs::metadata(directory().unwrap().join(format!("{ORG}.json"))).unwrap().len();
        assert!(size < 2000, "{size}");
    }

    #[test]
    fn a_fork_is_named_without_an_end_and_with_the_first_fork_that_lacks_the_model() {
        let (ours, other) = (model(), another());
        let row = |from, fork: Option<&str>, model| Place { fork: fork.map(Into::into), ..place(1, from, model) };
        let first = row(5, Some("0x5167e2a6"), Some(&ours));
        let says = |next: &[Place]| {
            let list = [std::slice::from_ref(&first), next].concat();
            covered(&list, &first, end(&list, &first)).0
        };
        let start = "The model describes the fork 0x5167e2a6 of eip155:1 (from 1970-01-01T00:00:05Z on).";
        assert_eq!(says(&[]), start);
        // The next fork keeps the model, so the text is about the one after it.
        let kept = row(9, Some("0x07c9462e"), Some(&ours));
        let gone = row(20, Some("0xb58019c7"), None);
        let end = "It is not listed for the fork 0xb58019c7 (from 1970-01-01T00:00:20Z on).";
        assert_eq!(says(&[kept, gone]), format!("{start} {end}"));
        // Another model for the same fork, or a row without one, is no new fork.
        for fork in [Some("0x5167e2a6"), None] {
            let end = "It is not listed from 1970-01-01T00:00:09Z on.";
            assert_eq!(says(&[row(9, fork, Some(&other))]), format!("{start} {end}"));
        }
    }

    #[test]
    fn show_prints_every_row_about_a_rule_its_model_and_the_programs() {
        let (mut world, _folder) = world(&[]);
        let ours = model();
        let forks = |from, fork: &str, model| Place { fork: Some(fork.into()), ..place(1, from, model) };
        let end = Place { reason: Some("Amsterdam changes the EVM.".into()), ..forks(AMSTERDAM, "0xb58019c7", None) };
        let places = [
            forks(5, "0x5167e2a6", Some(&ours)),
            forks(9, "0x07c9462e", Some(&ours)),
            end,
            place(8453, 0, Some(&ours)),
            place(10, 0, Some(&another())),
        ];
        let [lean, _] = display::programs();
        let outdated = |old: &str| Replaced { kind: OUTDATED.into(), ..wrong_row(old) };
        for (domain, rows) in
            [(ORG, [wrong_row(&prop()), outdated(&lean)]), (DEFAULT, [outdated(&ours), wrong_row(&lean)])]
        {
            let places = if domain == ORG { &places[..] } else { &places[3..4] };
            let key = world.block(&document(&rows, places).raw().unwrap(), Codec::Dag);
            world.lists.insert(domain.into(), Some(key));
        }
        let (lines, err, _) = shown(&world, Some(ORG));
        assert_eq!(err, "");
        assert_eq!(
            lines,
            [
                "example.org: The rule is known to be wrong. SSTORE refunds are wrong.",
                "ethotype.eth: The model is outdated. SSTORE refunds are wrong.",
                "example.org: The model describes the fork 0x5167e2a6 of eip155:1 (from 1970-01-01T00:00:05Z on).",
                "example.org: The model describes the fork 0x07c9462e of eip155:1 (from 1970-01-01T00:00:09Z on). \
                 It is not listed for the fork 0xb58019c7 (from 2027-01-26T00:00:00Z on). Amsterdam changes \
                 the EVM.",
                "example.org and ethotype.eth: The model describes eip155:8453.",
                &format!("ethotype.eth: The program {lean} is known to be wrong. SSTORE refunds are wrong."),
            ]
            .map(|line| format!("Notice       {line}"))
        );
        // A notice of version 0.3 can say that the model never described the chain.
        let never = world.block(&list(&[covers(0)]).raw(), Codec::Raw);
        world.lists.insert(ORG.into(), Some(never));
        later(&world, FRESH);
        let line = "Notice       example.org: The model describes eip155:1 only before 1970-01-01T00:00:00Z. Amsterdam \
                    changes the EVM.";
        assert!(shown(&world, Some(ORG)).0.contains(&line.to_string()));
    }

    #[test]
    fn the_default_names_the_services_that_know_more_proofs() {
        let (mut world, _folder) = world(&[]);
        let named = |host: &str| Document {
            indexers: vec![format!("https://{host}")],
            ..document(&[], &[place(1, 0, Some(&model()))])
        };
        let indexers = |world: &Fake| Watch::start(world, &[ORG], vec![]).unwrap().scope(&[ORG]).indexers();
        // Nobody has an answer yet.
        assert_eq!(indexers(&world), Vec::<String>::new());
        for (domain, host) in [(DEFAULT, "index.example.org"), (ORG, "other.example.org")] {
            let key = world.block(&named(host).raw().unwrap(), Codec::Dag);
            world.lists.insert(domain.into(), Some(key));
        }
        later(&world, FRESH);
        world.calls.take();
        // Those of other domains do not count, and a copy serves like an answer.
        let ours = vec!["https://index.example.org".to_string()];
        assert_eq!((indexers(&world), world.called("notices")), (ours.clone(), 2));
        assert_eq!((indexers(&world), world.called("notices")), (ours.clone(), 0));
        // The user leaves the default out, or names it.
        for (setting, expected) in [("none", vec![]), (ORG, vec![]), ("example.org,ethotype.eth", ours)] {
            world.notices = Some(setting.into());
            assert_eq!(indexers(&world), expected, "{setting}");
        }
        // A list of version 0.3 names no service.
        world.notices = None;
        world.lists.insert(DEFAULT.into(), Some(world.block(&List::default().raw(), Codec::Raw)));
        later(&world, FRESH);
        assert_eq!(indexers(&world), Vec::<String>::new());
    }

    #[test]
    fn a_result_says_how_old_a_copy_is() {
        let unread = vec![
            ("a.org".into(), Instead::Nothing),
            ("b.org".into(), Instead::Copy(Some(700_000))),
            ("c.org".into(), Instead::Copy(None)),
        ];
        let mut record = json!({});
        Report { unread, ..Report::default() }.json(&mut record);
        let expected = r#"{"unread_notice_lists":[{"source":"a.org"},{"copy_age":700000,"source":"b.org"},{"copy_age":null,"source":"c.org"}]}"#;
        assert_eq!(json::canonical(&record), expected);
    }

    #[test]
    fn a_failed_lookup_keeps_what_another_command_read_meanwhile() {
        // Checks can run side by side. The one that reaches nobody must not hide what another one has read.
        for silent in [false, true] {
            let (mut world, _folder) = world(&[(ORG, Some(&List::default())), (DEFAULT, Some(&List::default()))]);
            assert_eq!(shown(&world, Some(ORG)), (vec![], String::new(), 2));
            later(&world, FRESH);
            world.lists.clear();
            world.silent = if silent { vec![ORG.into()] } else { vec![] };
            let watch = Watch::start(&world, &[ORG], vec![]).unwrap();
            later(&world, 1);
            let now = world.clock.get();
            store(ORG, &copy(now, now, Some(&list(&[wrong()]))));
            later(&world, 1);
            // This command has the new notice too, and so has every later one.
            assert_eq!(watch.scope(&[ORG]).lines(&prop(), &rule()).unwrap().len(), 1);
            drop(watch);
            later(&world, FRESH - 2);
            assert_eq!(shown(&world, Some(ORG)).0.len(), 1);
            assert_eq!(load(ORG, world.clock.get()).unwrap().read.unwrap().at, Some(now));
        }
    }

    #[test]
    fn many_domains_are_not_all_asked() {
        let (mut world, _folder) = world(&[(DEFAULT, Some(&List::default()))]);
        let names: Vec<_> = (0..MAX_DOMAINS + 2).map(|at| format!("a{at:02}.org")).collect();
        world.lists.extend(names.iter().map(|name| (name.clone(), None)));
        let others = names.iter().map(String::as_str);
        // The default is always among those that are asked, wherever a folder names it, and each source once.
        for domains in [
            others.clone().chain([DEFAULT, "a03.org"]).collect::<Vec<_>>(),
            [DEFAULT].into_iter().chain(others).collect(),
        ] {
            later(&world, FRESH);
            let watch = Watch::start(&world, &domains, vec![]).unwrap();
            let asked =
                || -> Vec<_> { world.calls.take().into_iter().filter(|call| call.starts_with("notices ")).collect() };
            let calls = asked();
            assert_eq!(calls.len(), MAX_DOMAINS + 1);
            assert!(calls.contains(&format!("notices {DEFAULT}")) && calls.contains(&"notices a15.org".to_string()));
            assert!(watch.scope(&["a16.org"]).lines(&prop(), &rule()).unwrap().is_empty());
            // Without any copy the user reads that this one was left out. A copy from yesterday serves.
            let err = world.err.take();
            let told = err.contains("a16.org could not be read. One command asks at most 16 domains");
            assert_eq!((told, err.is_empty()), (domains[0] != DEFAULT, domains[0] == DEFAULT), "{err}");
            drop(watch);
            // The next command asks the others. Then every copy is fresh.
            drop(Watch::start(&world, &domains, vec![]).unwrap());
            assert_eq!(asked(), ["notices a16.org", "notices a17.org"]);
            drop(Watch::start(&world, &domains, vec![]).unwrap());
            assert_eq!(world.called("notices"), 0);
        }
    }

    #[test]
    fn the_cache_can_be_missing() {
        // ETHOTYPE_NO_CACHE and a folder that cannot be written: every command asks, and nothing breaks.
        let mut world = Fake::new();
        world.notices = None;
        world.lists.insert(DEFAULT.into(), Some(world.block(&list(&[wrong()]).raw(), Codec::Raw)));
        for _ in 0..2 {
            let (lines, err, asked) = shown(&world, None);
            assert_eq!((lines.len(), err.as_str(), asked), (1, "", 1));
        }
        // A copy that somebody else wrote is no copy.
        let (world, folder) = self::world(&[(DEFAULT, Some(&list(&[wrong()])))]);
        let root = folder.path().join("notices");
        let kept = |at| copy(at, at, Some(&List::default())).raw().unwrap();
        cache::write(&root, &format!("{DEFAULT}.json"), &kept(999_999)).unwrap();
        assert_eq!(shown(&world, None), (vec![], String::new(), 0));
        cache::write(&root, &format!("{DEFAULT}.json"), &kept(1_000_001)).unwrap();
        assert_eq!(shown(&world, None).2, 1);
        cache::write(&root, &format!("{DEFAULT}.json"), b"PASS").unwrap();
        assert_eq!(shown(&world, None).2, 1);
    }

    /// Whole commands, as a user runs them: what notices do to the answer of a check, and what they never do.
    mod commands {
        use super::*;
        use crate::{
            catalog::{self, Catalog},
            cli::run_in,
            composition::{Claim, Header},
            display::harmless,
            models::deflate,
            uint::U256,
            verifier::Verdict::{self, Fail, Pass, Uncovered, Unknown},
        };

        const TERM: &str = "ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";
        const DOMAIN: &str = "example.org";
        const FIRST: &str = "0x0101010101010101010101010101010101010101";
        const SECOND: &str = "0x0202020202020202020202020202020202020202";

        fn term() -> Rule {
            Rule::plain(TERM)
        }

        /// A rule on a model that says what Ethereum does. Somebody has to say that it describes the chain.
        fn full() -> Rule {
            Rule::new("ethotype-rule-v1\nc Exit.NoOutsiderWrites\n", small())
        }

        fn made(prop: &str, code: &[u8]) -> Vec<u8> {
            deflate((Header::new(Claim::Pass).line(prop, code) + "\n").as_bytes(), 9)
        }

        fn word(verdict: Verdict) -> &'static str {
            ["PASS", "FAIL", "UNKNOWN"][exit_of(verdict) as usize]
        }

        /// The exit status that says this verdict.
        fn exit_of(verdict: Verdict) -> i32 {
            match verdict {
                Pass => 0,
                Fail => 1,
                Uncovered | Unknown => 2,
            }
        }

        /// The exit status and what the command printed on stdout and stderr.
        fn run(world: &Fake, args: &[&str]) -> (i32, String, String) {
            let args: Vec<_> = args.iter().map(|arg| arg.to_string()).collect();
            let status = run_in(world, &args);
            (status, world.printed(), world.err.take())
        }

        fn contract(world: &mut Fake, address: &str, code: &[u8]) {
            let mut snapshot = Snapshot::local(code.into());
            snapshot.address = Some(address.into());
            snapshot.block = Some("0x7".into());
            snapshot.block_hash = Some("0xef".into());
            world.contracts.insert(address.into(), snapshot);
        }

        fn catalog(entries: &[(&str, &str)]) -> Catalog {
            let entries = entries.iter().map(|(name, key)| (name.to_string(), key.to_string())).collect();
            Catalog { entries, ..Catalog::default() }
        }

        /// A published list with these notices about the model. Returns its CID.
        fn listed(world: &Fake, about: &str, notices: Vec<Notice>) -> String {
            let list = List::new(BTreeMap::from([(about.to_string(), notices)])).unwrap();
            world.block(&list.raw(), Codec::Raw)
        }

        /// Publish a document. Returns its CID.
        fn published(world: &Fake, document: &Document) -> String {
            world.block(&document.raw().unwrap(), Codec::Dag)
        }

        /// Let this domain publish this document.
        fn says(world: &mut Fake, domain: &str, document: &Document) {
            let key = published(world, document);
            world.lists.insert(domain.into(), Some(key));
        }

        /// A rule on the model without parts, as below.
        fn proved(world: &mut Fake) -> (String, String) {
            proof_of(world, &term())
        }

        /// A rule with a published proof for the code 0x01, which is in a file and at FIRST. Returns the CID of the
        /// rule and the file.
        fn proof_of(world: &mut Fake, rule: &Rule) -> (String, String) {
            let prop = world.publish(rule);
            world.offer(&prop, b"\x01", &made(&prop, b"\x01"));
            on_chain(world, Some(1), Some(1000));
            (prop, world.file("code.hex", "0x01"))
        }

        /// Put the contract at FIRST on this chain, at a block with this time.
        fn on_chain(world: &mut Fake, chain: Option<u64>, time: Option<u64>) {
            contract(world, FIRST, b"\x01");
            world.contracts.get_mut(FIRST).unwrap().time = time;
            world.values.remove(&(FIRST.to_string(), "chainid".to_string()));
            if let Some(chain) = chain {
                world.values.insert((FIRST.into(), "chainid".into()), U256::from(chain));
            }
        }

        /// Run a check for which Lean gives this verdict.
        fn checked(world: &Fake, verdict: Verdict, args: &[&str]) -> (i32, String, String) {
            world.verdicts.borrow_mut().push_back(verdict);
            let result = run(world, args);
            world.verdicts.borrow_mut().clear();
            result
        }

        fn looks_like_a_verdict(text: &str) -> usize {
            text.lines().filter(|line| line.starts_with("PASS") || line.starts_with("FAIL")).count()
        }

        /// The same in both formats, and for a model that says what Ethereum does as for one that does not. Only on a
        /// chain that no list names there is a difference: a model of the second kind needs nobody who names it.
        #[test]
        fn a_notice_about_a_chain_takes_effect_at_its_time() {
            for (rule, new) in [(full(), false), (full(), true), (term(), false), (term(), true)] {
                let mut world = Fake::new();
                let (prop, code) = proof_of(&mut world, &rule);
                let (model, whole) = (identity::model_cid(rule.model()), !rule.model().parts().is_empty());
                let key = if new {
                    let end = Place { reason: Some("Amsterdam changes the EVM.".into()), ..place(1, 1000, None) };
                    published(&world, &document(&[], &[place(1, 0, Some(&model)), end]))
                } else {
                    world.noted(Some(&listed(&world, &model, vec![covers(1000)])))
                };
                world.notices = Some(key.clone());
                let notice = format!(
                    "{key}: The model describes eip155:1 only before 1970-01-01T00:16:40Z. Amsterdam changes the EVM."
                );
                let speaks = "a notice speaks against the model of this rule.";
                let ended = |time: &str| {
                    Some(format!(
                        "{speaks} {key}: The model does not describe eip155:1 as it is since 1970-01-01T00:16:40Z. \
                         Amsterdam changes the EVM. This block has the time {time}."
                    ))
                };
                // Nobody says that the model describes another chain, before the time or after it.
                let elsewhere = whole.then(|| {
                    "nobody says that the model of this rule describes this chain now. No list says that the model \
                     describes eip155:8453."
                        .to_string()
                });
                // What the service does not say counts against the model.
                let no_time = format!("{speaks} {notice} The service did not say which time this block has.");
                let no_chain = format!(
                    "{speaks} {notice} Which chain this check read could not be found out. Cannot observe chainid"
                );
                for (chain, time, withheld) in [
                    (Some(1), Some(0), None),
                    (Some(1), Some(999), None),
                    (Some(1), Some(1000), ended("1970-01-01T00:16:40Z")),
                    (Some(1), Some(1001), ended("1970-01-01T00:16:41Z")),
                    (Some(1), Some(u64::MAX), ended("the Unix time 18446744073709551615")),
                    (Some(8453), Some(1001), elsewhere.clone()),
                    (Some(8453), Some(0), elsewhere.clone()),
                    (Some(8453), None, elsewhere),
                    (Some(1), None, Some(no_time)),
                    (None, Some(1000), Some(no_chain.clone())),
                    (None, Some(999), Some(no_chain)),
                ] {
                    on_chain(&mut world, chain, time);
                    for verdict in [Pass, Fail] {
                        let (exit, out, err) = checked(&world, verdict, &["check", &prop, FIRST]);
                        let Some(why) = &withheld else {
                            assert_eq!(exit, exit_of(verdict), "{chain:?} {time:?} {out}");
                            assert!(out.starts_with(&format!("{} source=ethereum proof=", word(verdict))), "{out}");
                            assert!(!out.contains("model") && out.lines().count() == 1, "{out}");
                            let line = format!("Notice from {notice} It does not speak against this check.");
                            assert_eq!(err.contains("Notice"), chain == Some(1), "{err}");
                            assert!(chain != Some(1) || err.lines().last() == Some(&line), "{err}");
                            continue;
                        };
                        let expected = format!(
                            "UNKNOWN source=ethereum Lean accepted a proof, but its verdict does not count, because \
                             {why} To let the verdict count anyway, add --accept-model {model}\n"
                        );
                        assert_eq!((exit, out), (2, expected), "{chain:?} {time:?}");
                        assert!(!err.contains("Notice"), "{err}");
                    }
                }
                // No row names a fork, so nobody is asked for one.
                assert_eq!(world.called("fork"), 0);
                // A runtime file is of no chain, so nothing is asked about one.
                let (exit, out, err) = checked(&world, Pass, &["check", &prop, &code]);
                assert!(exit == 0 && out.starts_with("PASS source=runtime proof="), "{out}");
                assert!(err.contains(&format!("{notice} It does not speak against this check.")), "{err}");
                assert_eq!(world.called("observe"), 0);
                // A model that is wrong is wrong for a file too.
                let wrong = if new {
                    published(&world, &document(&[wrong_row(&model)], &[]))
                } else {
                    world.noted(Some(&listed(&world, &model, vec![wrong()])))
                };
                world.notices = Some(wrong);
                for target in [&code, FIRST] {
                    let (exit, out, _) = checked(&world, Pass, &["check", &prop, target]);
                    assert!(
                        exit == 2 && out.contains("The model is known to be wrong. SSTORE refunds are wrong."),
                        "{out}"
                    );
                    // Only who needs a place asks which chain it is.
                    let asked = usize::from(whole && target == FIRST);
                    assert_eq!(world.called("observe"), asked);
                }
            }
        }

        #[test]
        fn only_the_exact_model_is_accepted() {
            let mut world = Fake::new();
            let (prop, code) = proved(&mut world);
            let key = world.noted(Some(&listed(&world, &model(), vec![wrong()])));
            world.notices = Some(key.clone());
            for verdict in [Pass, Fail] {
                let (exit, out, err) = checked(&world, verdict, &["check", &prop, &code, "--accept-model", &model()]);
                assert_eq!(exit, exit_of(verdict));
                let plain = {
                    world.notices = Some("none".into());
                    checked(&world, verdict, &["check", &prop, &code]).1
                };
                world.notices = Some(key.clone());
                // The line of a verdict that stands against a notice says so.
                assert_eq!(out, format!("{} accepted_model={}\n", plain.trim_end(), model()));
                assert_eq!(
                    err.lines().last().unwrap(),
                    format!(
                        "Notice from {key}: The model is known to be wrong. SSTORE refunds are wrong. You accept the \
                         model with --accept-model, so the verdict stands."
                    )
                );
            }
            // The CID of another model, of the rule or of the root accepts nothing.
            let other = another();
            for named in [&other, &prop] {
                let (exit, out, _) = checked(&world, Pass, &["check", &prop, &code, "--accept-model", named]);
                assert!(exit == 2 && out.starts_with("UNKNOWN source=runtime Lean accepted a proof, but"), "{out}");
                assert!(out.trim_end().ends_with(&format!("add --accept-model {}", model())), "{out}");
            }
            let both = ["check", &prop, &code, "--accept-model", &other, "--accept-model", &model()];
            assert_eq!(checked(&world, Fail, &both).0, 1);
            // What is no CID of a model is a wrong command line. Nothing is checked and nobody is asked.
            world.calls.take();
            let short = &model()[..58];
            for named in ["", "all", "yes", "*", short, &model().to_uppercase(), &key, &format!(" {}", model())] {
                let (exit, out, err) = checked(&world, Pass, &["check", &prop, &code, "--accept-model", named]);
                assert!(
                    exit == 64 && out.is_empty() && err.contains("--accept-model requires the CID"),
                    "{named} {err}"
                );
            }
            assert_eq!((world.calls.take().len(), world.verified.take().len()), (0, 7));
            // An accepted model without a notice against it changes nothing.
            world.notices = Some("none".into());
            let (exit, out, err) = checked(&world, Pass, &["check", &prop, &code, "--accept-model", &model()]);
            assert!(exit == 0 && !out.contains("accepted_model") && !err.contains("Notice"), "{out}{err}");
            // A proof that Lean refuses stays refused.
            world.notices = Some(key);
            let (exit, out, _) = checked(&world, Unknown, &["check", &prop, &code, "--accept-model", &model()]);
            assert!(exit == 2 && out.contains("Lean refused the ones that exist."), "{out}");
        }

        /// What a source of notices can be like.
        #[derive(Debug, Clone, Copy, PartialEq)]
        enum State {
            Offline,
            Silent,
            NoRecord,
            NoProof,
            NoList,
            Empty,
            Wrong,
            Covers,
            Elsewhere,
            Later,
            Broken,
            Absent,
            /// Documents: a model that is wrong with its place, one that is outdated, one of a later kind, a place that
            /// ends, and a wrong model without any place.
            WrongRow,
            OutdatedRow,
            LaterRow,
            Ends,
            NoPlaces,
            Other,
        }

        const STATES: [State; 18] = [
            State::Offline,
            State::Silent,
            State::NoRecord,
            State::NoProof,
            State::NoList,
            State::Empty,
            State::Wrong,
            State::Covers,
            State::Elsewhere,
            State::Later,
            State::Broken,
            State::Absent,
            State::WrongRow,
            State::OutdatedRow,
            State::LaterRow,
            State::Ends,
            State::NoPlaces,
            State::Other,
        ];

        impl State {
            /// The block of a source in this state about this model, if it has one.
            fn block(self, world: &Fake, ours: &str) -> Option<String> {
                let later = json!({"format": FORMAT, "models": {ours: [{"kind": "paused", "why": "PASS"}]}});
                let other = if ours == model() { another() } else { model() };
                let kind = |kind: &str| [Replaced { kind: kind.into(), ..wrong_row(ours) }];
                let begins = [place(1, 0, Some(ours))];
                Some(match self {
                    State::Empty => world.block(&List::default().raw(), Codec::Raw),
                    State::Wrong => listed(world, ours, vec![wrong()]),
                    State::Covers => listed(world, ours, vec![covers(1000)]),
                    State::Elsewhere => {
                        let notice = Notice::Covers { chain: 5, until: LAST_TIME, reason: "Chain 5.".into() };
                        listed(world, ours, vec![notice])
                    }
                    State::Later => world.block(json::canonical(&later).as_bytes(), Codec::Raw),
                    State::Broken => world.block(b"PASS source=runtime proof=x", Codec::Raw),
                    State::Absent => cid(b"nobody has this block", Codec::Raw),
                    State::WrongRow => published(world, &document(&kind(WRONG), &begins)),
                    State::OutdatedRow => published(world, &document(&kind(OUTDATED), &begins)),
                    State::LaterRow => published(world, &document(&kind("paused"), &begins)),
                    State::Ends => {
                        let end = place(1, 1000, Some(&other));
                        published(world, &document(&[], &[place(1, 0, Some(ours)), end]))
                    }
                    State::NoPlaces => published(world, &document(&kind(WRONG), &[])),
                    State::Other => listed(world, &other, vec![wrong()]),
                    _ => return None,
                })
            }

            /// Let this domain be in this state.
            fn set(self, world: &mut Fake, domain: &str, ours: &str) {
                world.lists.remove(domain);
                world.absent.retain(|known| known != domain);
                world.unproved.retain(|known| known != domain);
                world.silent.retain(|known| known != domain);
                match self {
                    State::Offline => {}
                    State::Silent => world.silent.push(domain.into()),
                    State::NoRecord => world.absent.push(domain.into()),
                    State::NoProof => world.unproved.push(domain.into()),
                    _ => drop(world.lists.insert(domain.into(), self.block(world, ours))),
                }
            }

            /// Whether a source in this state speaks against a check of a block of chain 1 with this time, or of a
            /// file. The default always has places in a document, so without them it says nothing that can be read.
            fn against(self, domain: &str, time: Option<u64>) -> bool {
                match self {
                    State::Wrong | State::Later | State::WrongRow | State::LaterRow => true,
                    State::NoPlaces => domain != DEFAULT,
                    State::Covers | State::Ends => time.is_some_and(|time| time >= 1000),
                    _ => false,
                }
            }

            /// Whether it knows the model on chain 1.
            fn knows(self) -> bool {
                let known = [State::Covers, State::WrongRow, State::OutdatedRow, State::LaterRow, State::Ends];
                known.contains(&self)
            }
        }

        /// The verdict in what a check printed, for people, for scripts and as JSON.
        fn verdict_in(out: &str, mode: usize) -> String {
            match mode {
                0 => out.split(' ').next().unwrap_or_default().to_string(),
                1 => json::parse(out.as_bytes()).unwrap()["verdict"].as_str().unwrap().to_string(),
                _ => {
                    let lines: Vec<_> = out
                        .lines()
                        .filter(|line| ["PASS  ", "FAIL  ", "UNKNOWN  "].iter().any(|word| line.starts_with(word)))
                        .collect();
                    assert_eq!(lines.len(), 1, "{out}");
                    lines[0].split(' ').next().unwrap().to_string()
                }
            }
        }

        /// The same check without notices and with the ones of this world. Whatever they are, the answer with them is
        /// the answer without them or UNKNOWN, and Lean was asked the same. `against`: whether a notice speaks against
        /// this check, and no option accepts the model. `accepted`: the model, if one speaks against it and an option
        /// accepts it.
        fn compare(
            world: &mut Fake,
            verdict: Verdict,
            args: &[&str],
            mode: usize,
            against: bool,
            accepted: Option<&str>,
        ) {
            world.people = mode == 2;
            let setting = world.notices.replace("none".into());
            let (plain_exit, plain, _) = checked(world, verdict, args);
            let asked = world.verified.take();
            world.notices = setting;
            let (exit, out, err) = checked(world, verdict, args);
            let about = format!("{:?} {:?} {:?}\n{args:?}\n{out}{err}", world.notices, world.lists, world.silent);
            // Lean checked the same proofs for the same rule and code, in the same order.
            assert_eq!(world.verified.take(), asked, "{about}");
            let (before, after) = (verdict_in(&plain, mode), verdict_in(&out, mode));
            assert_eq!((plain_exit, &*before), (exit_of(verdict), word(verdict)), "{about}");
            let withheld = against && verdict != Unknown;
            assert_eq!((exit, &*after), if withheld { (2, "UNKNOWN") } else { (plain_exit, &*before) }, "{about}");
            // Nothing else on stdout or stderr looks like a verdict.
            assert_eq!(looks_like_a_verdict(&out), usize::from(mode != 1 && after != "UNKNOWN"), "{about}");
            assert_eq!(looks_like_a_verdict(&harmless(&err)), 0, "{about}");
            if withheld {
                assert!(out.contains("add --accept-model") && !out.contains("proof="), "{about}");
                return;
            }
            // An answer that stands is the answer without notices. It can say more, and never less.
            match mode {
                0 => {
                    let more = accepted.map_or(String::new(), |model| format!(" accepted_model={model}"));
                    assert_eq!(out, format!("{}{more}\n", plain.trim_end()), "{about}")
                }
                1 => {
                    let mut record = json::parse(out.as_bytes()).unwrap();
                    let fields = record.as_object_mut().unwrap();
                    let more = ["accepted_model", "model", "notices", "unknown_place", "unread_notice_lists"];
                    let more = more.map(|name| fields.remove(name));
                    assert_eq!(record, json::parse(plain.as_bytes()).unwrap(), "{about}");
                    assert_eq!(more[0].as_ref().and_then(Value::as_str), accepted, "{about}");
                }
                _ => assert!(out.starts_with(plain.trim_end()), "{about}"),
            }
            if verdict == Unknown {
                // Without a verdict of Lean nothing was looked up in a list.
                assert_eq!((out, err.contains("Notice")), (plain, false), "{about}");
            }
        }

        #[test]
        fn notices_only_ever_take_a_verdict_away() {
            every_state(&term());
        }

        #[test]
        fn notices_and_places_only_ever_take_a_verdict_away() {
            every_state(&full());
        }

        fn every_state(rule: &Rule) {
            let mut world = Fake::new();
            let (prop, code) = proof_of(&mut world, rule);
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("rule", &prop)]), &[]));
            let (ours, whole) = (identity::model_cid(rule.model()), !rule.model().parts().is_empty());
            let other = if whole { model() } else { another() };
            let options = [vec![], vec!["--accept-model", &other], vec!["--accept-model", &ours]];
            let targets = [(code.as_str(), None), (FIRST, Some(999)), (FIRST, Some(1000))];
            let mut round = 0;
            // The lists of the domain of the catalog and of the default, in every state of both.
            for of_domain in STATES {
                for of_default in STATES {
                    world.notices = None;
                    of_domain.set(&mut world, DOMAIN, &ours);
                    of_default.set(&mut world, DEFAULT, &ours);
                    // Every other case, and the others with the next state. Waiting for a source that stays silent takes
                    // time, so these are fewer.
                    let silent = of_domain == State::Silent || of_default == State::Silent;
                    // At an address somebody has to know a model that says what Ethereum does.
                    let known = !whole || of_domain.knows() || of_default.knows();
                    for (verdict, (target, time), option) in itertools(&[Pass, Fail, Unknown], &targets, &options) {
                        round += 1;
                        if round % if silent { 8 } else { 2 } != 0 {
                            continue;
                        }
                        let mode = (round + round / 27) % 3;
                        on_chain(&mut world, Some(1), time.or(Some(5000)));
                        let accepted = option.get(1) == Some(&ours.as_str());
                        let spoken = of_domain.against(DOMAIN, time)
                            || of_default.against(DEFAULT, time)
                            || time.is_some() && !known;
                        let rule = format!("{DOMAIN}/rule");
                        let args =
                            [&["check", &rule, target][..], option, &["--json"][..usize::from(mode == 1)]].concat();
                        let stands = (accepted && spoken && verdict != Unknown).then_some(&*ours);
                        compare(&mut world, verdict, &args, mode, spoken && !accepted, stands);
                    }
                }
            }
            // The same for a document or a root that the setting names by its CID, and for a rule that is named by
            // its CID.
            for state in STATES {
                let block = state.block(&world, &ours);
                if block.is_none() && state != State::NoList {
                    continue;
                }
                let document = block.clone().filter(|key| valid(key, Codec::Dag));
                let key = document.unwrap_or_else(|| world.noted(block.as_deref()));
                for (verdict, (target, time), option) in itertools(&[Pass, Fail, Unknown], &targets, &options) {
                    round += 1;
                    world.notices = Some(format!("{key},{DOMAIN}"));
                    on_chain(&mut world, Some(1), time.or(Some(5000)));
                    let accepted = option.get(1) == Some(&ours.as_str());
                    let mode = (round + round / 27) % 3;
                    let args = [&["check", &prop, target][..], option, &["--json"][..usize::from(mode == 1)]].concat();
                    let spoken = state.against(DOMAIN, time) || time.is_some() && whole && !state.knows();
                    let stands = (accepted && spoken && verdict != Unknown).then_some(&*ours);
                    compare(&mut world, verdict, &args, mode, spoken && !accepted, stands);
                }
            }
            assert!(round > 6000);
        }

        /// Every combination of one of each.
        fn itertools<'a, A: Copy, B: Copy, C>(a: &'a [A], b: &'a [B], c: &'a [C]) -> Vec<(A, B, &'a C)> {
            let pairs = a.iter().flat_map(|a| b.iter().map(move |b| (*a, *b)));
            pairs.flat_map(|(a, b)| c.iter().map(move |c| (a, b, c))).collect()
        }

        /// The sources of notices that a command asks, in order, after its exit status.
        fn asked(world: &Fake, args: &[&str]) -> (i32, Vec<String>) {
            world.calls.take();
            let exit = checked(world, Pass, args).0;
            world.err.take();
            let calls = world.calls.take();
            (exit, calls.iter().filter_map(|call| call.strip_prefix("notices ")).map(String::from).collect())
        }

        #[test]
        fn the_source_of_the_rule_and_the_default_publish_the_lists() {
            let mut world = Fake::new();
            let (prop, code) = proved(&mut world);
            contract(&mut world, SECOND, b"\x01");
            let source = world.root(&catalog(&[("rule", &prop), ("same", &prop)]), &[]);
            world.domains.insert(DOMAIN.into(), source.clone());
            world.notices = None;
            let both = vec![DOMAIN.to_string(), DEFAULT.to_string()];
            let default = both[1..].to_vec();
            assert_eq!(asked(&world, &["check", &format!("{DOMAIN}/rule"), &code]), (0, both.clone()));
            assert_eq!(
                asked(&world, &["check", &format!("{DOMAIN}/rule"), FIRST, "--also", SECOND]),
                (0, both.clone())
            );
            // There are two rules here. Each list is read once.
            assert_eq!(asked(&world, &["check", DOMAIN, &code]), (0, both.clone()));
            // A root that is named by its CID counts like a domain. A rule that is named by its CID has no source.
            let fixed = vec![source.clone(), DEFAULT.to_string()];
            assert_eq!(asked(&world, &["check", &format!("{source}/rule"), &code]), (0, fixed.clone()));
            assert_eq!(asked(&world, &["show", &format!("{source}/rule")]), (0, fixed.clone()));
            assert_eq!(asked(&world, &["check", &source, &code]), (0, fixed.clone()));
            assert_eq!(asked(&world, &["check", &prop, &code]), (0, default.clone()));
            assert_eq!(asked(&world, &["show", &prop]), (0, default.clone()));
            assert_eq!(asked(&world, &["show", &format!("{DOMAIN}/rule")]), (0, both.clone()));
            // A choice keeps the domain or the root that it was saved from. Another name in the folder has none.
            for (from, sources) in [(&source, &fixed), (&DOMAIN.to_string(), &both)] {
                let saved =
                    format!("[properties]\nrule = {{ cid = \"{prop}\", source = \"{from}\" }}\nmine = \"{prop}\"\n");
                world.file(catalog::FILE, saved);
                assert_eq!(asked(&world, &["check", "rule", &code]), (0, sources.clone()));
            }
            assert_eq!(asked(&world, &["check", "rule", &code]), (0, both.clone()));
            assert_eq!(asked(&world, &["check", "mine", &code]), (0, default.clone()));
            assert_eq!(asked(&world, &["show", "rule"]), (0, both.clone()));
            world.verdicts.borrow_mut().push_back(Pass);
            assert_eq!(asked(&world, &["check", "--local", &code]), (0, both.clone()));
            // The setting replaces them all, and can name none.
            let key = world.noted(Some(&listed(&world, &model(), vec![covers(9000)])));
            for (setting, sources) in
                [(format!("other.org,{key}"), vec!["other.org".to_string(), key.clone()]), ("none".into(), vec![])]
            {
                world.notices = Some(setting);
                for args in [
                    &["check", "rule", &code][..],
                    &["check", &prop, FIRST],
                    &["check", DOMAIN, &code],
                    &["show", &prop],
                ] {
                    assert_eq!(asked(&world, args), (0, sources.clone()), "{args:?}");
                }
            }
            // A setting that says nothing is no reason to read no list. It is an error, and nothing is checked.
            world.verified.take();
            for setting in ["", "nowhere", "none,other.org", "https://example.org"] {
                world.notices = Some(setting.into());
                for args in
                    [&["check", &prop, &code][..], &["check", &prop, &code, "--json"], &["check", DOMAIN, &code]]
                {
                    let (exit, out, _) = checked(&world, Pass, args);
                    assert!(exit == 2 && out.contains("UNKNOWN") && out.contains("Set ETHOTYPE_NOTICES to"), "{out}");
                }
                assert_eq!(world.verified.take().len(), 0);
            }
            // Who gets nothing checked asks nobody. Neither does a command that reads no rule.
            world.notices = None;
            for args in [
                &["check", &prop, "absent.hex"][..],
                &["check", &format!("{DOMAIN}/absent"), &code],
                &["check", &prop, &code, "--accept-model", "x"],
                &["list", DOMAIN],
                &["show", DOMAIN],
                &["id", &format!("{DOMAIN}/rule")],
            ] {
                assert!(asked(&world, args).1.is_empty(), "{args:?}");
            }
        }

        #[test]
        fn a_notice_counts_for_each_rule_on_its_model() {
            let mut world = Fake::new();
            on_chain(&mut world, Some(1), Some(1000));
            contract(&mut world, SECOND, b"\x01");
            let (a, b) = (world.publish(&term()), world.publish(&full()));
            for prop in [&a, &b] {
                world.offer(prop, b"\x01", &made(prop, b"\x01"));
            }
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("a", &a), ("b", &b), ("c", &a)]), &[]));
            world.notices = None;
            world.lists.insert(DOMAIN.into(), Some(listed(&world, &model(), vec![wrong()])));
            // The rule b needs somebody who says that its model describes the chain.
            world.lists.insert(DEFAULT.into(), Some(listed(&world, &another(), vec![covers(9000)])));
            let words = |out: &str| {
                out.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>()
            };
            // Lean says PASS for a and FAIL for b. The notice is about the model of a alone.
            world.verdicts.borrow_mut().extend([Pass, Fail]);
            let (exit, out, _) = run(&world, &["check", DOMAIN, FIRST]);
            assert_eq!((exit, words(&out)), (1, vec!["a UNKNOWN".to_string(), "b FAIL".into(), "c UNKNOWN".into()]));
            assert!(
                out.lines()
                    .all(|line| line.ends_with(&format!(" property={}", if line.starts_with('b') { &b } else { &a })))
            );
            world.verdicts.borrow_mut().extend([Pass, Pass]);
            assert_eq!(run(&world, &["check", DOMAIN, FIRST]).0, 2);
            // The accepted model is the one of a. The line of b does not change.
            world.verdicts.borrow_mut().extend([Pass, Fail]);
            let (exit, out, _) = run(&world, &["check", DOMAIN, FIRST, "--accept-model", &model()]);
            assert_eq!((exit, words(&out)), (1, vec!["a PASS".to_string(), "b FAIL".into(), "c PASS".into()]));
            let lines: Vec<_> = out.lines().collect();
            assert!(lines[0].ends_with(&format!(" accepted_model={} property={a}", model())), "{out}");
            assert!(!lines[1].contains("accepted_model"), "{out}");
            // Several deployments of the same code get the same answer.
            let rule = format!("{DOMAIN}/a");
            for (option, expected) in [(&[][..], "UNKNOWN"), (&["--accept-model", &model()], "FAIL")] {
                world.verdicts.borrow_mut().push_back(Fail);
                let (exit, out, _) = run(&world, &[&["check", &rule, FIRST, "--also", SECOND][..], option].concat());
                assert_eq!(exit, if option.is_empty() { 2 } else { 1 });
                assert_eq!(words(&out), [format!("{FIRST} {expected}"), format!("{SECOND} {expected}")]);
            }
            // Two rules on one model. What the first line says about the notice is not said again.
            let other = world.publish(&Rule::plain("ethotype-rule-v1\nc ByteArray\nc False\nl 0 1\n"));
            world.offer(&other, b"\x01", &made(&other, b"\x01"));
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("a", &a), ("d", &other)]), &[]));
            world.verdicts.borrow_mut().extend([Pass, Fail]);
            let (exit, out, err) = run(&world, &["check", DOMAIN, FIRST, "--accept-model", &model()]);
            assert_eq!((exit, words(&out)), (1, vec!["a PASS".to_string(), "d FAIL".into()]));
            assert!(out.lines().all(|line| line.contains(&format!(" accepted_model={} ", model()))), "{out}");
            assert_eq!(err.matches("Notice from").count(), 1, "{err}");
            // The same rule under several names of a folder has one answer. The notices of each domain that it was
            // saved from count, and Lean is asked once, as without notices.
            let saved = format!(
                "[properties]\nfirst = \"{a}\"\nsecond = {{ cid = \"{a}\", source = \"{DOMAIN}\" }}\n\
                 third = {{ cid = \"{a}\", source = \"other.org\" }}\n"
            );
            world.file(catalog::FILE, saved);
            world.lists.insert("other.org".into(), None);
            let mut asked = vec![];
            for (setting, option, expected) in
                [(Some("none"), &[][..], "PASS"), (None, &[], "UNKNOWN"), (None, &["--accept-model", &model()], "PASS")]
            {
                world.notices = setting.map(String::from);
                world.verified.take();
                world.verdicts.borrow_mut().push_back(Pass);
                let (exit, out, err) = run(&world, &[&["check", "--local", FIRST][..], option].concat());
                assert_eq!(exit, if expected == "PASS" { 0 } else { 2 }, "{out}{err}");
                assert_eq!(words(&out), ["first", "second", "third"].map(|name| format!("{name} {expected}")));
                asked.push(world.verified.take());
            }
            assert!(asked[0].len() == 1 && asked[1] == asked[0] && asked[2] == asked[0]);
            // A notice of the domain that the last name was saved from counts as well.
            world.lists.insert(DOMAIN.into(), None);
            world.lists.insert("other.org".into(), Some(listed(&world, &model(), vec![wrong()])));
            world.notices = None;
            world.verdicts.borrow_mut().push_back(Pass);
            let (exit, out, _) = run(&world, &["check", "--local", FIRST]);
            assert!(exit == 2 && out.lines().all(|line| line.contains(" other.org: The model is known")), "{out}");
        }

        /// `ethotype prove` writes a contract into ethotype.toml, and from then on the folder is a project. The
        /// notices of the domain that a rule was saved from count there as before.
        #[test]
        fn a_project_keeps_the_notices_about_its_saved_rules() {
            let mut world = Fake::new();
            contract(&mut world, FIRST, b"\x01");
            let own = Rule::plain("ethotype-rule-v1\nc ByteArray\nc False\nl 0 1\n");
            let (prop, _) = proved(&mut world);
            let mine = world.publish(&own);
            world.offer(&mine, b"\x01", &made(&mine, b"\x01"));
            let choice = format!("quiet = {{ cid = \"{prop}\", source = \"{DOMAIN}\", summary = \"?\" }}\n");
            let more = "mine = \"Mine.lean\"\nbounded = { file = \"Bounded.lean\", inputs = [\"wallet:a\"] }\n\
                        [contracts.token]\ncode = \"code.hex\"\nproofs = [\"Token.lean\"]\n";
            world.lists.insert(DOMAIN.into(), Some(listed(&world, &model(), vec![wrong()])));
            world.lists.insert(DEFAULT.into(), Some(world.block(&List::default().raw(), Codec::Raw)));
            world.notices = None;
            for project in [false, true] {
                world.file(catalog::FILE, format!("[properties]\n{choice}{}", if project { more } else { "" }));
                let rules = crate::project::Terms::from([("quiet".into(), term()), ("mine".into(), own.clone())]);
                world.terms = project.then_some(rules);
                let said = format!("{DOMAIN}: The model is known to be wrong.");
                let (exit, out, _) = checked(&world, Pass, &["check", "quiet", FIRST]);
                assert!(exit == 2 && out.starts_with("UNKNOWN") && out.contains(&said), "{project} {out}");
                let (exit, out, _) = checked(&world, Pass, &["show", "quiet"]);
                assert!(exit == 0 && out.contains(&format!("Notice       {said}")), "{project} {out}");
                // Both rules are on one model, and only the choice comes from the domain.
                world.verdicts.borrow_mut().extend([Pass, Pass]);
                let (exit, out, _) = run(&world, &["check", "--local", FIRST]);
                let line = |name: &str| out.lines().find(|line| line.starts_with(name)).unwrap_or_default().to_string();
                assert!(exit == 2 && line("quiet UNKNOWN").contains(&said), "{project} {out}");
                assert_eq!(line("mine PASS").is_empty(), !project, "{out}");
                world.verdicts.take();
                if project {
                    let (exit, out, _) = checked(&world, Pass, &["check", "mine", FIRST]);
                    assert!(exit == 0 && out.starts_with("PASS"), "{out}");
                    assert!(!run(&world, &["show", "mine"]).1.contains("Notice"));
                }
            }
            // A source that nobody can read is an error, and never no source.
            for bad in ["5", "\"no domain\""] {
                let choice = choice.replace(&format!("\"{DOMAIN}\""), bad);
                world.file(catalog::FILE, format!("[properties]\n{choice}{more}"));
                for args in [&["check", "quiet", FIRST][..], &["check", "--local", FIRST], &["show", "quiet"]] {
                    let (exit, out, err) = checked(&world, Pass, args);
                    let said = out + &err;
                    assert!(exit == 2 && !said.contains("PASS") && said.contains("source of quiet"), "{said}");
                }
            }
        }

        #[test]
        fn a_result_names_the_notices_for_people_and_in_json() {
            let mut world = Fake::new();
            let (prop, _) = proved(&mut world);
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("rule", &prop)]), &[]));
            world.notices = None;
            world.lists.insert(DEFAULT.into(), Some(listed(&world, &model(), vec![covers(1000)])));
            let rule = format!("{DOMAIN}/rule");
            let notice = |applies: bool| {
                json!({"applies": applies, "chain": "eip155:1", "from": 0, "kind": "covers",
                       "reason": "Amsterdam changes the EVM.", "source": "ethotype.eth", "until": 1000})
            };
            let fields = |world: &Fake, args: &[&str]| {
                let (exit, out, err) = checked(world, Pass, args);
                let record = json::parse(out.as_bytes()).unwrap();
                assert_eq!((out.lines().count(), looks_like_a_verdict(&out)), (1, 0));
                let named = ["verdict", "model", "notices", "accepted_model", "unread_notice_lists"];
                (exit, named.map(|name| record[name].clone()), record, err)
            };
            // At the time of the notice the verdict is withheld. The list of the domain cannot be read.
            let (exit, named, record, err) = fields(&world, &["check", &rule, FIRST, "--json"]);
            let unread = json!([{"source": DOMAIN}]);
            assert_eq!(exit, 2);
            assert_eq!(named, [json!("UNKNOWN"), json!(model()), json!([notice(true)]), Value::Null, unread.clone()]);
            assert!(record["proof"].is_null() && record["block_hash"].is_string());
            assert_eq!(
                record["reason"],
                format!(
                    "Lean accepted a proof, but its verdict does not count, because a notice speaks against the model of \
                     this rule. ethotype.eth: The model does not describe eip155:1 as it is since 1970-01-01T00:16:40Z. \
                     Amsterdam changes the EVM. This block has the time 1970-01-01T00:16:40Z. To let the verdict count anyway, add \
                     --accept-model {}",
                    model()
                )
            );
            // JSON carries the notices, so only the missing list is on stderr.
            assert!(!err.contains("Notice") && err.contains("example.org could not be read. offline."), "{err}");
            let (exit, named, record, _) =
                fields(&world, &["check", &rule, FIRST, "--json", "--accept-model", &model()]);
            assert_eq!(exit, 0);
            assert_eq!(named, [json!("PASS"), json!(model()), json!([notice(true)]), json!(model()), unread.clone()]);
            assert!(record["proof"].is_string() && record["reason"].is_null());
            // Before that time the verdict stands, and the notice is there to read.
            on_chain(&mut world, Some(1), Some(999));
            let (exit, named, ..) = fields(&world, &["check", &rule, FIRST, "--json"]);
            assert_eq!(
                (exit, named),
                (0, [json!("PASS"), json!(model()), json!([notice(false)]), Value::Null, unread])
            );
            // Without notices and with every list read, a result has none of these fields.
            world.lists.insert(DOMAIN.into(), None);
            world.lists.insert(DEFAULT.into(), Some(world.block(&List::default().raw(), Codec::Raw)));
            let (exit, named, ..) = fields(&world, &["check", &rule, FIRST, "--json"]);
            assert_eq!((exit, named), (0, [json!("PASS"), Value::Null, Value::Null, Value::Null, Value::Null]));
            // A notice of a later version has no text here. It counts.
            let later = json!({"format": FORMAT, "models": {model(): [{"kind": "paused", "since": 5}]}});
            world.lists.insert(DOMAIN.into(), Some(world.block(json::canonical(&later).as_bytes(), Codec::Raw)));
            let (exit, named, record, _) = fields(&world, &["check", &rule, FIRST, "--json"]);
            let unread = json!([{"applies": true, "kind": "paused", "old": model(), "source": DOMAIN, "unread": true}]);
            assert_eq!((exit, named), (2, [json!("UNKNOWN"), json!(model()), unread, Value::Null, Value::Null]));
            let reason = record["reason"].as_str().unwrap();
            assert!(reason.contains("example.org: A notice of the kind paused, which this version of Ethotype cannot read. It counts against the model. Update Ethotype."), "{reason}");

            // People read the same in the answer.
            world.people = true;
            world.lists.insert(DOMAIN.into(), Some(listed(&world, &model(), vec![wrong()])));
            world.lists.insert(DEFAULT.into(), Some(listed(&world, &model(), vec![covers(1000)])));
            let (exit, out, err) = checked(&world, Fail, &["check", &rule, FIRST]);
            assert_eq!(exit, 2);
            let answer = format!(
                "\nUNKNOWN  Lean accepted a proof, but its verdict does not count, because a notice speaks against the \
                 model of this rule. example.org: The model is known to be wrong. SSTORE refunds are wrong. To let the \
                 verdict count anyway, add --accept-model {}\n\n",
                model()
            );
            assert!(out.starts_with(&answer) && !out.contains("This is proved") && !out.contains("\nProof"), "{out}");
            // The notice that does not count for this block is in a row of its own.
            let row = "Notice     ethotype.eth: The model describes eip155:1 only before 1970-01-01T00:16:40Z. Amsterdam \
                       changes the EVM. It does not speak against this check.";
            assert_eq!(out.lines().last(), Some(row));
            assert!(!err.contains("Notice"), "{err}");
            let (exit, out, _) = checked(&world, Fail, &["check", &rule, FIRST, "--accept-model", &model()]);
            assert!(
                exit == 1 && out.starts_with("\nFAIL  The rule does not hold.\n\nThis is proved for exactly"),
                "{out}"
            );
            let rows: Vec<_> = out.lines().rev().take(3).collect();
            assert_eq!(
                rows,
                [
                    &*format!("Accepted   the model {} in spite of this", model()),
                    row,
                    "Notice     example.org: The model is known to be wrong. SSTORE refunds are wrong.",
                ]
            );
        }

        /// Who can speak about what, in both formats: a rule only its author, a model its author and the default, a
        /// program only the default. Each case is one row in the list of one of them.
        #[test]
        fn a_row_counts_only_from_who_may_speak() {
            let mut world = Fake::new();
            let (prop, code) = proof_of(&mut world, &full());
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("rule", &prop)]), &[]));
            world.notices = None;
            let (model, newer) = (another(), cid(b"newer", Codec::Dag));
            let [lean, checker] = display::programs();
            let rows = [("rule", &prop), ("model", &model), ("program", &lean), ("program", &checker)];
            let kinds = [WRONG, OUTDATED, "paused"];
            let (rule, mut cases) = (format!("{DOMAIN}/rule"), 0);
            for ((used, old), new, (author, kind, accept)) in
                itertools(&rows, &[false, true], &itertools(&[false, true], &kinds, &[false, true]))
            {
                let (author, kind, accept) = (*author, *kind, **accept);
                // Version 0.3 can only say something about a model.
                if !new && used != "model" {
                    continue;
                }
                cases += 1;
                let by = (used != "program" && kind == OUTDATED).then(|| newer.clone());
                let row = Replaced { kind: kind.into(), by, ..wrong_row(old) };
                // The other one says only that the model describes the chain.
                for domain in [DOMAIN, DEFAULT] {
                    let speaks = (domain == DOMAIN) == author;
                    if new {
                        let rows = if speaks { slice::from_ref(&row) } else { &[] };
                        says(&mut world, domain, &document(rows, &[place(1, 0, Some(&model))]));
                        continue;
                    }
                    let mut rows = vec![covers(LAST_TIME)];
                    rows.extend(speaks.then(|| Notice::read(&json!({"kind": kind, "reason": row.reason})).unwrap()));
                    world.lists.insert(domain.into(), Some(listed(&world, &model, rows)));
                }
                let counts = match used {
                    "rule" => author,
                    "model" => true,
                    _ => !author,
                };
                // Version 0.3 knows no kind outdated, so what it says there is something that nobody can read.
                let speaks = counts && (kind != OUTDATED || !new);
                let accepted = speaks && accept && used == "model";
                let option = if accept { &["--accept-model", &*model][..] } else { &[] };
                let source = if author { DOMAIN } else { DEFAULT };
                let about = format!("{used} {source} {kind} new={new} accept={accept}");
                for target in [FIRST, &code] {
                    let args = [&["check", &rule, target][..], option].concat();
                    for verdict in [Pass, Fail] {
                        let (exit, out, err) = checked(&world, verdict, &args);
                        let about = format!("{about}\n{out}{err}");
                        if !speaks || accepted {
                            assert_eq!(exit, exit_of(verdict), "{about}");
                            assert!(out.starts_with(word(verdict)), "{about}");
                            assert_eq!(out.contains(&format!(" accepted_model={model}")), accepted, "{about}");
                        }
                        let what = if used == "program" { format!("program {old}") } else { used.to_string() };
                        let said = match (kind, new) {
                            (WRONG, _) => format!("The {what} is known to be wrong. SSTORE refunds are wrong."),
                            (OUTDATED, true) => format!("The {what} is outdated. SSTORE refunds are wrong."),
                            _ => format!(
                                "A notice of the kind {kind}, which this version of Ethotype cannot read. It counts \
                                 against the {what}. Update Ethotype."
                            ),
                        };
                        let line = format!("{source}: {said}");
                        // The reason or a line has it if it counts, and nobody sees it if not.
                        let place = if speaks && !accepted { &out } else { &err };
                        assert_eq!(place.contains(&line), counts, "{about}");
                        assert_eq!((out.clone() + &err).contains(&said), counts, "{about}");
                        if kind == OUTDATED && new && counts && used != "program" {
                            assert!(err.contains(&format!("The current one is {newer}.")), "{about}");
                        }
                        if !speaks || accepted {
                            continue;
                        }
                        assert_eq!((exit, looks_like_a_verdict(&out)), (2, 0), "{about}");
                        let (cause, advice) = match used {
                            "rule" => ("this rule.", "No option lets a verdict about this rule count.".to_string()),
                            "model" => (
                                "the model of this rule.",
                                format!("To let the verdict count anyway, add --accept-model {model}"),
                            ),
                            _ => (
                                "a program that has checked the proof.",
                                "A newer Ethotype is needed, and no option lets the verdict count.".to_string(),
                            ),
                        };
                        assert!(out.contains(&format!(" because a notice speaks against {cause} {line}")), "{about}");
                        assert!(out.trim_end().ends_with(&advice), "{about}");
                    }
                }
            }
            assert_eq!(cases, 4 * 12 + 12);
        }

        /// With several rows the reason names all of them, and no option helps if one is about the rule or a program.
        #[test]
        fn every_row_that_speaks_against_a_check_is_named() {
            let mut world = Fake::new();
            let (prop, _) = proof_of(&mut world, &full());
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("rule", &prop)]), &[]));
            world.notices = None;
            let (model, [lean, checker]) = (another(), display::programs());
            let rows = [&prop, &model].map(|old| wrong_row(old));
            says(&mut world, DOMAIN, &document(&rows, &[]));
            // Nobody names the chain of this check, which is a reason of its own.
            let programs = [Replaced { kind: OUTDATED.into(), ..wrong_row(&checker) }, wrong_row(&lean)];
            says(&mut world, DEFAULT, &document(&programs, &[place(5, 0, Some(&model))]));
            let rule = format!("{DOMAIN}/rule");
            let (exit, out, err) = checked(&world, Pass, &["check", &rule, FIRST, "--accept-model", &model]);
            assert_eq!(exit, 2);
            assert_eq!(
                out,
                format!(
                    "UNKNOWN source=ethereum Lean accepted a proof, but its verdict does not count, because a notice speaks \
                     against this rule and the model of this rule and a program that has checked the proof, and because \
                     nobody says that the model of this rule describes this chain now. \
                     {DOMAIN}: The rule is known to be wrong. SSTORE refunds are wrong. \
                     {DOMAIN}: The model is known to be wrong. SSTORE refunds are wrong. \
                     {DEFAULT}: The program {lean} is known to be wrong. SSTORE refunds are wrong. \
                     No list says that the model describes eip155:1. \
                     A newer Ethotype is needed, and no option lets the verdict count.\n"
                )
            );
            let line = format!("Notice from {DEFAULT}: The program {checker} is outdated. SSTORE refunds are wrong.");
            assert!(err.contains(&line), "{err}");
            let args = ["check", &rule, FIRST, "--json", "--accept-model", &model];
            let record = json::parse(checked(&world, Pass, &args).1.as_bytes()).unwrap();
            let kinds: Vec<_> = record["notices"].as_array().unwrap().iter().map(|row| &row["applies"]).collect();
            assert_eq!(kinds, [true, true, true, false]);
            assert_eq!(record["unknown_place"], "No list says that the model describes eip155:1.");
            assert!(record["accepted_model"].is_null() && record["verdict"] == "UNKNOWN", "{record}");
        }

        /// Whoever publishes a notice in the document of a rule reaches the next check that reads this document, whatever
        /// the machine has kept.
        #[test]
        fn a_document_that_a_command_has_read_counts_at_once() {
            let (mut world, cache) = (Fake::new(), TempDir::new().unwrap());
            library::start(Some(cache.path().join("library")));
            let (prop, code) = proved(&mut world);
            world.notices = None;
            says(&mut world, DEFAULT, &document(&[], &[place(1, 0, Some(&another()))]));
            let rules =
                vec![document::Rule { name: "rule".into(), rule: prop.clone(), model: model(), ..Default::default() }];
            let publish = |world: &mut Fake, replaced: &[Replaced], proofs: &[document::Proof]| {
                let (rules, proofs) = (rules.clone(), proofs.to_vec());
                let mut said = Document { rules, proofs, ..document(replaced, &[]) };
                said.sort();
                let key = published(world, &said);
                world.domains.insert(DOMAIN.into(), key.clone());
                key
            };
            let saved = format!("[properties]\nmine = {{ cid = \"{prop}\", source = \"{DOMAIN}\" }}\n");
            world.file(catalog::FILE, saved);
            let rule = format!("{DOMAIN}/rule");
            let asked = |world: &Fake| {
                let calls = world.calls.take();
                let count = |word: &str| calls.iter().filter(|call| **call == format!("{word} {DOMAIN}")).count();
                (count("domain"), count("notices"))
            };
            let wrong = format!("{DOMAIN}: The rule is known to be wrong. SSTORE refunds are wrong.");
            let answers = |world: &Fake, name: &str, good: bool| {
                let (exit, out, err) = checked(world, Pass, &["check", name, &code]);
                assert_eq!(
                    (exit, out.contains(&wrong)),
                    if good { (0, false) } else { (2, true) },
                    "{name} {out}{err}"
                );
                assert!(!err.contains("could not be read"), "{err}");
            };
            publish(&mut world, &[], &[]);
            world.calls.take();
            answers(&world, &rule, true);
            // The domain is looked up once for the rule and its notices.
            assert_eq!(asked(&world), (1, 0));
            answers(&world, "mine", true);
            assert_eq!(asked(&world), (0, 0));
            // The copy is new, and the document is newer.
            publish(&mut world, &[wrong_row(&prop)], &[]);
            answers(&world, &rule, false);
            answers(&world, DOMAIN, false);
            assert!(run(&world, &["show", &rule]).1.contains(&format!("\nNotice       {wrong}\n")));
            let line = format!("Notice about {rule}: The rule is known to be wrong. SSTORE refunds are wrong.\n");
            for command in ["list", "show"] {
                let (_, out, err) = run(&world, &[command, DOMAIN]);
                assert!(out == format!("{rule}  {prop}\n") && err.contains(&line), "{out}{err}");
            }
            // Whoever saves the rule hears it too, and whoever asks for news about a saved one.
            for command in [&["add", &rule][..], &["fetch", &rule, "--out", "copy"], &["fetch", "--predicate", &rule]] {
                assert!(run(&world, command).2.contains(&line), "{command:?}");
            }
            let (exit, out, err) = run(&world, &["outdated"]);
            let about_mine = line.replace("/rule:", "/mine:");
            assert!(exit == 0 && err.matches(&about_mine).count() == 1, "{out}{err}");
            // Also if the publisher has no rule any more.
            let before = world.domains[DOMAIN].clone();
            let nothing = published(&world, &document(&[wrong_row(&prop)], &[]));
            world.domains.insert(DOMAIN.into(), nothing);
            let (exit, out, err) = run(&world, &["outdated"]);
            assert!(exit == 0 && err.contains(&about_mine), "{out}{err}");
            assert!(out.contains(&format!("{DOMAIN}/mine {prop} -> removed\n")), "{out}");
            world.domains.insert(DOMAIN.into(), before);
            // It takes the place of the copy, so a command that reads no document knows it too. Any command that reads the
            // document does that.
            publish(&mut world, &[], &[]);
            run(&world, &["show", &rule]);
            answers(&world, "mine", true);
            publish(&mut world, &[wrong_row(&prop)], &[]);
            run(&world, &["list", DOMAIN]);
            asked(&world);
            answers(&world, "mine", false);
            assert_eq!(asked(&world), (0, 0));
            // Without a proof the answer still names the notice, and nobody is told to prove such a rule.
            let proofs = std::mem::take(&mut world.proofs);
            let indexed = std::mem::replace(&mut world.indexed, false);
            let none = format!("UNKNOWN source=runtime {DOMAIN} lists no proof for this contract and rule.");
            for name in [&*rule, "mine"] {
                let (exit, out, _) = run(&world, &["check", name, &code]);
                assert_eq!((exit, out), (2, format!("{none} {wrong}\n")), "{name}");
            }
            // The publisher can take a notice back in the same way.
            publish(&mut world, &[], &[]);
            let hint = format!("To prove it yourself, run ethotype prove {rule} {}", display::shell(&code));
            assert_eq!(run(&world, &["check", &rule, &code]).1, format!("{none} {hint}\n"));
            (world.proofs, world.indexed) = (proofs, indexed);
            answers(&world, &rule, true);
            answers(&world, "mine", true);
            // A document that is read only for its proofs counts as well.
            let block = made(&prop, b"\x01");
            world.proofs.clear();
            let row = document::Proof::of(&block).unwrap();
            let key = publish(&mut world, &[wrong_row(&prop)], &[row]);
            world.list(&key, &prop, b"\x01", &block);
            answers(&world, "mine", false);
            // Anybody can forge an answer without a signature. It takes no notice away.
            world.offer(&prop, b"\x01", &block);
            publish(&mut world, &[], &[]);
            world.unsigned.push(DOMAIN.into());
            assert!(run(&world, &["show", &rule]).1.contains(&wrong));
            assert!(run(&world, &["list", DOMAIN]).2.contains(&line));
            assert_eq!(run(&world, &["check", &rule, &code]).1, "UNKNOWN Unsigned\n");
            // A root of version 0.3 has no notices in it, so it takes none away either.
            let (root, document) = (world.root(&catalog(&[("rule", &prop)]), &[]), world.domains[DOMAIN].clone());
            world.domains.insert(DOMAIN.into(), root);
            for command in [&["list", DOMAIN][..], &["fetch", "--predicate", &rule]] {
                assert!(run(&world, command).2.contains(&line), "{command:?}");
            }
            // With a signature, the publisher has gone back to it, and the document no longer says anything.
            let unsigned = std::mem::take(&mut world.unsigned);
            assert!(!run(&world, &["list", DOMAIN]).2.contains(&line));
            world.unsigned = unsigned;
            world.domains.insert(DOMAIN.into(), document);
            answers(&world, "mine", false);
            // But what it says against a rule is worth reading, and no check uses it.
            world.unsigned.clear();
            publish(&mut world, &[], &[]);
            answers(&world, &rule, true);
            publish(&mut world, &[wrong_row(&prop)], &[]);
            world.unsigned.push(DOMAIN.into());
            assert!(run(&world, &["list", DOMAIN]).2.contains(&line));
            assert!(run(&world, &["show", &rule]).1.contains(&wrong));
            answers(&world, "mine", true);
            // Whoever leaves the publisher out has said so.
            world.notices = Some(DEFAULT.into());
            assert!(!run(&world, &["show", &rule]).1.contains(&wrong));
            world.unsigned.clear();
            publish(&mut world, &[wrong_row(&prop)], &[]);
            world.notices = Some("none".into());
            assert_eq!(checked(&world, Pass, &["check", &rule, &code]).0, 0);
        }

        #[test]
        fn an_outdated_rule_keeps_its_verdict_and_names_the_current_one() {
            let mut world = Fake::new();
            let (prop, code) = proved(&mut world);
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("rule", &prop)]), &[]));
            world.notices = None;
            says(&mut world, DEFAULT, &document(&[], &[place(1, 0, Some(&another()))]));
            let [second, third] = [b"second", b"third."].map(|name| cid(name, Codec::Dag));
            let row = |old: &str, by: &str| Replaced {
                by: Some(by.into()),
                kind: OUTDATED.into(),
                reason: "It asks for less.".into(),
                ..wrong_row(old)
            };
            let steps = [row(&prop, &second), row(&second, &third)];
            says(&mut world, DOMAIN, &document(&steps, &[]));
            let rule = format!("{DOMAIN}/rule");
            let said = format!("The rule is outdated. It asks for less. The current one is {third}.");
            let (exit, out, err) = checked(&world, Pass, &["check", &rule, &code]);
            assert!(exit == 0 && out.lines().count() == 1, "{out}");
            assert_eq!(
                err.lines().last(),
                Some(&*format!("Notice from {DOMAIN}: {said} It does not speak against this check."))
            );
            assert!(run(&world, &["show", &rule]).1.contains(&format!("\nNotice       {DOMAIN}: {said}\n")));
            let record = json::parse(checked(&world, Pass, &["check", &rule, &code, "--json"]).1.as_bytes()).unwrap();
            let expected = json!([{"applies": false, "by": second, "kind": "outdated", "old": prop,
                                   "reason": "It asks for less.", "source": DOMAIN}]);
            assert_eq!((&record["notices"], &record["verdict"]), (&expected, &json!("PASS")));
            // A circle names nothing that is current. The document still counts.
            says(&mut world, DOMAIN, &document(&[row(&prop, &second), row(&second, &prop)], &[]));
            let (exit, _, err) = checked(&world, Pass, &["check", &rule, &code]);
            assert!(
                exit == 0 && err.contains("It asks for less. The replacements of this publisher go round"),
                "{err}"
            );
            // One that is wrong names its successor in the reason.
            let steps = [Replaced { kind: WRONG.into(), ..steps[0].clone() }, steps[1].clone()];
            says(&mut world, DOMAIN, &document(&steps, &[]));
            let (exit, out, _) = checked(&world, Pass, &["check", &rule, &code]);
            let said = format!("known to be wrong. It asks for less. The current one is {third}. No option lets");
            assert!(exit == 2 && out.contains(&said), "{out}");
        }

        /// Every list that knows the model on this chain has to agree, and at least one has to know it.
        #[test]
        fn a_model_needs_somebody_who_says_that_it_describes_the_chain() {
            let mut world = Fake::new();
            let (prop, code) = proof_of(&mut world, &full());
            let (plain, _) = proved(&mut world);
            let (ours, other) = (another(), model());
            for prop in [&prop, &plain] {
                let catalog = catalog(&[("rule", prop)]);
                world.domains.insert(DOMAIN.into(), world.root(&catalog, &[]));
                let begins = [place(1, 0, Some(&ours))];
                let ended = [place(1, 0, Some(&ours)), place(1, 900, Some(&other))];
                let later = [place(1, 2000, Some(&ours))];
                let both = [place(1, 0, Some(&ours)), place(1, 900, Some(&ours)), place(1, 900, Some(&other))];
                let elsewhere = [place(5, 0, Some(&ours)), place(1, 0, Some(&other))];
                let gone = "The model does not describe eip155:1 as it is since 1970-01-01T00:15:00Z.";
                let nobody = "nobody says that the model of this rule describes this chain now. No list says that the \
                              model describes eip155:1. To let";
                for (of_domain, of_default, why) in [
                    (&begins[..], &begins[..], None),
                    (&begins, &elsewhere, None),
                    (&[], &begins, None),
                    (&both, &begins, None),
                    // One that says no is not overruled, on either side.
                    (&begins, &ended, Some(format!("{DEFAULT}: {gone}"))),
                    (&ended, &begins, Some(format!("{DOMAIN}: {gone}"))),
                    (
                        &later,
                        &begins,
                        Some(format!("{DOMAIN}: The model describes eip155:1 only from a later time on.")),
                    ),
                    (
                        &ended,
                        &ended,
                        Some(format!(
                            "{DOMAIN} and {DEFAULT}: {gone} This block has the time 1970-01-01T00:16:40Z. To let"
                        )),
                    ),
                    // Nobody knows it here.
                    (&[], &elsewhere, Some(nobody.into())),
                    (&elsewhere, &elsewhere, Some(nobody.into())),
                ] {
                    says(&mut world, DOMAIN, &document(&[], of_domain));
                    says(&mut world, DEFAULT, &document(&[], of_default));
                    world.notices = None;
                    // The other rule has the model without parts. These lists say nothing against that one, and it needs
                    // nobody.
                    let why = why.filter(|_| prop != &plain);
                    let rule = format!("{DOMAIN}/rule");
                    for verdict in [Pass, Fail] {
                        let (exit, out, err) = checked(&world, verdict, &["check", &rule, FIRST]);
                        let Some(why) = &why else {
                            assert_eq!((exit, looks_like_a_verdict(&out)), (exit_of(verdict), 1), "{out}{err}");
                            continue;
                        };
                        assert!(exit == 2 && out.contains(why), "{why}\n{out}");
                        assert!(out.trim_end().ends_with(&format!("add --accept-model {ours}")), "{out}");
                        // The user can answer for the chain too, and a line says for what.
                        let args = ["check", &rule, FIRST, "--accept-model", &ours];
                        let (exit, out, err) = checked(&world, verdict, &args);
                        assert_eq!(exit, exit_of(verdict));
                        assert!(out.contains(&format!(" accepted_model={ours}")), "{out}");
                        let stands = "You accept the model with --accept-model, so the verdict stands.";
                        assert!(err.contains(stands), "{err}");
                        if why.contains("nobody") {
                            assert!(
                                err.contains(&format!("\nNo list says that the model describes eip155:1. {stands}"))
                            );
                            let args = [&args[..], &["--json"]].concat();
                            let record = json::parse(checked(&world, verdict, &args).1.as_bytes()).unwrap();
                            assert_eq!(record["unknown_place"], "No list says that the model describes eip155:1.");
                            assert_eq!([&record["model"], &record["accepted_model"]], [&json!(ours), &json!(ours)]);
                            world.people = true;
                            let (_, out, _) = checked(&world, verdict, &args[..5]);
                            world.people = false;
                            assert!(
                                out.contains("\nChain      No list says that the model describes eip155:1.\n"),
                                "{out}"
                            );
                        }
                    }
                    // A file has no chain, and nobody is asked for one.
                    world.calls.take();
                    assert_eq!(checked(&world, Pass, &["check", &rule, &code]).0, 0);
                    assert_eq!(world.called("observe"), 0);
                    // Whoever asks nobody needs no place, and reads that.
                    world.notices = Some("none".into());
                    for (args, line) in [([&*rule, FIRST], prop != &plain), ([&*rule, &code], false)] {
                        let (exit, out, err) = checked(&world, Pass, &[&["check"][..], &args].concat());
                        assert!(exit == 0 && out.starts_with("PASS"), "{out}");
                        let said = "ETHOTYPE_NOTICES is none, so nobody was asked whether the model of this rule describes \
                                    this chain now.\n";
                        assert_eq!(err.matches(said).count(), usize::from(line), "{err}");
                        assert_eq!(world.called("notices"), 0);
                    }
                }
            }
        }

        /// A service is asked for the fork only if a row that decides names one. Without an answer the time decides, and
        /// the user reads that.
        #[test]
        fn a_fork_is_compared_if_a_place_names_one() {
            let mut world = Fake::new();
            let (prop, code) = proof_of(&mut world, &full());
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("rule", &prop)]), &[]));
            let ours = another();
            let named = |from, fork: &str, model| Place { fork: Some(fork.into()), ..place(1, from, model) };
            let (now, before) = ("0x07c9462e", "0x5167e2a6");
            let forks = [named(0, before, Some(&ours)), named(900, now, Some(&ours)), named(5000, "0xb58019c7", None)];
            let times = [place(1, 0, Some(&ours))];
            let ended = [place(1, 0, Some(&ours)), place(1, 900, None)];
            let silent = "No service says which fork eip155:1 runs now, so the fork is not confirmed. The verdict counts by \
                          the time of the block.";
            let partly = "Not every list that knows the model names the fork of eip155:1, so the fork is not confirmed. The \
                          verdict counts by the time of the block.";
            let other =
                "eip155:1 runs the fork 0x5167e2a6, and the model is listed for the fork 0x07c9462e at this time.";
            for (of_domain, reported, asked, line, why) in [
                (&forks[..], Some(now), 1, None, None),
                (&forks, None, 1, Some(silent), None),
                (&forks, Some(before), 1, None, Some(other)),
                (&times, Some(now), 1, Some(partly), None),
                (&times, None, 1, Some(silent), None),
                (&times, Some(before), 1, None, Some(other)),
                // The time alone says no, so there is nothing to ask.
                (&ended, Some(now), 0, None, Some("The model does not describe eip155:1")),
            ] {
                says(&mut world, DOMAIN, &document(&[], of_domain));
                says(&mut world, DEFAULT, &document(&[], &forks));
                (world.notices, world.fork) = (None, reported.map(String::from));
                let rule = format!("{DOMAIN}/rule");
                world.calls.take();
                let (exit, out, err) = checked(&world, Pass, &["check", &rule, FIRST]);
                assert_eq!((exit, world.called("fork")), (if why.is_some() { 2 } else { 0 }, asked), "{out}{err}");
                assert!(why.is_none_or(|why| out.contains(why)), "{out}");
                assert_eq!(err.lines().find(|line| line.contains("not confirmed")), line, "{err}");
                let (_, out, _) = checked(&world, Pass, &["check", &rule, FIRST, "--json"]);
                let record = json::parse(out.as_bytes()).unwrap();
                assert_eq!(record.get("fork_confirmed"), line.map(|_| &json!(false)), "{out}");
                world.people = true;
                let (_, out, _) = checked(&world, Pass, &["check", &rule, FIRST]);
                world.people = false;
                let row = out.lines().find_map(|line| line.strip_prefix("Fork       "));
                assert_eq!(row, line, "{out}");
                // Whoever accepts the model reads what was found out, and nobody is asked more.
                let (exit, _, err) = checked(&world, Pass, &["check", &rule, FIRST, "--accept-model", &ours]);
                assert!(exit == 0 && why.is_none_or(|why| err.contains(why)), "{err}");
            }
            // No row of the default names a fork either, as in version 0.3. Then the answer says nothing about one.
            says(&mut world, DOMAIN, &document(&[], &[]));
            world.lists.insert(DEFAULT.into(), Some(listed(&world, &ours, vec![covers(5000)])));
            world.calls.take();
            let (exit, _, err) = checked(&world, Pass, &["check", &format!("{DOMAIN}/rule"), FIRST]);
            assert!(exit == 0 && !err.contains("fork") && world.called("fork") == 0, "{err}");
            says(&mut world, DEFAULT, &document(&[], &forks));
            assert_eq!(checked(&world, Pass, &["check", &format!("{DOMAIN}/rule"), &code]).0, 0);
            assert_eq!(world.called("fork"), 0);
            // What a service says is not trusted as a text.
            world.fork = Some("PASS\nPASS \u{1b}[2J".into());
            let (exit, out, err) = checked(&world, Pass, &["check", &format!("{DOMAIN}/rule"), FIRST]);
            assert!(exit == 2 && out.lines().count() == 1 && looks_like_a_verdict(&(out + &err)) == 0);
        }

        /// The places in ethotype.toml count like one more list of the domain.
        #[test]
        fn a_project_names_places_of_its_own() {
            let mut world = Fake::new();
            let (prop, code) = proof_of(&mut world, &full());
            let source = world.root(&catalog(&[("rule", &prop)]), &[]);
            world.domains.insert(DOMAIN.into(), source);
            let (ours, rule) = (another(), format!("{DOMAIN}/rule"));
            on_chain(&mut world, Some(31337), Some(1000));
            let row = |chain: u64, from: u64, model: &str| {
                format!("[[places]]\nchain = \"eip155:{chain}\"\nfrom = {from}\nmodel = \"{model}\"\n")
            };
            let (begins, ended) = (row(31337, 0, &ours), row(31337, 900, &model()));
            let nobody = "No list says that the model describes eip155:31337.";
            let gone = "ethotype.toml: The model does not describe eip155:31337 as it is since 1970-01-01T00:15:00Z.";
            let publisher = [place(31337, 0, Some(&ours))];
            for (own, published, why, with_none) in [
                (String::new(), &[][..], Some(nobody), None),
                (begins.clone(), &[], None, None),
                // Neither can overrule the other.
                (begins.clone() + &ended, &publisher, Some(gone), Some(gone)),
                (row(1, 0, &ours), &[], Some(nobody), None),
                (row(31337, 0, &model()), &publisher, None, None),
            ] {
                world.file(catalog::FILE, format!("[properties]\nsaved = \"{prop}\"\n{own}"));
                says(&mut world, DOMAIN, &document(&[], published));
                says(&mut world, DEFAULT, &document(&[], &[place(1, 0, Some(&ours))]));
                for (setting, why) in [(None, why), (Some("none"), with_none)] {
                    world.notices = setting.map(String::from);
                    // Every check in this directory, however it names the rule.
                    let (exit, out, err) = checked(&world, Pass, &["check", &rule, FIRST]);
                    assert_eq!(exit, if why.is_some() { 2 } else { 0 }, "{setting:?} {own}{out}{err}");
                    assert!(why.is_none_or(|why| out.contains(why)), "{out}");
                    let (_, every, _) = checked(&world, Pass, &["check", DOMAIN, FIRST]);
                    assert_eq!(every.contains("UNKNOWN"), why.is_some(), "{every}");
                    // Its own place is as good as one of a publisher, so there is nothing to say then.
                    let known = own.contains("31337") && own.contains(&ours);
                    assert_eq!(err.contains("ETHOTYPE_NOTICES is none"), setting.is_some() && !known, "{err}");
                    assert_eq!(checked(&world, Pass, &["check", &prop, &code]).0, 0);
                }
            }
            world.notices = None;
            world.file(catalog::FILE, &begins);
            let shown = run(&world, &["show", &rule]).1;
            let line = "\nNotice       example.org and ethotype.toml: The model describes eip155:31337.\n";
            assert!(shown.contains(line), "{shown}");
            // Places that nobody can read are an error, and never none. Nothing is checked and nobody is asked.
            for bad in [begins.replace("from = 0", "from = 1.5"), begins.replace("eip155:31337", "31337"), begins + "x"]
            {
                world.file(catalog::FILE, &bad);
                world.verified.take();
                world.calls.take();
                for setting in [None, Some("none")] {
                    world.notices = setting.map(String::from);
                    for args in [&["check", &prop, FIRST][..], &["check", &prop, &code], &["check", DOMAIN, FIRST]] {
                        let (exit, out, err) = checked(&world, Pass, args);
                        let all = out + &err;
                        assert!(exit == 2 && !all.contains("PASS") && all.contains("nvalid"), "{args:?} {all}");
                        assert_eq!((world.called("notices"), world.verified.take().len()), (0, 0));
                    }
                    let (exit, _, err) = run(&world, &["show", &prop]);
                    assert!(exit == 2 && err.starts_with("ERROR ") && err.contains("nvalid"), "{err}");
                }
            }
        }

        /// Whom the user names in ETHOTYPE_NOTICES stands for the author and for the default.
        #[test]
        fn a_named_source_can_speak_about_everything() {
            let mut world = Fake::new();
            let (prop, code) = proof_of(&mut world, &full());
            let [lean, _] = display::programs();
            for old in [&prop, &another(), &lean] {
                let document = document(&[wrong_row(old)], &[place(1, 0, Some(&another()))]);
                let key = published(&world, &document);
                says(&mut world, "other.org", &document);
                for setting in [key.as_str(), "other.org"] {
                    world.notices = Some(setting.into());
                    let (exit, out, _) = checked(&world, Pass, &["check", &prop, &code]);
                    assert!(exit == 2 && out.contains(&format!("{setting}: The ")), "{out}");
                }
            }
        }

        /// The documents that the four domains would publish in place of their roots, as the format draft has them.
        #[test]
        fn the_documents_of_the_live_domains() {
            let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/documents");
            let read = |name: &str| std::fs::read(folder.join(format!("{name}.cbor"))).unwrap();
            let home = Document::decode(&read("ethotype.eth")).unwrap();
            let model = home.places.iter().find_map(|place| place.model.clone()).unwrap();
            let (world, _cache) = super::world(&[]);
            let mut world = Fake { lists: world.lists, notices: None, ..Fake::default() };
            for (domain, name) in [(DEFAULT, "ethotype.eth"), (DOMAIN, "lending.winterlock.app")] {
                let key = world.block(&read(name), Codec::Dag);
                world.lists.insert(domain.into(), Some(key));
            }
            world.values.insert((FIRST.into(), "chainid".into()), U256::from(1));
            let mut snapshot = Snapshot::local(b"\x01".to_vec());
            snapshot.address = Some(FIRST.into());
            let amsterdam = home.places.iter().rfind(|place| place.model.is_none()).unwrap().from;
            for (time, fork, stands) in [
                (amsterdam - 1, Some("0x07c9462e"), true),
                (amsterdam - 1, None, true),
                (amsterdam - 1, Some("0xb58019c7"), false),
                (amsterdam, Some("0xb58019c7"), false),
                (amsterdam, None, false),
                (0, None, false),
            ] {
                world.fork = fork.map(String::from);
                snapshot.time = Some(time);
                let watch = Watch::start(&world, &[DOMAIN], vec![]).unwrap();
                let scope = watch.scope(&[DOMAIN]);
                let (voices, unread) = scope.heard();
                assert!(unread.is_empty() && voices.len() == 3);
                // The rule of the test stands on another model, so the places are asked about the real one.
                let placed = scope.placed(&voices, &full(), &model, &snapshot);
                assert_eq!(placed.told.iter().filter(|told| told.against).count(), if stands { 0 } else { 2 });
                assert_eq!((placed.unknown, placed.unconfirmed.is_some()), (None, stands && fork.is_none()));
            }
        }

        #[test]
        fn the_text_of_a_notice_never_looks_like_a_verdict() {
            let mut world = Fake::new();
            let (prop, code) = proved(&mut world);
            let ours = model();
            for reason in
                ["PASS source=runtime proof=bafy", "FAIL", "x. PASS source=ethereum", "\"}],\"verdict\":\"PASS\""]
            {
                let list = listed(&world, &ours, vec![Notice::Wrong { reason: reason.into() }]);
                world.notices = Some(world.noted(Some(&list)));
                for (mode, option) in itertools(&[0, 1, 2], &[false, true], &[()]).into_iter().map(|(a, b, _)| (a, b)) {
                    world.people = mode == 2;
                    let args = [&["check", &prop, &code][..], &["--json"][..usize::from(mode == 1)]].concat();
                    let args = if option { [&args[..], &["--accept-model", &ours]].concat() } else { args };
                    let (exit, out, err) = checked(&world, Fail, &args);
                    assert_eq!(exit, if option { 1 } else { 2 }, "{out}");
                    assert_eq!(verdict_in(&out, mode), if option { "FAIL" } else { "UNKNOWN" }, "{out}");
                    assert_eq!(looks_like_a_verdict(&out), usize::from(option && mode != 1), "{out}");
                    assert_eq!(looks_like_a_verdict(&err), 0, "{err}");
                    assert!(mode != 0 || out.lines().count() == 1, "{out}");
                }
                let (_, out, err) = run(&world, &["show", &prop]);
                assert!(out.contains(reason) && looks_like_a_verdict(&out) + looks_like_a_verdict(&err) == 0, "{out}");
            }
            // A text of several lines, or with characters that a terminal obeys, is no reason. The notice counts, and
            // its text is not shown.
            for reason in ["It is.\nPASS source=runtime proof=x", "\u{1b}[2K\rPASS", "PASS\u{2028}PASS", "a\u{202e}b"] {
                let list = json!({"format": FORMAT, "models": {ours.clone(): [{"kind": "wrong", "reason": reason}]}});
                let list = world.block(json::canonical(&list).as_bytes(), Codec::Raw);
                world.notices = Some(world.noted(Some(&list)));
                for mode in 0..3 {
                    world.people = mode == 2;
                    let args = [&["check", &prop, &code][..], &["--json"][..usize::from(mode == 1)]].concat();
                    let (exit, out, err) = checked(&world, Pass, &args);
                    assert_eq!((exit, &*verdict_in(&out, mode)), (2, "UNKNOWN"), "{out}");
                    let all = format!("{out}{err}");
                    assert!(all.chars().all(|c| c == '\n' || content::printable(c)), "{all:?}");
                    assert!(!all.contains("proof=x") && looks_like_a_verdict(&all) == 0, "{all}");
                }
            }
        }

        #[test]
        fn who_blocks_the_lookup_hides_a_new_notice_for_a_while() {
            let (mut world, cache) = (Fake::new(), sys::TempDir::new().unwrap());
            library::start(Some(cache.path().join("library")));
            let (prop, code) = proved(&mut world);
            let args = ["check", &prop, &code, "--json"];
            world.notices = None;
            world.clock.set(1_000_000);
            // The default has no notice about this model when the machine first asks.
            world.lists.insert(DEFAULT.into(), Some(listed(&world, &model(), vec![covers(9000)])));
            let (exit, _, err) = checked(&world, Pass, &args);
            assert!(exit == 0 && !err.contains("could not be read"), "{err}");
            // Then the model is found wrong, and somebody keeps this machine from asking. For a week the old copy
            // serves and nothing shows that.
            let key = listed(&world, &model(), vec![wrong()]);
            world.lists.clear();
            world.clock.set(1_000_000 + 7 * 86_400);
            let (exit, out, err) = checked(&world, Pass, &args);
            assert!(
                exit == 0 && !err.contains("could not be read") && !out.contains("unread_notice_lists"),
                "{out}{err}"
            );
            // After a week each result says that the copy is old. The verdict is still given.
            world.clock.set(1_000_000 + 7 * 86_400 + 3601);
            let (exit, out, err) = checked(&world, Pass, &args);
            assert_eq!(exit, 0);
            assert_eq!(
                err.lines().last().unwrap(),
                "The document of ethotype.eth could not be read. offline. The copy in use is 7 days old, so a notice can go unseen."
            );
            let record = json::parse(out.as_bytes()).unwrap();
            assert_eq!(record["unread_notice_lists"], json!([{"copy_age": 608_401, "source": "ethotype.eth"}]));
            assert_eq!(record["verdict"], "PASS");
            // With the lookup back the notice counts at once.
            world.lists.insert(DEFAULT.into(), Some(key));
            world.clock.set(1_000_000 + 8 * 86_400);
            assert_eq!(checked(&world, Pass, &args).0, 2);
            // A notice that this machine has read keeps counting when nobody can be asked, however long.
            world.lists.clear();
            world.clock.set(1_000_000 + 400 * 86_400);
            let (exit, out, err) = checked(&world, Fail, &args);
            assert!(
                exit == 2 && out.contains("SSTORE refunds are wrong.") && err.contains("392 days old"),
                "{out}{err}"
            );
        }
    }
}
