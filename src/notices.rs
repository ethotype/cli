//! Notices about models. A published list can take trust away from a verdict, and it can never add any.
//!
//! Lean checks proofs. Nothing checks that a model describes Ethereum, and a published model cannot be corrected,
//! because its CID follows from its content. So a publisher says in a list which models are known to be wrong, and
//! up to which time a model describes a chain. A check reads the lists of its sources and withholds a verdict that
//! a notice speaks against.
//!
//! Nothing here sees a verdict, a proof or what a rule means. A list is searched for the CID of a model, and what
//! goes back to the check is an `Effect`: the verdict stands, or it is withheld. So no list, source, setting or
//! failure can make a PASS or a FAIL, choose a proof or change a rule.
use crate::{
    cache, catalog,
    content::{self, Codec, valid},
    domains::{self, Record},
    error::Result,
    ethereum::Snapshot,
    http, identity, invalid, json,
    lean::modules::lock_within,
    models::Rule,
    need, project, root, sys,
    uint::U256,
    world::World,
};
use serde_json::{Value, json};
use std::{
    cell::{OnceCell, RefCell},
    collections::BTreeMap,
    fmt,
    fs::File,
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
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
/// The one source that comes with the program. Its root is published like every other one. It always names a list, so an
/// answer that there is none is no answer: whoever could give it would hide every notice from everybody.
pub const DEFAULT: &str = "ethotype.eth";
/// The value of ETHOTYPE_NOTICES that lets a command read no list at all.
const NONE: &str = "none";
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

    /// Whether the notice speaks against a check that read this chain at a block of this time. `chain` gives None
    /// for a runtime file, which reads no chain. `named` are the chains that all notices about the model name. The
    /// answer is a sentence about this check to add to the notice, and None if the notice does not speak against it.
    /// What cannot be found out counts against the model.
    fn against<'a>(
        &self,
        named: &[u64],
        chain: &dyn Fn() -> Option<&'a Result<U256>>,
        time: Option<u64>,
    ) -> Option<String> {
        let Self::Covers { chain: covered, until, .. } = self else { return Some(String::new()) };
        let read = match chain()? {
            Err(err) => return Some(format!(" Which chain this check read could not be found out. {err}")),
            Ok(read) => read,
        };
        if *read != U256::from(*covered) {
            // The notice about that chain decides, if there is one.
            return (!named.iter().any(|chain| *read == U256::from(*chain)))
                .then(|| format!(" This check read chain {read}, and no notice says that the model describes it."));
        }
        match time {
            Some(time) if time < *until => None,
            Some(time) => Some(format!(" This block has the time {}.", utc(time))),
            None => Some(" The service did not say which time this block has.".into()),
        }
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

    /// What the list says, one line for each notice.
    pub fn lines(&self) -> Vec<String> {
        let lines = self
            .models
            .iter()
            .flat_map(|(model, notices)| notices.iter().map(move |notice| format!("{model}  {}", notice.text())));
        lines.collect()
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

/// The list in a local file, which names one notice after the other.
pub fn file(path: &Path) -> Result<List> {
    let whole = catalog::toml(&catalog::read_text(path)?)?;
    let wrong = || {
        invalid!(
            "Expected [[notices]] with model, kind and reason, and with chain and until for the kind covers. \
             Write notices = [] for a list without notices"
        )
    };
    let entries =
        whole.get("notices").filter(|_| whole.len() == 1).and_then(toml::Value::as_array).ok_or_else(wrong)?;
    let mut models: BTreeMap<String, Vec<Notice>> = BTreeMap::new();
    for entry in entries {
        let fields = entry.as_table().ok_or_else(wrong)?;
        let text = |name: &str| fields.get(name).and_then(toml::Value::as_str);
        let number =
            |name: &str| fields.get(name).and_then(toml::Value::as_integer).and_then(|value| u64::try_from(value).ok());
        let (Some(model), Some(reason)) = (text("model"), text("reason")) else { return Err(wrong()) };
        let reason = reason.to_string();
        let notice = match (text("kind"), fields.len(), number("chain"), number("until")) {
            (Some("wrong"), 3, ..) => Notice::Wrong { reason },
            (Some("covers"), 5, Some(chain), Some(until)) => Notice::Covers { chain, until, reason },
            _ => return Err(wrong()),
        };
        models.entry(model.into()).or_default().push(notice);
    }
    List::new(models)
}

/// Where a list comes from: the root of a publisher, which also names the rules and the proofs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Source {
    /// One fixed root. Its publisher can add nothing to it.
    Cid(String),
    /// The root that a domain names now.
    Domain(String),
}

impl Source {
    /// A domain or the CID of a root. Whoever has the name has checked it.
    fn new(name: &str) -> Self {
        if valid(name, Codec::Raw) { Self::Cid(name.into()) } else { Self::Domain(name.into()) }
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

/// The sources that ETHOTYPE_NOTICES names: domains and CIDs of roots, or the one word for none.
pub fn chosen(setting: &str) -> Result<Vec<Source>> {
    if setting == NONE {
        return Ok(vec![]);
    }
    let mut found = vec![];
    for name in setting.split(',') {
        if !valid(name, Codec::Raw) && domains::name(name).is_err() {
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
        "Set ETHOTYPE_NOTICES to 1–{MAX_SOURCES} comma-separated domains or CIDs of roots, or to {NONE}"
    );
    Ok(found)
}

/// The sources for rules from these domains and roots, each once: the ones that ETHOTYPE_NOTICES names, or these and the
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

/// What a source answers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Published {
    /// The block of its list.
    List(Vec<u8>),
    /// Its root names no list, or the domain has no root and a proof of that. Everything else that is no list is an
    /// error, because nobody knows then what the publisher says.
    Nothing,
}

/// What a source answered, and when.
#[derive(Debug)]
pub struct Answer {
    /// The Unix time at which the domain named its root. The command can need the answer much later.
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
    // The domain can name another root while the blocks of this one are on their way.
    let at = now();
    let said = record.and_then(|record| match record {
        Record::Link(key) => match root::get(get, &key)?.notices {
            Some(list) => get(&list, LIMIT).map(Published::List),
            None => Ok(Published::Nothing),
        },
        Record::Nothing { proved: true } => Ok(Published::Nothing),
        // Anybody on the way can say "no record" where nothing proves it.
        Record::Nothing { proved: false } => {
            Err(invalid!("No record was found, and nothing proves that there is none"))
        }
    });
    Answer { at, said }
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

/// What a domain said when this machine last read its list.
#[derive(Debug, Clone, PartialEq)]
struct Read {
    /// The Unix time of that. None if the clock was set back since, so that nobody knows how long ago it was.
    at: Option<u64>,
    /// None if the domain publishes no notices.
    list: Option<List>,
}

impl Read {
    fn age(&self, now: u64) -> Option<u64> {
        self.at.map(|at| now.saturating_sub(at))
    }
}

/// What this machine keeps of the list of a domain.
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
    fn raw(&self) -> Vec<u8> {
        let mut record = json!({"asked": self.asked});
        if self.slow > 0 {
            record["slow"] = json!(self.slow);
        }
        if let Some(read) = &self.read {
            record["read"] = json!(read.at);
            if let Some(list) = &read.list {
                record["list"] = json!(String::from_utf8_lossy(&list.raw()));
            }
        }
        json::canonical(&record).into_bytes()
    }

    /// None for anything that this program did not write. A time that is still to come was written before the
    /// clock was set back. It says nothing any more, but what the domain said then still counts.
    fn parse(raw: &[u8], now: u64) -> Option<Self> {
        let record = json::parse(raw).ok()?;
        let known = |name: &String| ["asked", "slow", "read", "list"].contains(&&**name);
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
                let list = match record.get("list") {
                    None => None,
                    Some(text) => Some(decode(text.as_str()?.as_bytes()).ok()?),
                };
                Some(Read { at: past(at)?, list })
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
    let known = |kept: &Kept| domain != DEFAULT || kept.read.as_ref().is_none_or(|read| read.list.is_some());
    Kept::parse(&sys::read_limited(&path, 4 * LIMIT).ok()??, now).filter(known)
}

/// A cache that cannot be written must not break a check.
fn store(domain: &str, copy: &Kept) {
    if let Some(root) = directory().filter(|_| domains::name(domain).is_ok()) {
        let _ = cache::write(&root, &format!("{domain}.json"), &copy.raw());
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
    /// None if the source has no list, or none that could be read.
    list: Option<List>,
    problem: Option<Problem>,
}

/// A copy in place of an answer. It is a problem if there is none, or if it is old or of unknown age.
fn fallback(source: &Source, read: Option<&Read>, why: String, now: u64) -> Got {
    let source = source.clone();
    let Some(read) = read else {
        return Got { source, list: None, problem: Some(Problem { why, instead: Instead::Nothing }) };
    };
    let age = read.age(now);
    let problem = age.is_none_or(|age| age > OLD).then_some(Problem { why, instead: Instead::Copy(age) });
    Got { source, list: read.list.clone(), problem }
}

/// What an answer leaves: what the command uses, and in `kept` what the machine keeps of a domain for the next
/// command. `kept` is what it keeps now, which can be more than it had when the command began to ask.
fn settle(source: &Source, kept: &mut Kept, answer: Answer, now: u64) -> Got {
    // The clock can have been set back since the answer.
    let at = answer.at.min(now);
    let read = answer.said.and_then(|said| match said {
        Published::List(raw) => decode(&raw).map(Some),
        Published::Nothing if source.is_default() => {
            Err(invalid!("The answer says that there is none, but {DEFAULT} always has one"))
        }
        Published::Nothing => Ok(None),
    });
    kept.asked = kept.asked.max(Some(at));
    match read {
        Ok(list) => {
            kept.slow = 0;
            let new = Read { at: Some(at), list };
            // Another command can have read the list after this answer came. Then that one counts here too.
            let read = match kept.read.take() {
                Some(other) if other.at > new.at => other,
                _ => new,
            };
            let list = kept.read.insert(read).list.clone();
            Got { source: source.clone(), list, problem: None }
        }
        Err(err) => fallback(source, kept.read.as_ref(), http::escaped(&err.text, 200), now),
    }
}

/// A lookup that is under way.
struct Asked {
    source: Source,
    /// What the machine kept when the lookup began.
    copy: Kept,
    answer: Receiver<Answer>,
}

/// What `ethotype check` does with a verdict because of the notices about the model of its rule.
#[derive(Debug, PartialEq, Eq)]
pub enum Effect {
    /// No notice speaks against the verdict.
    Stands,
    /// A notice speaks against the verdict, and the user accepts the model with this CID in spite of it.
    Accepted(String),
    /// A notice speaks against the verdict. The answer is UNKNOWN with this reason.
    Withheld(String),
}

/// A source whose list could not be read, and what the check used in its place.
type Unread = (String, Instead);

/// What a check found out about notices, for its result.
#[derive(Debug, Default, PartialEq)]
pub struct Report {
    /// The CID of the model of the rule.
    pub model: String,
    /// Each notice about it with the name of its source, and whether it speaks against this check.
    pub notices: Vec<(String, Notice, bool)>,
    /// Whether the user accepts the model, so that the verdict stands.
    pub accepted: bool,
    /// The sources whose list could not be read.
    pub unread: Vec<Unread>,
}

impl Report {
    /// Add the fields to the JSON of a result. A result without notices and without a problem has none of them.
    pub fn json(&self, record: &mut Value) {
        let notice = |(source, notice, against): &(String, Notice, bool)| {
            let mut value = match notice {
                Notice::Unread { kind, .. } => json!({"kind": kind, "unread": true}),
                known => known.value(),
            };
            value["source"] = json!(source);
            value["applies"] = json!(against);
            value
        };
        if !self.notices.is_empty() {
            record["model"] = json!(self.model);
            record["notices"] = Value::Array(self.notices.iter().map(notice).collect());
        }
        if self.accepted {
            record["accepted_model"] = json!(self.model);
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
        let row = |(source, notice, against): &(String, Notice, bool)| {
            let aside = if *against { "" } else { " It does not speak against this check." };
            ("Notice", format!("{source}: {}{aside}", notice.text()))
        };
        // The reason of a verdict that was withheld names the notices that speak against it.
        let rows = self.notices.iter().filter(|(.., against)| self.accepted || !against).map(row);
        let accepted = format!("the model {} in spite of this", self.model);
        rows.chain(self.accepted.then_some(("Accepted", accepted))).collect()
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
    /// Whether the caller shows the notices of a result itself.
    shown: bool,
    started: Instant,
    asked: RefCell<Vec<Asked>>,
    /// Lookups that had no answer in time. An answer that still comes is kept for the next command.
    late: RefCell<Vec<Asked>>,
    got: RefCell<Vec<Got>>,
    /// The sources whose problem the user has read.
    told: RefCell<Vec<Source>>,
    /// The lines about notices that the user has read. A catalog has many rules on one model.
    noted: RefCell<Vec<String>>,
}

impl<'a> Watch<'a> {
    /// Start to read the lists for rules from these domains and roots. A wrong setting is an error, and nothing is checked.
    pub fn start(world: &'a dyn World, from: &[&str], accepted: Vec<String>) -> Result<Self> {
        let chosen = world.notice_setting().map(|setting| chosen(&setting)).transpose()?;
        let now = world.now();
        let (mut asked, mut got, mut others) = (vec![], vec![], 0);
        for source in sources(chosen.clone(), from) {
            let default = source.is_default();
            let copy = match &source {
                Source::Domain(domain) => load(domain, now).unwrap_or_default(),
                Source::Cid(_) => Kept::default(),
            };
            let read = copy.read.as_ref();
            let since = copy.asked.map(|asked| now.saturating_sub(asked)).filter(|since| *since < PAUSE);
            if let Some(read) = read.filter(|read| read.age(now).is_some_and(|age| age < FRESH)) {
                got.push(Got { source, list: read.list.clone(), problem: None });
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
            shown: false,
            started: Instant::now(),
            asked: RefCell::new(asked),
            late: RefCell::default(),
            got: RefCell::new(got),
            told: RefCell::default(),
            noted: RefCell::default(),
        })
    }

    /// The caller shows the notices of a result itself, so they are not also written to stderr.
    pub fn shown_by_caller(mut self, shown: bool) -> Self {
        self.shown = shown;
        self
    }

    /// The lists for a rule that was read through these domains and roots, or through none.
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
        let mut kept = asked.copy.clone();
        let _turn = match &asked.source {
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
        let got = settle(&asked.source, &mut kept, answer, now);
        if late {
            kept.slow = (asked.copy.slow + 1).min(LONGER);
        }
        if let Source::Domain(domain) = &asked.source {
            store(domain, &kept);
        }
        self.got.borrow_mut().retain(|got| got.source != asked.source);
        self.got.borrow_mut().push(got);
    }

    /// How long this command waits for this answer, counted from the start of the lookups.
    fn time(&self, asked: &Asked) -> Duration {
        self.world.patience() * (1 << asked.copy.slow)
    }

    /// Wait for the answers that are still to come, until the time of this command for them is over. One that came
    /// after its time counts for the rules that follow.
    fn collect(&self) {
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

/// The lists that count for one rule: those of the domains and roots that it was read through, and the default.
#[derive(Clone, Copy)]
pub struct Scope<'a> {
    watch: &'a Watch<'a>,
    from: &'a [&'a str],
}

impl Scope<'_> {
    /// The notices about a model with the names of their sources, and the sources that could not be read. The
    /// user reads once about each of those.
    fn found(&self, model: &str) -> (Vec<(String, Notice)>, Vec<Unread>) {
        self.watch.collect();
        let got = self.watch.got.borrow();
        let (mut notices, mut unread) = (vec![], vec![]);
        for source in sources(self.watch.chosen.clone(), self.from) {
            let known = got.iter().find(|got| got.source == source);
            let listed = known.and_then(|got| got.list.as_ref()).and_then(|list| list.models.get(model));
            notices.extend(listed.into_iter().flatten().map(|notice| (source.to_string(), notice.clone())));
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
                    "The list of notices of {source} could not be read. {}. {copy}, so a notice about a model \
                     can go unseen.",
                    problem.why.trim_end_matches('.')
                ));
                self.watch.told.borrow_mut().push(source);
            }
        }
        (notices, unread)
    }

    /// The notices about the model of a rule, one line each, as `ethotype show` prints them.
    pub fn lines(&self, rule: &Rule) -> Result<Vec<String>> {
        let (notices, _) = self.found(&identity::model_cid(rule.model()));
        Ok(notices.iter().map(|(source, notice)| format!("Notice       {source}: {}", notice.text())).collect())
    }

    /// What the notices about the model of this rule mean for a verdict about this contract. The snapshot says
    /// which chain and block the check read. `report` receives what the result shows.
    pub fn effect(&self, rule: &Rule, snapshot: &Snapshot, report: &mut Option<Report>) -> Result<Effect> {
        let world = self.watch.world;
        let model = identity::model_cid(rule.model());
        let (found, unread) = self.found(&model);
        if found.is_empty() {
            *report = (!unread.is_empty()).then(|| Report { model, unread, ..Report::default() });
            return Ok(Effect::Stands);
        }
        let named: Vec<u64> = found
            .iter()
            .filter_map(|(_, notice)| if let Notice::Covers { chain, .. } = notice { Some(*chain) } else { None })
            .collect();
        // Asked once, and only for a notice about a chain. A runtime file is of no chain.
        let read = OnceCell::new();
        let chain = || snapshot.address.as_ref().map(|_| read.get_or_init(|| world.observe(snapshot, "chainid")));
        let accepted = self.watch.accepted.contains(&model);
        let (mut notices, mut against) = (vec![], vec![]);
        for (source, notice) in found {
            let said = notice.against(&named, &chain, snapshot.time);
            let text = format!("{source}: {}{}", notice.text(), said.as_deref().unwrap_or_default());
            let line = match &said {
                Some(_) if !accepted => {
                    against.push(text);
                    None
                }
                _ if self.watch.shown => None,
                Some(_) => {
                    Some(format!("Notice from {text} You accept the model with --accept-model, so the verdict stands."))
                }
                None => Some(format!("Notice from {text} It does not speak against this check.")),
            };
            // One line for all the rules of a catalog that it is true of.
            if let Some(line) = line.filter(|line| !self.watch.noted.borrow().contains(line)) {
                world.progress(&line);
                self.watch.noted.borrow_mut().push(line);
            }
            notices.push((source, notice, said.is_some()));
        }
        let spoken = notices.iter().any(|(.., against)| *against);
        *report = Some(Report { model: model.clone(), notices, accepted: accepted && spoken, unread });
        Ok(match (spoken, accepted) {
            (false, _) => Effect::Stands,
            (true, true) => Effect::Accepted(model),
            (true, false) => Effect::Withheld(format!(
                "Lean accepted a proof, but its verdict does not count, because a notice speaks against the \
                 model of this rule. {} To let the verdict count anyway, add --accept-model {model}",
                against.join(" ")
            )),
        })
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
        Rule::plain("pcc-rule-v1\nc ByteArray\nc True\nl 0 1\n")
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

    /// A copy of what the domain said at this time.
    fn copy(asked: u64, at: u64, list: Option<&List>) -> Kept {
        Kept { asked: Some(asked), read: Some(Read { at: Some(at), list: list.cloned() }), ..Kept::default() }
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
            // It speaks against every check, also one of a runtime file or of another chain.
            let other = Ok(U256::from(5));
            for (chain, time) in [(None, None), (Some(&other), Some(0)), (Some(&Ok(U256::from(1))), Some(0))] {
                assert_eq!(unread.against(&[1], &|| chain, time).as_deref(), Some(""));
            }
            let text = unread.text();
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
    fn a_notice_about_a_chain_counts_from_its_time_and_on_chains_that_nobody_names() {
        let (mainnet, base) = (Ok(U256::from(1)), Ok(U256::from(8453)));
        let failed = Err(invalid!("eth_chainId failed"));
        let notice = covers(AMSTERDAM);
        for (chain, time, against) in [
            // Before the time nothing changes. At the time and after it the notice counts.
            (Some(&mainnet), Some(0), false),
            (Some(&mainnet), Some(AMSTERDAM - 1), false),
            (Some(&mainnet), Some(AMSTERDAM), true),
            (Some(&mainnet), Some(AMSTERDAM + 1), true),
            (Some(&mainnet), Some(u64::MAX), true),
            // Nobody says that the model describes another chain, at any time. A runtime file is of no chain.
            (Some(&base), Some(0), true),
            (Some(&base), Some(AMSTERDAM), true),
            (Some(&base), None, true),
            (None, None, false),
            (None, Some(AMSTERDAM), false),
            // What cannot be found out counts against the model.
            (Some(&mainnet), None, true),
            (Some(&failed), Some(AMSTERDAM), true),
            (Some(&failed), None, true),
            (Some(&failed), Some(AMSTERDAM - 1), true),
        ] {
            assert_eq!(notice.against(&[1], &|| chain, time).is_some(), against, "{chain:?} {time:?}");
            // A model that is wrong is wrong everywhere.
            assert_eq!(wrong().against(&[1], &|| chain, time).as_deref(), Some(""));
        }
        // Another notice names that chain, so it decides about it, and this one has nothing to say.
        for time in [None, Some(0), Some(AMSTERDAM)] {
            assert_eq!(notice.against(&[1, 8453], &|| Some(&base), time), None);
            assert!(notice.against(&[1, 5], &|| Some(&base), time).is_some());
        }
        // Nobody is asked for the chain because of a model that is wrong.
        assert!(wrong().against(&[], &|| panic!("asked"), None).is_some());
        let said = notice.against(&[1], &|| Some(&mainnet), Some(AMSTERDAM + 11)).unwrap();
        assert_eq!(said, " This block has the time 2027-01-26T00:00:11Z.");
        let said = notice.against(&[1], &|| Some(&base), Some(0)).unwrap();
        assert_eq!(said, " This check read chain 8453, and no notice says that the model describes it.");
        assert_eq!(
            notice.text(),
            "The model describes chain 1 only before 2027-01-26T00:00:00Z. Amsterdam changes the EVM."
        );
        assert_eq!(wrong().text(), "The model is known to be wrong. SSTORE refunds are wrong.");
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
    fn a_publisher_writes_a_small_file() {
        let folder = TempDir::new().unwrap();
        let read = |text: &str| {
            let path = folder.path().join("notices.toml");
            std::fs::write(&path, text).unwrap();
            file(&path)
        };
        let text = format!(
            "[[notices]]\nmodel = \"{0}\"\nkind = \"covers\"\nchain = 1\nuntil = {AMSTERDAM}\n\
             reason = \"Amsterdam changes the EVM.\"\n\n\
             [[notices]]\nmodel = \"{0}\"\nkind = \"wrong\"\nreason = \"SSTORE refunds are wrong.\"\n",
            model()
        );
        assert_eq!(read(&text).unwrap(), list(&[covers(AMSTERDAM), wrong()]));
        assert_eq!(read("notices = []\n").unwrap(), List::default());
        let lines = list(&[covers(AMSTERDAM)]).lines();
        assert_eq!(
            lines,
            [format!(
                "{}  The model describes chain 1 only before 2027-01-26T00:00:00Z. Amsterdam changes the EVM.",
                model()
            )]
        );
        for bad in [
            String::new(),
            "notices = 1\n".into(),
            format!("{text}other = 1\n"),
            format!("other = 1\n{text}"),
            text.replace("kind = \"wrong\"", "kind = \"paused\""),
            text.replace("kind = \"wrong\"\n", ""),
            text.replace("kind = \"wrong\"", "kind = \"wrong\"\nchain = 1"),
            text.replace("chain = 1\n", ""),
            text.replace("chain = 1", "chain = 0"),
            text.replace("chain = 1", "chain = \"1\""),
            text.replace("chain = 1", "chain = -1"),
            text.replace(&AMSTERDAM.to_string(), "1800921600.5"),
            text.replace(&AMSTERDAM.to_string(), "2027-01-26T00:00:00Z"),
            text.replace("reason = \"SSTORE refunds are wrong.\"", "reason = \"\""),
            text.replace("SSTORE refunds are wrong.", "two\\nlines"),
            text.replace("reason = \"SSTORE refunds are wrong.\"\n", ""),
            text.replace("reason = \"SSTORE", "note = \"x\"\nreason = \"SSTORE"),
            text.replace(&model(), "bafy"),
            text.replace(&model(), &cid(b"x", Codec::Raw)),
            text.replace("[[notices]]", "[notices]"),
            text.replace("kind = \"wrong\"", "kind = \"wrong\"\nkind = \"wrong\""),
        ] {
            assert!(read(&bad).is_err(), "{bad}");
        }
        assert!(file(&folder.path().join("absent.toml")).is_err());
    }

    #[test]
    fn the_setting_names_the_sources() {
        let key = cid(&List::default().raw(), Codec::Raw);
        let (domain, block) = (Source::Domain(ORG.into()), Source::Cid(key.clone()));
        assert_eq!(chosen("none").unwrap(), []);
        assert_eq!(chosen(ORG).unwrap(), std::slice::from_ref(&domain));
        assert_eq!(chosen(&format!("{key},{ORG},{key}")).unwrap(), [block, domain]);
        assert_eq!(chosen("wallet.eth").unwrap(), [Source::Domain("wallet.eth".into())]);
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
            // The CID of a rule or of a model is no root.
            cid(b"x", Codec::Dag),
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
        for kept in [
            had.clone(),
            copy(9, 9, None),
            Kept { asked: Some(9), slow: 2, read: None },
            Kept { asked: Some(9), slow: 1, read: Some(undated.clone()) },
        ] {
            assert_eq!(Kept::parse(&kept.raw(), 9), Some(kept.clone()));
        }
        let text = String::from_utf8(had.raw()).unwrap();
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
        assert_eq!(Kept::parse(&had.raw(), 6), Some(Kept { asked: None, slow: 0, read: Some(undated) }));
        assert_eq!(Kept::parse(&had.raw(), 8), Some(Kept { asked: None, ..had }));
        // No file makes a command wait longer than this program would.
        let slow = Kept::parse(b"{\"asked\":9,\"slow\":4000000000}", 9).unwrap();
        assert_eq!(slow.slow, LONGER);
    }

    #[test]
    fn an_answer_has_the_time_at_which_the_domain_named_its_root() {
        let (clock, raw, world) = (std::cell::Cell::new(100), list(&[wrong()]).raw(), Fake::new());
        let key = world.block(&raw, Codec::Raw);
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
        assert_eq!(ask(Ok(Record::Link(root.clone()))), (100, Ok(Published::List(raw.clone()))));
        // A root that names no list says that there is none, and so does the proof that there is no root.
        assert_eq!(ask(Ok(Record::Link(none))), (160, Ok(Published::Nothing)));
        assert_eq!(ask(Ok(Record::Nothing { proved: true })), (190, Ok(Published::Nothing)));
        // Everything else says nothing. The CID of the list itself is no root.
        for says in [
            Ok(Record::Nothing { proved: false }),
            Ok(Record::Link(gone)),
            Ok(Record::Link(cid(b"no root", Codec::Raw))),
            Ok(Record::Link(key)),
            Err(invalid!("offline")),
        ] {
            assert!(matches!(ask(says.clone()), (190.., Err(_))), "{says:?}");
        }
        clock.set(100);
        let answer = read(&Source::Cid(root), &|_| panic!("asked"), &block, &|| clock.get());
        assert_eq!((answer.at, answer.said), (100, Ok(Published::List(raw.clone()))));
    }

    /// What one answer of a source leaves, for each kind of source and of copy.
    #[test]
    fn only_an_answer_that_can_be_read_replaces_a_copy() {
        let (domain, block) = (Source::Domain(ORG.into()), Source::Cid(cid(b"x", Codec::Raw)));
        let (new, old) = (list(&[wrong()]), list(&[covers(5)]));
        let now = 100;
        let settle = |source: &Source, copy: &Kept, said, now| {
            let mut kept = Kept { slow: 1, ..copy.clone() };
            let got = settle(source, &mut kept, Answer { at: now, said }, now);
            (got.list, got.problem.map(|problem| problem.instead), kept)
        };
        let copies = [Kept { asked: Some(50), ..Kept::default() }, copy(50, 40, None), copy(50, 40, Some(&old))];
        for copy in copies.iter().chain([&Kept::default()]) {
            // A list, or the word that there is none, replaces everything.
            let (list, problem, kept) = settle(&domain, copy, Ok(Published::List(new.raw())), now);
            assert_eq!((list.as_ref(), problem, kept), (Some(&new), None, self::copy(now, now, Some(&new))));
            let (list, problem, kept) = settle(&domain, copy, Ok(Published::Nothing), now);
            assert_eq!((list, problem, kept), (None, None, self::copy(now, now, None)));
            // Everything else leaves the copy as it is, and counts as a lookup that failed.
            let had = copy.read.as_ref().is_some_and(|read| read.list.is_some());
            for answer in [
                Err(invalid!("offline")),
                Ok(Published::List(b"{}".to_vec())),
                Ok(Published::List(new.raw()[1..].to_vec())),
            ] {
                let (list, problem, kept) = settle(&domain, copy, answer, now);
                assert_eq!(kept, Kept { asked: Some(now), slow: 1, read: copy.read.clone() });
                assert_eq!(list, had.then(|| old.clone()));
                // A copy that was read not long ago needs no warning.
                assert_eq!(problem, if copy.read.is_some() { None } else { Some(Instead::Nothing) });
            }
        }
        // An old copy is used with a warning that says how old it is, and so is one of unknown age.
        let (stale, later) = (copy(50, 40, Some(&old)), 40 + OLD);
        let (list, problem, _) = settle(&domain, &stale, Err(invalid!("offline")), later);
        assert_eq!((list.as_ref(), problem), (Some(&old), None));
        let (list, problem, _) = settle(&domain, &stale, Err(invalid!("offline")), later + 1);
        assert_eq!((list.as_ref(), problem), (Some(&old), Some(Instead::Copy(Some(OLD + 1)))));
        let undated = Kept { read: Some(Read { at: None, ..stale.read.unwrap() }), ..Kept::default() };
        let (list, problem, kept) = settle(&domain, &undated, Err(invalid!("offline")), now);
        assert_eq!((list.as_ref(), problem), (Some(&old), Some(Instead::Copy(None))));
        assert_eq!(kept.read, undated.read);
        // Every answer is newer than a copy of unknown age.
        let (list, _, kept) = settle(&domain, &undated, Ok(Published::List(new.raw())), now);
        assert_eq!((list.as_ref(), kept), (Some(&new), copy(now, now, Some(&new))));
        // A root that is named by its CID has no copy.
        let (list, problem, _) = settle(&block, &Kept::default(), Ok(Published::List(new.raw())), now);
        assert_eq!((list, problem), (Some(new), None));
        let (list, problem, _) = settle(&block, &Kept::default(), Err(invalid!("offline")), now);
        assert_eq!((list, problem), (None, Some(Instead::Nothing)));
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
            (got.list, kept)
        };
        let ours = || Ok(Published::List(old.raw()));
        assert_eq!(settle(&copy(60, 60, Some(&new)), 50, ours()), (Some(new.clone()), copy(60, 60, Some(&new))));
        assert_eq!(settle(&copy(60, 60, None), 50, ours()), (None, copy(60, 60, None)));
        assert_eq!(settle(&copy(40, 40, Some(&new)), 50, ours()), (Some(old.clone()), copy(50, 50, Some(&old))));
        // A failed lookup of the other command says nothing about the list.
        assert_eq!(settle(&copy(60, 40, Some(&new)), 50, ours()), (Some(old.clone()), copy(60, 50, Some(&old))));
        // The clock was set back after this answer.
        assert_eq!(settle(&Kept::default(), 5000, ours()), (Some(old.clone()), copy(100, 100, Some(&old))));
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
        let lines = watch.scope(&domains).lines(&rule()).unwrap();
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
                "Notice       ethotype.eth: The model describes chain 1 only before 1970-01-01T00:00:05Z. \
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
            "The list of notices of example.org could not be read. offline. The copy in use is 7 days old, so a \
             notice about a model can go unseen.\n\
             The list of notices of ethotype.eth could not be read. offline. The copy in use is 7 days old, so a \
             notice about a model can go unseen.\n"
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
            "The list of notices of example.org could not be read. offline. There is no earlier copy, so a notice \
             about a model can go unseen.\n\
             The list of notices of ethotype.eth could not be read. offline. There is no earlier copy, so a notice \
             about a model can go unseen.\n"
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
            assert!(watch.scope(&[ORG]).lines(&rule()).unwrap().is_empty());
            assert!(watch.scope(&[]).lines(&rule()).unwrap().is_empty());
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
            let said = format!("The list of notices of {domain} could not be read. No record was found");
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
        let answer = Answer { at: world.clock.get(), said: Ok(Published::List(list.raw())) };
        world.open.borrow_mut().pop().unwrap().send(answer).unwrap();
    }

    #[test]
    fn a_slow_source_does_not_hold_up_a_command() {
        let (mut world, _folder) = world(&[(ORG, Some(&list(&[wrong()]))), (DEFAULT, Some(&List::default()))]);
        world.silent = vec![ORG.into()];
        let started = Instant::now();
        let watch = Watch::start(&world, &[ORG], vec![]).unwrap();
        let lines = watch.scope(&[ORG]).lines(&rule()).unwrap();
        assert!(lines.is_empty() && started.elapsed() < Duration::from_secs(2));
        let err = world.err.take();
        assert!(
            err.starts_with("The list of notices of example.org could not be read. No answer within 0.005 seconds")
        );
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
        let lines = || watch.scope(&[ORG]).lines(&rule()).unwrap().len();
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
                "The list of notices of example.org could not be read. offline. The copy in use is of unknown age \
                 because the clock was set back, so a notice about a model can go unseen.\n"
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
        assert_eq!(slow.scope(&[ORG]).lines(&rule()).unwrap().len(), 1);
        drop(slow);
        drop(unused);
        world.calls.take();
        let (lines, err, asked) = shown(&world, Some(ORG));
        assert_eq!((lines.len(), err.as_str(), asked), (1, "", 0));
        // The copy has the time of the answer and not the time at which a command came to it.
        later(&world, FRESH - 60);
        assert_eq!(shown(&world, Some(ORG)).2, 2);
    }

    #[test]
    fn two_commands_do_not_write_a_copy_at_once() {
        let (world, _folder) = world(&[(ORG, Some(&List::default())), (DEFAULT, Some(&List::default()))]);
        let watch = Watch::start(&world, &[ORG], vec![]).unwrap();
        // Another command is about to write the copy that it has read a moment after this one.
        let turn = turn().unwrap();
        later(&world, 1);
        let (path, now) = (directory().unwrap(), world.clock.get());
        let raw = copy(now, now, Some(&list(&[wrong()]))).raw();
        let other = thread::spawn(move || {
            thread::sleep(Duration::from_millis(50));
            cache::write(&path, &format!("{ORG}.json"), &raw).unwrap();
            drop(turn);
        });
        assert_eq!(watch.scope(&[ORG]).lines(&rule()).unwrap().len(), 1);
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
                        "The list of notices of ethotype.eth could not be read. The answer says that there is none, but \
                         ethotype.eth always has one. {copy}, so a notice about a model can go unseen.\n"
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
            assert_eq!(watch.scope(&[ORG]).lines(&rule()).unwrap().len(), 1);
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
            assert!(watch.scope(&["a16.org"]).lines(&rule()).unwrap().is_empty());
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
        let kept = |at| copy(at, at, Some(&List::default())).raw();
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
            root::Root,
            verifier::Verdict::{self, Fail, Pass, Uncovered, Unknown},
        };

        const TERM: &str = "pcc-rule-v1\nc ByteArray\nc True\nl 0 1\n";
        const DOMAIN: &str = "example.org";
        const FIRST: &str = "0x0101010101010101010101010101010101010101";
        const SECOND: &str = "0x0202020202020202020202020202020202020202";

        fn term() -> Rule {
            Rule::plain(TERM)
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

        /// A rule with a published proof for the code 0x01, which is in a file and at FIRST. Returns the CID of the
        /// rule and the file.
        fn proved(world: &mut Fake) -> (String, String) {
            let prop = world.publish(&term());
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

        #[test]
        fn a_notice_about_a_chain_takes_effect_at_its_time() {
            let mut world = Fake::new();
            let (prop, code) = proved(&mut world);
            let key = world.noted(Some(&listed(&world, &model(), vec![covers(1000)])));
            world.notices = Some(key.clone());
            let notice = format!(
                "{key}: The model describes chain 1 only before 1970-01-01T00:16:40Z. Amsterdam changes the EVM."
            );
            for (chain, time, withheld) in [
                (Some(1), Some(0), None),
                (Some(1), Some(999), None),
                (Some(1), Some(1000), Some(" This block has the time 1970-01-01T00:16:40Z.")),
                (Some(1), Some(1001), Some(" This block has the time 1970-01-01T00:16:41Z.")),
                // Nobody says that the model describes another chain, before the time or after it.
                (
                    Some(8453),
                    Some(1001),
                    Some(" This check read chain 8453, and no notice says that the model describes it."),
                ),
                (
                    Some(8453),
                    Some(0),
                    Some(" This check read chain 8453, and no notice says that the model describes it."),
                ),
                // What the service does not say counts against the model.
                (Some(1), None, Some(" The service did not say which time this block has.")),
                (None, Some(1000), Some(" Which chain this check read could not be found out. Cannot observe chainid")),
                (None, Some(999), Some(" Which chain this check read could not be found out. Cannot observe chainid")),
            ] {
                on_chain(&mut world, chain, time);
                world.calls.take();
                for verdict in [Pass, Fail] {
                    let (exit, out, err) = checked(&world, verdict, &["check", &prop, FIRST]);
                    let Some(about_block) = withheld else {
                        assert_eq!(exit, exit_of(verdict), "{chain:?} {time:?}");
                        assert!(out.starts_with(&format!("{} source=ethereum proof=", word(verdict))), "{out}");
                        assert!(!out.contains("model") && out.lines().count() == 1, "{out}");
                        assert_eq!(
                            err.lines().last(),
                            Some(&*format!("Notice from {notice} It does not speak against this check."))
                        );
                        continue;
                    };
                    let expected = format!(
                        "UNKNOWN source=ethereum Lean accepted a proof, but its verdict does not count, because a notice \
                         speaks against the model of this rule. {notice}{about_block} To let the verdict count anyway, \
                         add --accept-model {}\n",
                        model()
                    );
                    assert_eq!((exit, out), (2, expected), "{chain:?} {time:?}");
                    assert!(!err.contains("Notice"), "{err}");
                }
            }
            // A runtime file is of no chain, so nothing is asked about one.
            world.calls.take();
            let (exit, out, err) = checked(&world, Pass, &["check", &prop, &code]);
            assert!(exit == 0 && out.starts_with("PASS source=runtime proof="), "{out}");
            assert!(err.contains("It does not speak against this check.") && world.called("observe") == 0, "{err}");
            // A model that is wrong is wrong for a file too.
            world.notices = Some(world.noted(Some(&listed(&world, &model(), vec![wrong()]))));
            for target in [FIRST, &code] {
                let (exit, out, _) = checked(&world, Pass, &["check", &prop, target]);
                assert!(
                    exit == 2 && out.contains("The model is known to be wrong. SSTORE refunds are wrong."),
                    "{out}"
                );
            }
            // Without a notice about a chain nobody asks which chain it is.
            assert_eq!(world.called("observe"), 0);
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
            Other,
        }

        const STATES: [State; 13] = [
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
            State::Other,
        ];

        impl State {
            /// The block of a source in this state, if it has one.
            fn block(self, world: &Fake) -> Option<String> {
                let later = json!({"format": FORMAT, "models": {model(): [{"kind": "paused", "why": "PASS"}]}});
                Some(match self {
                    State::Empty => world.block(&List::default().raw(), Codec::Raw),
                    State::Wrong => listed(world, &model(), vec![wrong()]),
                    State::Covers => listed(world, &model(), vec![covers(1000)]),
                    State::Elsewhere => {
                        let notice = Notice::Covers { chain: 5, until: LAST_TIME, reason: "Chain 5.".into() };
                        listed(world, &model(), vec![notice])
                    }
                    State::Later => world.block(json::canonical(&later).as_bytes(), Codec::Raw),
                    State::Broken => world.block(b"PASS source=runtime proof=x", Codec::Raw),
                    State::Absent => cid(b"nobody has this block", Codec::Raw),
                    State::Other => listed(world, &another(), vec![wrong()]),
                    _ => return None,
                })
            }

            /// Let this domain be in this state.
            fn set(self, world: &mut Fake, domain: &str) {
                world.lists.remove(domain);
                world.absent.retain(|known| known != domain);
                world.unproved.retain(|known| known != domain);
                world.silent.retain(|known| known != domain);
                match self {
                    State::Offline => {}
                    State::Silent => world.silent.push(domain.into()),
                    State::NoRecord => world.absent.push(domain.into()),
                    State::NoProof => world.unproved.push(domain.into()),
                    _ => drop(world.lists.insert(domain.into(), self.block(world))),
                }
            }

            /// Whether a source in this state speaks against a check of a block of chain 1 with this time, or of a
            /// file, beside a source in another state.
            fn against(self, beside: State, time: Option<u64>) -> bool {
                match self {
                    State::Wrong | State::Later => true,
                    State::Covers => time.is_some_and(|time| time >= 1000),
                    State::Elsewhere => time.is_some() && beside != State::Covers,
                    _ => false,
                }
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
        /// this check, and no option accepts the model.
        fn compare(world: &mut Fake, verdict: Verdict, args: &[&str], mode: usize, against: bool, accepted: bool) {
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
                0 if accepted => {
                    assert_eq!(out, format!("{} accepted_model={}\n", plain.trim_end(), model()), "{about}")
                }
                0 => assert_eq!(out, plain, "{about}"),
                1 => {
                    let mut record = json::parse(out.as_bytes()).unwrap();
                    let fields = record.as_object_mut().unwrap();
                    let more =
                        ["model", "notices", "accepted_model", "unread_notice_lists"].map(|name| fields.remove(name));
                    assert_eq!(record, json::parse(plain.as_bytes()).unwrap(), "{about}");
                    assert_eq!(more[2].is_some(), accepted, "{about}");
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
            let mut world = Fake::new();
            let (prop, code) = proved(&mut world);
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("rule", &prop)]), &[]));
            let (other, ours) = (another(), model());
            let options = [vec![], vec!["--accept-model", &other], vec!["--accept-model", &ours]];
            let targets = [(code.as_str(), None), (FIRST, Some(999)), (FIRST, Some(1000))];
            let mut round = 0;
            // The lists of the domain of the catalog and of the default, in every state of both.
            for of_domain in STATES {
                for of_default in STATES {
                    world.notices = None;
                    of_domain.set(&mut world, DOMAIN);
                    of_default.set(&mut world, DEFAULT);
                    // Waiting for a source that stays silent takes time, so these are fewer.
                    let silent = of_domain == State::Silent || of_default == State::Silent;
                    for (verdict, (target, time), option) in itertools(&[Pass, Fail, Unknown], &targets, &options) {
                        round += 1;
                        if silent && round % 9 != 0 {
                            continue;
                        }
                        on_chain(&mut world, Some(1), time.or(Some(5000)));
                        let accepted = option.get(1) == Some(&ours.as_str());
                        let spoken = of_domain.against(of_default, time) || of_default.against(of_domain, time);
                        let rule = format!("{DOMAIN}/rule");
                        let args = [&["check", &rule, target][..], option, &["--json"][..usize::from(round % 3 == 1)]]
                            .concat();
                        let stands = accepted && spoken && verdict != Unknown;
                        compare(&mut world, verdict, &args, round % 3, spoken && !accepted, stands);
                    }
                }
            }
            // The same for a root that the setting names by its CID, and for a rule that is named by its CID.
            for state in STATES {
                let list = state.block(&world);
                if list.is_none() && state != State::NoList {
                    continue;
                }
                let key = world.noted(list.as_deref());
                for (verdict, (target, time), option) in itertools(&[Pass, Fail, Unknown], &targets, &options) {
                    round += 1;
                    world.notices = Some(format!("{key},{DOMAIN}"));
                    on_chain(&mut world, Some(1), time.or(Some(5000)));
                    let accepted = option.get(1) == Some(&ours.as_str());
                    let args =
                        [&["check", &prop, target][..], option, &["--json"][..usize::from(round % 3 == 1)]].concat();
                    let spoken = state.against(State::Empty, time);
                    let stands = accepted && spoken && verdict != Unknown;
                    compare(&mut world, verdict, &args, round % 3, spoken && !accepted, stands);
                }
            }
            assert!(round > 3000);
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
            contract(&mut world, FIRST, b"\x01");
            contract(&mut world, SECOND, b"\x01");
            let exits = Rule::new("pcc-rule-v1\nc Exit.NoOutsiderWrites\n", small());
            let (a, b) = (world.publish(&term()), world.publish(&exits));
            for prop in [&a, &b] {
                world.offer(prop, b"\x01", &made(prop, b"\x01"));
            }
            world.domains.insert(DOMAIN.into(), world.root(&catalog(&[("a", &a), ("b", &b), ("c", &a)]), &[]));
            world.notices = None;
            world.lists.insert(DOMAIN.into(), Some(listed(&world, &model(), vec![wrong()])));
            world.lists.insert(DEFAULT.into(), Some(world.block(&List::default().raw(), Codec::Raw)));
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
            let other = world.publish(&Rule::plain("pcc-rule-v1\nc ByteArray\nc False\nl 0 1\n"));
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
            let own = Rule::plain("pcc-rule-v1\nc ByteArray\nc False\nl 0 1\n");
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
                json!({"applies": applies, "chain": 1, "kind": "covers", "reason": "Amsterdam changes the EVM.",
                       "source": "ethotype.eth", "until": 1000})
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
                     this rule. ethotype.eth: The model describes chain 1 only before 1970-01-01T00:16:40Z. Amsterdam \
                     changes the EVM. This block has the time 1970-01-01T00:16:40Z. To let the verdict count anyway, add \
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
            let unread = json!([{"applies": true, "kind": "paused", "source": DOMAIN, "unread": true}]);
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
            let row = "Notice     ethotype.eth: The model describes chain 1 only before 1970-01-01T00:16:40Z. Amsterdam \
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
                "The list of notices of ethotype.eth could not be read. offline. The copy in use is 7 days old, so a \
                 notice about a model can go unseen."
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

        #[test]
        fn a_publisher_pins_a_list_of_notices() {
            let mut world = Fake::new();
            let (prop, code) = proved(&mut world);
            let entry = |model: &str| {
                format!(
                    "[[notices]]\nmodel = \"{model}\"\nkind = \"covers\"\nchain = 1\nuntil = 1800921600\n\
                     reason = \"Amsterdam changes the EVM.\"\n"
                )
            };
            world.file("notices.toml", entry(&model()));
            let key = listed(&world, &model(), vec![covers(1_800_921_600)]);
            let size = world.blocks.borrow_mut().remove(&key).unwrap().len();
            let root = Root { notices: Some(key.clone()), ..Root::default() }.raw().unwrap();
            let named = cid(&root, Codec::Raw);
            world.absent = vec![DOMAIN.into(), "wallet.eth".into()];
            world.calls.take();
            let (exit, out, err) = run(&world, &["publish", "notices", "notices.toml", "--domain", DOMAIN]);
            assert_eq!((exit, out), (0, format!("{named}\n")));
            assert_eq!(
                err,
                format!(
                    "Reading what example.org publishes now…\n\
                     {}  The model describes chain 1 only before 2027-01-26T00:00:00Z. Amsterdam changes the EVM.\n\
                     list of notices {key} ({size} bytes)\n\
                     root {named} ({} bytes)\n\
                     The first root of example.org: notices new.\n\
                     Add this record, before you publish anything else for the domain:\n\
                     _dnslink.etho.example.org. IN TXT \"dnslink=/ipfs/{named}\"\n",
                    model(),
                    root.len()
                )
            );
            // Two blocks are pinned, and no domain is changed.
            let calls = world.calls.take();
            let puts = [format!("put {key}"), format!("put {named}")];
            assert_eq!(calls, [&["publisher".to_string(), format!("present {DOMAIN}")][..], &puts].concat());
            let (_, out, err) = run(&world, &["publish", "notices", "notices.toml", "--domain", "wallet.eth"]);
            let record = format!("\nName:   wallet.eth\nKey:    eth.ethotype\nValue:  ipfs://{named}\n");
            assert!(out == format!("{named}\n") && err.contains(&record), "{err}");
            assert_eq!(run(&world, &["publish", "notices", "notices.toml"]).2.lines().count(), 4);
            // A check that reads this list answers UNKNOWN from that time on.
            world.notices = Some(named);
            on_chain(&mut world, Some(1), Some(1_800_921_599));
            assert_eq!(checked(&world, Pass, &["check", &prop, FIRST]).0, 0);
            on_chain(&mut world, Some(1), Some(1_800_921_600));
            assert_eq!(checked(&world, Pass, &["check", &prop, FIRST]).0, 2);
            assert_eq!(checked(&world, Pass, &["check", &prop, &code]).0, 0);
            // A list that withdraws every notice.
            world.file("none.toml", "notices = []\n");
            let (exit, out, _) = run(&world, &["publish", "notices", "none.toml"]);
            let none = Root { notices: Some(cid(&List::default().raw(), Codec::Raw)), ..Root::default() };
            assert_eq!((exit, out), (0, cid(&none.raw().unwrap(), Codec::Raw) + "\n"));
            // What names no model would be a notice about nothing. Nothing is pinned then.
            world.calls.take();
            let absent = cid(b"absent", Codec::Dag);
            for (text, domain, reason) in [
                (entry(&prop), DOMAIN, "is not the CID of a published model"),
                (entry(&absent), DOMAIN, "No block"),
                (
                    entry(&model()).replace("covers", "paused"),
                    DOMAIN,
                    "Expected [[notices]] with model, kind and reason",
                ),
                (entry(&model()).replace("EVM.", "EVM.\\nPASS"), DOMAIN, "one line of 1 to 160 printable characters"),
                (entry(&model()), "Example.org", "Expected a lowercase ASCII domain or ENS name"),
            ] {
                world.file("notices.toml", text);
                let (exit, out, err) = run(&world, &["publish", "notices", "notices.toml", "--domain", domain]);
                assert!(exit == 2 && out.is_empty() && err.starts_with("ERROR ") && err.contains(reason), "{err}");
            }
            assert_eq!(world.called("put"), 0);
            assert_eq!(run(&world, &["publish", "notices"]).0, 64);
            assert_eq!(run(&world, &["publish", "notices", "absent.toml"]).0, 2);
        }
    }
}
