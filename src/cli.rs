//! Publish and adopt Lean predicates, then verify deployed code via IPFS.
use crate::{
    bundle,
    catalog::{self, Catalog},
    commands::{self, Args},
    content::{self, Codec, cid, hex, sha256, suggestion, valid, validate_name},
    display::{self, Record, harmless, quoted},
    document::{self, Document},
    domains::{self, Record as Named},
    error::{Error, Kind, Result},
    ethereum::{Snapshot, Target},
    http, identity,
    inputs::{self, Wallet},
    invalid, json, lean, library, limits,
    models::Rule,
    need,
    notices::{self, Effect, Scope, Watch},
    pending,
    project::{self, Choice, Code, Terms},
    property_dag,
    publication::{self, Part, Whole},
    publisher::{self, is_key},
    resolver::{self, Observed, Proof, Tried},
    shared, sys, toolchain,
    verifier::{Evidence, UNCOVERED, Verdict, status},
    world::{Real, World},
};
use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

/// A verdict and its line for scripts.
type Outcome = (Verdict, String);

fn word(verdict: Verdict) -> &'static str {
    match verdict {
        Verdict::Pass => "PASS",
        Verdict::Fail => "FAIL",
        Verdict::Uncovered | Verdict::Unknown => "UNKNOWN",
    }
}

/// Show ./a//b as a/b, like all paths in messages.
fn path(text: &str) -> PathBuf {
    let short: PathBuf = Path::new(text).components().filter(|part| *part != Component::CurDir).collect();
    if short.as_os_str().is_empty() { ".".into() } else { short }
}

/// Publish a block that links others. What it links has gone before.
fn publish(world: &dyn World, label: &str, data: &[u8]) -> Result<String> {
    let (key, gap) = world.keep(data)?;
    world.progress(&format!("{label} {key} ({} bytes)", data.len()));
    if let Some(gap) = gap {
        world.progress(&format!(
            "WARNING your IPFS node could not get everything that this {label} links, so somebody else has to keep the \
             rest online. {gap}"
        ));
    }
    Ok(key)
}

/// The value of --proof, a CID or a file. The file is read before anything else happens.
/// A file that does not exist is a wrong command line: nothing was checked, so UNKNOWN would mislead.
fn proof_source(args: &Args) -> Result<Option<Proof>> {
    let Some(text) = args.get("--proof") else { return Ok(None) };
    if text.is_empty() {
        return Err(args.command.error("Empty --proof argument. Supply a raw proof CID or a file with a proof block"));
    }
    if valid(text, Codec::Raw) {
        return Ok(Some(Proof::Cid(text.into())));
    }
    if valid(text, Codec::Dag) {
        return Err(args.command.error("Expected a raw proof CID or a file with a proof block"));
    }
    let source = path(text);
    if !source.is_file() {
        let text =
            format!("No proof file at {}. Supply a raw proof CID or a file with a proof block", source.display());
        return Err(args.command.error(&text));
    }
    let block = sys::read_limited(&source, limits::BLOCK)?.filter(|block| !block.is_empty());
    Ok(Some(Proof::Block(block.ok_or_else(|| invalid!("Empty proof file or block exceeds 1 MiB"))?)))
}

fn is_address(text: &str) -> bool {
    text.strip_prefix("0x").is_some_and(|hex| hex.len() == 40 && hex.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// An address on the chain, or a file with runtime bytecode.
fn target_of(text: &str) -> Result<Target> {
    if is_address(text) {
        return Ok(Target::Address(text.into()));
    }
    need!(Path::new(text).is_file(), "{text} is neither a contract address nor a file with runtime bytecode as hex");
    Ok(Target::File(path(text)))
}

fn shown(target: &Target) -> String {
    match target {
        Target::Address(address) => address.clone(),
        Target::File(path) => path.display().to_string(),
    }
}

/// What the user supplied for a check.
#[derive(Clone, Copy)]
struct Given<'a> {
    /// The name of the rule.
    reference: Option<&'a str>,
    /// The domain or the document that a saved choice came from.
    source: Option<&'a str>,
    /// Whose document the rule was read from: the source of a saved choice, or the one that the user names.
    publisher: Option<&'a str>,
    wallet: &'a Wallet,
    proof: Option<&'a Proof>,
    /// Whether the block must stay the one that was read: other rules are answered at it, as in a check of a whole
    /// catalog, or it is the second one already.
    shared: bool,
    /// The sources whose notices count for this rule.
    notices: Scope<'a>,
}

/// What a search could not read. The answer says so.
#[derive(Default)]
struct Unread {
    /// The source of a saved choice, if its document was needed to find proofs.
    source: Option<String>,
    /// Everything else, as sentences with a space before each.
    more: String,
}

impl Unread {
    fn text(&self) -> String {
        let source = self.source.as_ref().map(|source| format!(" The document of {source} could not be read."));
        source.unwrap_or_default() + &self.more
    }
}

/// One rule to check.
struct Question<'a> {
    world: &'a dyn World,
    prop: &'a str,
    rule: Rule,
    given: Given<'a>,
}

impl<'a> Question<'a> {
    fn new(world: &'a dyn World, prop: &'a str, local: Option<Rule>, given: Given<'a>) -> Result<Self> {
        Ok(Self { world, prop, rule: local.map_or_else(|| world.rule(prop), Ok)?, given })
    }

    /// The labels of the wallet inputs that this rule needs.
    fn labels(&self) -> Result<Vec<String>> {
        let names = inputs::names(&self.rule)?;
        Ok(names.iter().filter_map(|name| name.strip_prefix("wallet:")).map(String::from).collect())
    }

    /// Refuse inputs that the rule does not read.
    fn exact(&self) -> Result {
        let labels = self.labels()?;
        need!(
            self.given.wallet.keys().all(|name| labels.contains(name)),
            "Unexpected wallet input. Check ethotype show for the required names"
        );
        Ok(())
    }

    /// Whether one of the proofs in this directory gave an answer. Their libraries and premises are fetched like those of
    /// any other proof, so with more places to ask it can be worth to try them `again`.
    fn saved(
        &self,
        codes: &[Vec<u8>],
        again: bool,
        tried: &mut Tried,
        visit: &mut dyn FnMut(Vec<Evidence>) -> Result<bool>,
    ) -> Result<bool> {
        for (path, proof) in self.world.saved(self.given.reference.unwrap_or(self.prop), &codes[0]) {
            let name = display::filename(&path);
            let mut more = Ok(true);
            let mut ask = |evidence| {
                self.world.progress(&format!("Checking {name} with Lean…"));
                more = visit(evidence);
                Ok(matches!(more, Ok(true)))
            };
            let proof = Proof::Block(proof);
            let found = resolver::resolve(self.world, self.prop, &self.rule, codes, Some(&proof), tried, &mut ask);
            if !more? {
                return Ok(true);
            }
            if let Err(err) = found
                && !again
            {
                self.world.progress(&format!("Leaving out {name}. {err}"));
            }
        }
        Ok(false)
    }

    /// Whether one of the published proofs gave an answer, or the one that the user has chosen.
    fn published(
        &self,
        codes: &[Vec<u8>],
        tried: &mut Tried,
        visit: &mut dyn FnMut(Vec<Evidence>) -> Result<bool>,
    ) -> Result<bool> {
        let mut done = false;
        resolver::resolve(self.world, self.prop, &self.rule, codes, self.given.proof, tried, &mut |evidence| {
            self.world.progress("Checking the proof with Lean…");
            done = !visit(evidence)?;
            Ok(!done)
        })?;
        Ok(done)
    }

    /// Unverified evidence. Proofs in this directory come first, then published ones. Returns what could not be read.
    fn candidates(
        &self,
        codes: &[Vec<u8>],
        // Lean sees each proof once, however many searches there are.
        tried: &mut Tried,
        visit: &mut dyn FnMut(Vec<Evidence>) -> Result<bool>,
    ) -> Result<Unread> {
        // Another rule of this command can have needed them. Here all others come first again.
        library::ask_too(vec![]);
        let mut here = Tried::default();
        if self.given.proof.is_none() && self.saved(codes, false, &mut here, visit)? {
            return Ok(Unread::default());
        }
        match self.given.proof {
            Some(Proof::Block(_)) => {}
            Some(Proof::Cid(_)) => self.world.progress("Fetching this proof from IPFS…"),
            None => self.world.progress("Looking for a published proof…"),
        }
        // What this search asks. With the user's own choice or many publishers, that is not every remembered one.
        let asked = self.world.sources();
        let first = self.published(codes, tried, visit);
        if self.given.proof.is_some() {
            return first.map(|_| Unread::default());
        }
        // Whether the last search has met a proof that it could not use.
        let lacking = Cell::new(false);
        let mut again = || {
            // What an earlier search has missed does not count.
            let _ = (here.lacked(), tried.lacked());
            let done = self.saved(codes, true, &mut here, visit)?;
            let done = if done { Ok(true) } else { self.published(codes, tried, visit) };
            lacking.set(here.lacked() | tried.lacked());
            done
        };
        let (found, source) = match self.given.source {
            Some(source) => self.source(source, &asked, first, &mut again),
            None => (first, None),
        };
        let mut unread = Unread { source, more: String::new() };
        match found {
            Ok(true) => return Ok(Unread::default()),
            Err(err) if err.kind != Kind::Ipfs => return Err(err),
            _ => {}
        }
        // Nobody who is known has one, or a block of it is gone. Services that collect the proofs of everybody come last.
        let indexers = if self.world.asks_indexers() { self.given.notices.indexers() } else { vec![] };
        let asked = self.world.sources();
        library::ask_too(indexers);
        let more = self.world.sources();
        let (Ok(asked), Ok(more)) = (asked, more) else { return found.map(|_| unread) };
        let new: Vec<_> = more.into_iter().filter(|source| !asked.contains(source)).collect();
        if new.is_empty() {
            return found.map(|_| unread);
        }
        self.world.progress(&format!("Asking {} for its proofs…", new.join(", ")));
        library::ask_too(new.clone());
        let mut done = again();
        let mut missed = library::missed();
        // One without any answer is no place where a proof could have been.
        let answered: Vec<_> = new.into_iter().filter(|source| missed.get(source) != Some(&true)).collect();
        // An indexer also delivers what it lists. A block that was missing can come from one that was read after it.
        if !answered.is_empty() && lacking.get() {
            done = again();
            missed = library::missed();
        }
        for (indexer, all) in missed {
            unread.more += &format!(" The list of {indexer} could not be read{}.", if all { "" } else { " in full" });
        }
        library::ask_too(answered);
        let failed = |err: Error| Error::new(err.kind, format!("{err}{}", unread.more));
        match (done, found) {
            (Ok(true), _) => Ok(Unread::default()),
            (Err(err), _) if err.kind != Kind::Ipfs => Err(err),
            // What failed before has failed again.
            (_, Err(err)) => Err(failed(err)),
            (Err(err), Ok(_)) if unread.source.is_none() => Err(failed(err)),
            _ => Ok(unread),
        }
    }

    /// Search once more with what the source of a saved choice names now. This machine may never have read it, or the
    /// domain names another document by now. Only its proofs count. The rule stays the saved one. Returns what came of
    /// both searches, and the source if it could not be read.
    fn source(
        &self,
        source: &str,
        asked: &Result<Vec<String>>,
        first: Result<bool>,
        again: &mut dyn FnMut() -> Result<bool>,
    ) -> (Result<bool>, Option<String>) {
        // A list that cannot be read is no answer yet, if the source of this choice names another one.
        let failed = match (first, asked) {
            (Ok(false), _) => None,
            (Err(err), Ok(_)) if err.kind == Kind::Ipfs => Some(err),
            (first, _) => return (first, None),
        };
        let asked = asked.as_deref().unwrap_or_default();
        self.world.progress(&format!("Reading where {source} has its proofs…"));
        let read = catalog::indexes(self.world, source);
        let news = read.as_ref().is_ok_and(|named| named.iter().any(|index| !asked.contains(index)));
        match (failed, read) {
            (_, Ok(_)) if news => (again(), None),
            (Some(err), _) => (Err(err), None),
            (None, Ok(_)) => (Ok(false), None),
            (None, Err(_)) => (Ok(false), Some(source.into())),
        }
    }

    /// One outcome per snapshot. record receives what is known about the first one.
    fn verdicts(&self, snapshots: &[Snapshot], record: &mut Record) -> Result<Vec<Outcome>> {
        let world = self.world;
        let names = inputs::names(&self.rule)?;
        let observe = |snapshots: &[Snapshot]| resolver::observe(world, snapshots, &names, self.given.wallet);
        let mut renewed = vec![];
        let observed = match observe(snapshots) {
            // The service lost the block between two reads. One answer never has values of two blocks, so
            // everything is read again at the newest block, once.
            Err(err) if err.kind == Kind::Behind && !self.given.shared => {
                renewed = again(world, snapshots).ok_or(err)??;
                observe(&renewed)?
            }
            observed => observed?,
        };
        let snapshots = if renewed.is_empty() { snapshots } else { &renewed[..] };
        let first = &snapshots[0];
        let Observed { codes, addresses, rows } = observed;
        record.observed = Some(display::observations(world, first, &rows[0], &names));
        let provenance = world.provenance(first);
        let mut attempted = false;
        let mut uncovered = vec![false; rows.len()];
        let mut results: Vec<Option<Outcome>> = vec![None; rows.len()];
        let mut tried = Tried::default();
        let searched = self.candidates(&codes, &mut tried, &mut |evidence| {
            attempted = true;
            world.require()?;
            // Each target keeps the answer that it has. Another proof can still have one for the others.
            let open: Vec<usize> = (0..rows.len()).filter(|&at| results[at].is_none()).collect();
            let asked: Vec<_> = open.iter().map(|&at| rows[at].clone()).collect();
            let verdicts = world.verify(self.prop, &codes, &asked, &evidence)?;
            need!(verdicts.len() == asked.len(), "Expected one verdict per target");
            let mut cids: Vec<_> = evidence.iter().map(|part| cid(&part.proof, Codec::Raw)).collect();
            let proof = cids.pop().unwrap_or_default();
            let mut details = format!("{provenance} proof={proof} runtime_sha256={}", hex(&sha256(&codes[0])));
            if let Some(hash) = &first.block_hash {
                details += &format!(" block_hash={hash}");
            }
            for (&at, &verdict) in open.iter().zip(&verdicts) {
                uncovered[at] |= verdict == Verdict::Uncovered;
                if !matches!(verdict, Verdict::Pass | Verdict::Fail) {
                    continue;
                }
                let mut line = format!("{} {details}", word(verdict));
                if !cids.is_empty() {
                    line += &format!(" codes={} components={}", addresses[at].join(","), cids.join(","));
                }
                results[at] = Some((verdict, line));
                if at == 0 {
                    (record.verdict, record.proof) = (word(verdict).into(), Some(proof.clone()));
                    if !cids.is_empty() {
                        (record.components, record.codes) = (cids.clone(), addresses[0].clone());
                    }
                }
            }
            Ok(results.iter().any(Option::is_none))
        });
        let answered = results.iter().any(Option::is_some);
        let unread = match searched {
            Ok(unread) => unread,
            // What is known about other targets stays.
            Err(err) if answered => Unread { source: None, more: format!(" The search for another one failed. {err}") },
            Err(err) if uncovered[0] => {
                let text =
                    format!("The proof for this contract and rule {UNCOVERED} The search for another one failed.");
                return Err(Error::new(err.kind, format!("{text} {err}")));
            }
            Err(err) => return Err(err),
        };
        if answered {
            results = self.noticed(first, record, results)?;
        }
        let known = answered || uncovered.contains(&true);
        let left = tried.left();
        let mut lines = vec![];
        for (at, result) in results.into_iter().enumerate() {
            let outcome = match result {
                Some(outcome) => outcome,
                None => {
                    let reason = self.reason(record, attempted, known, uncovered[at], left.as_deref(), &unread)?;
                    let line = harmless(&format!("UNKNOWN {provenance} {reason}"));
                    if at == 0 {
                        (record.verdict, record.reason) = ("UNKNOWN".into(), Some(reason));
                    }
                    (Verdict::Unknown, line)
                }
            };
            lines.push(outcome);
        }
        Ok(lines)
    }

    /// Why there is no verdict. known: Lean accepted a proof, which says something about other values at least. left: why
    /// a listed proof could not be used.
    fn reason(
        &self,
        record: &Record,
        attempted: bool,
        known: bool,
        uncovered: bool,
        left: Option<&str>,
        unread: &Unread,
    ) -> Result<String> {
        let silent = "has no answer for these values.";
        if self.given.proof.is_some() {
            let refused = if known { silent } else { "is not valid for this contract and rule." };
            return Ok(format!("The supplied proof {}", if uncovered { UNCOVERED } else { refused }));
        }
        let (source, unread) = (&unread.source, unread.text());
        if known {
            let why = if uncovered { UNCOVERED } else { silent };
            return Ok(format!("The proof for this contract and rule {why}{unread}"));
        }
        if attempted {
            let refused = "No valid proof found for this contract and rule. Lean refused the ones that exist.";
            let left = left.map_or(String::new(), |why| format!(" Another one that is listed cannot be used. {why}"));
            return Ok(format!("{refused}{left}{unread}"));
        }
        if let Some(why) = left {
            let listed = "A proof is listed for this contract and rule, but it cannot be used.";
            return Ok(format!("{listed} {why}{unread}"));
        }
        let mut reason = if self.world.indexed()? {
            format!("No published proof found for this contract and rule.{unread}")
        } else if let Some(source) = self.given.publisher.filter(|_| source.is_none()) {
            // It was read, and it is all there was to ask.
            let source = if is_key(source) { "The document" } else { source };
            format!("{source} lists no proof for this contract and rule.{unread}")
        } else {
            // Nothing was looked up. That is not the same as nothing found, and the user can change it.
            let advice = " Name the rule as DOMAIN/NAME, or use --proof CID_OR_FILE.";
            let nowhere = "No proof can be found without a document that lists proofs, or a proof file.";
            format!("{nowhere}{}{unread}", if source.is_none() { advice } else { "" })
        };
        // Nobody should put work into a proof of a rule that is wrong.
        if let Some(notice) = self.given.notices.against(self.prop) {
            return Ok(format!("{reason} {notice}"));
        }
        if let Some(name) = self.given.reference.filter(|name| content::slug(name) || origin(name).is_some()) {
            let chain = record.target.is_empty() || record.target.starts_with("0x");
            let file = if chain { "FILE".into() } else { display::shell(&record.target) };
            reason += &format!(" To prove it yourself, run ethotype prove {name} {file}");
        }
        Ok(reason)
    }

    /// What the notices about this rule, its model and the checker leave of the verdicts of Lean: all of them as they
    /// are, or none. A notice never makes a verdict, and it is read after the proof was chosen and checked.
    fn noticed(
        &self,
        snapshot: &Snapshot,
        record: &mut Record,
        mut results: Vec<Option<Outcome>>,
    ) -> Result<Vec<Option<Outcome>>> {
        match self.given.notices.effect(self.prop, &self.rule, snapshot, &mut record.notices)? {
            Effect::Stands => {}
            Effect::Accepted(model) => {
                for (_, line) in results.iter_mut().flatten() {
                    line.push_str(&format!(" accepted_model={model}"));
                }
            }
            Effect::Withheld(reason) => {
                let line = harmless(&format!("UNKNOWN {} {reason}", self.world.provenance(snapshot)));
                if results[0].is_some() {
                    (record.verdict, record.reason, record.proof) = ("UNKNOWN".into(), Some(reason), None);
                    (record.components, record.codes) = (vec![], vec![]);
                }
                results.iter_mut().flatten().for_each(|outcome| *outcome = (Verdict::Unknown, line.clone()));
            }
        }
        Ok(results)
    }

    /// quiet leaves the words of the catalog to the caller.
    fn verdict(&self, snapshot: &Snapshot, record: &mut Record, quiet: bool) -> Result<Outcome> {
        let about = library::about(self.prop).filter(|_| !quiet);
        if let Some((source, note)) = &about
            && let Some(summary) = note.get("summary")
        {
            self.world.progress(&format!("{}  ({source})", quoted(summary)));
        }
        let outcome = self.verdicts(std::slice::from_ref(snapshot), record)?.swap_remove(0);
        let fail = about.as_ref().and_then(|(_, note)| note.get("fail"));
        if let Some(text) = fail.filter(|_| outcome.0 == Verdict::Fail) {
            self.world.progress(&quoted(text));
        }
        Ok(outcome)
    }
}

/// The same contracts at the block that is newest now. None for a contract that is not on a chain.
fn again(world: &dyn World, snapshots: &[Snapshot]) -> Option<Result<Vec<Snapshot>>> {
    let targets = snapshots.iter().map(|snapshot| snapshot.address.clone().map(Target::Address));
    let targets = targets.collect::<Option<Vec<_>>>()?;
    let (first, others) = targets.split_first()?;
    Some(world.subject(first).and_then(|first| together(world, first, others)))
}

/// The contracts of a batch, all at the block of the first one.
fn together(world: &dyn World, first: Snapshot, others: &[Target]) -> Result<Vec<Snapshot>> {
    let mut found = vec![first];
    for target in others {
        found.push(world.at(&found[0], &shown(target))?);
    }
    Ok(found)
}

/// Check one rule for one target.
fn check(
    world: &dyn World,
    prop: &str,
    local: Option<Rule>,
    target: &Target,
    given: Given,
    machine: bool,
) -> Result<i32> {
    let people = world.terminal() && !machine;
    let mut record = Record { property: prop.into(), target: shown(target), ..Record::default() };
    if matches!(target, Target::Address(_)) {
        world.progress("Reading the contract from Ethereum…");
    }
    let outcome = world.subject(target).and_then(|snapshot| {
        let question = Question::new(world, prop, local, given)?;
        question.exact()?;
        question.verdict(&snapshot, &mut record, people)
    });
    let (verdict, line) = match outcome {
        Err(err) if machine => {
            (record.verdict, record.reason) = ("UNKNOWN".into(), Some(err.text));
            (Verdict::Unknown, String::new())
        }
        other => other?,
    };
    world.print(&if machine {
        record.json()
    } else if people {
        record.answer(given.reference.unwrap_or(prop), library::about(prop).as_ref())
    } else {
        line
    })?;
    Ok(status([verdict]))
}

/// Check one rule for several deployments of the same code.
fn check_batch(world: &dyn World, prop: &str, local: Option<Rule>, targets: &[Target], given: Given) -> Result<i32> {
    need!(targets.len() <= limits::ROWS, "A batch accepts at most {} addresses", limits::ROWS);
    let mut question = Question::new(world, prop, local, Given { reference: None, ..given })?;
    question.exact()?;
    let first = world.subject(&targets[0])?;
    let snapshots = match together(world, first, &targets[1..]) {
        // The service lost the block between two addresses. This is the one new start of a batch, so the block
        // that is newest now stays.
        Err(err) if err.kind == Kind::Behind => {
            question.given.shared = true;
            together(world, world.subject(&targets[0])?, &targets[1..])?
        }
        found => found?,
    };
    let outcomes = question.verdicts(&snapshots, &mut Record::default())?;
    for (target, (_, line)) in targets.iter().zip(&outcomes) {
        world.print(&format!("{} {line}", shown(target)))?;
    }
    Ok(status(outcomes.into_iter().map(|(verdict, _)| verdict)))
}

/// Check every rule of a domain or a document, or of this directory without a source.
fn check_all(
    world: &dyn World,
    source: Option<&str>,
    target: &Target,
    wallet: &Wallet,
    accepted: Vec<String>,
) -> Result<i32> {
    let mut terms = if source.is_none() { local_terms(world, true)? } else { None };
    let entries = match &terms {
        Some(terms) => world.described(terms)?.entries,
        None => catalog::load(world, source, false)?.entries,
    };
    let sources = if source.is_none() { saved_sources(world)? } else { BTreeMap::new() };
    // The document of these rules can have notices, and so can each one that a choice was saved from.
    let asked: Vec<&str> = source.into_iter().chain(sources.values().map(String::as_str)).collect();
    let watch = Watch::start(world, &asked, accepted)?;
    let snapshot = world.subject(target)?;
    // A rule has one answer, also under several names. The notices of each source that it was saved from count.
    let mut named: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (label, prop) in &entries {
        named.entry(prop).or_default().extend(sources.get(label).map(String::as_str).or(source));
    }
    let mut used = BTreeSet::new();
    let mut results: BTreeMap<&str, Outcome> = BTreeMap::new();
    for (label, prop) in &entries {
        if !results.contains_key(prop.as_str()) {
            let reference = source.map_or(label.clone(), |source| format!("{source}/{label}"));
            let mut ask = || {
                let local = terms.as_mut().and_then(|terms| terms.remove(label));
                let saved = sources.get(label).map(String::as_str);
                let notices = watch.scope(&named[prop.as_str()]);
                let (reference, publisher) = (Some(&*reference), saved.or(source));
                let given = Given { reference, source: saved, publisher, wallet, proof: None, shared: true, notices };
                let question = Question::new(world, prop, local, given)?;
                used.extend(question.labels()?);
                question.verdict(&snapshot, &mut Record::default(), false)
            };
            let outcome = ask().unwrap_or_else(|err| {
                (Verdict::Unknown, harmless(&format!("UNKNOWN {} {err}", world.provenance(&snapshot))))
            });
            results.insert(prop, outcome);
        }
        world.print(&format!("{label} {} property={prop}", results[prop.as_str()].1))?;
    }
    need!(wallet.keys().all(|name| used.contains(name)), "Unused wallet input in a check of all rules");
    Ok(status(results.into_values().map(|(verdict, _)| verdict)))
}

/// The rules of this directory, from a saved copy or an author project.
fn local_terms(world: &dyn World, build: bool) -> Result<Option<Terms>> {
    if let Some(saved) = bundle::read(world.folder())? {
        library::remember_copy(world.folder())?;
        return Ok(Some(saved));
    }
    if world.authored()? { world.terms(build).map(Some) } else { Ok(None) }
}

/// Say what the publisher of a rule says against it, as far as this command has read that. Nothing is refused for it.
fn remark(world: &dyn World, source: Option<&str>, label: &str, key: &str) {
    if let Some((source, text)) = source.and_then(|source| Some((source, notices::remarks(source).remove(key)?))) {
        world.progress(&format!("Notice about {source}/{label}: {text}"));
    }
}

/// Print the names of these rules, and what their publisher says against one of them.
fn print_rules(world: &dyn World, rules: &Catalog, source: Option<&str>) -> Result {
    let remarks = source.map(notices::remarks).unwrap_or_default();
    world.print(&display::listing(rules, source, world.terminal(), &remarks))?;
    if !world.terminal() {
        for (label, text) in rules.entries.iter().filter_map(|(label, key)| Some((label, remarks.get(key)?))) {
            world.progress(&format!("Notice about {}/{label}: {text}", source.unwrap_or_default()));
        }
    }
    Ok(())
}

fn listing(world: &dyn World, source: Option<&str>) -> Result<Catalog> {
    if source.is_none()
        && let Some(terms) = local_terms(world, false)?
    {
        return world.described(&terms);
    }
    catalog::load(world, source, true)
}

/// The domain or the document that a rule is read through, whose notices count for it. None for the CID of a rule and for a
/// name of this directory.
fn origin(reference: &str) -> Option<&str> {
    let (source, _) = reference.split_once('/')?;
    Some(source).filter(|source| is_key(source) || domains::name(source).is_ok())
}

/// What somebody has to know who saves a rule from a document that is named by its CID.
fn fixed(world: &dyn World, source: Option<&str>) {
    if source.is_some_and(is_key) {
        world.progress(
            "Later notices of its publisher do not reach a rule that was saved from a fixed document. If there is a \
             domain, use DOMAIN/NAME.",
        );
    }
}

/// Whether this can only be the name of a rule in ethotype.toml.
fn local_name(reference: &str) -> bool {
    content::slug(reference) && !is_key(reference)
}

/// The published rule with this name in ethotype.toml, also beside rules of the project's own. Nothing has to be compiled
/// for it.
fn chosen(world: &dyn World, reference: &str) -> Result<Option<String>> {
    let file = world.folder().join(catalog::FILE);
    let here = local_name(reference) && file.exists() && !bundle::saved(world.folder())?;
    if here { catalog::chosen(&file, reference) } else { Ok(None) }
}

/// A property CID, and the rule itself if this directory has it. Compiles the author's own rules if needed.
fn resolve(world: &dyn World, reference: &str, browse: bool) -> Result<(String, Option<Rule>)> {
    if let Some(key) = chosen(world, reference)? {
        // A terminal shows the CID with the result.
        if !browse && !world.terminal() {
            world.progress(&format!("property {reference} {key}"));
        }
        return Ok((key, None));
    }
    if local_name(reference)
        && let Some(mut terms) = local_terms(world, true)?
    {
        let Some(rule) = terms.remove(reference) else {
            let hint = suggestion(reference, terms.keys().map(String::as_str));
            return Err(invalid!("No property named {reference} in ethotype.toml.{hint} Try ethotype list"));
        };
        return Ok((identity::property_id(&rule)?, Some(rule)));
    }
    need!(
        !publisher::is_publisher(world, reference),
        "Choose a property from ethotype list {reference}, then use {reference}/NAME"
    );
    Ok((catalog::lookup(world, reference, browse)?, None))
}

/// The rule that somebody wants to prove in this directory: one that ethotype.toml names, or a published one.
fn choice(world: &dyn World, reference: &str) -> Result<Choice> {
    let file = world.folder().join(catalog::FILE);
    if local_name(reference) && file.exists() && !bundle::saved(world.folder())? {
        let rules = catalog::table(&catalog::read_text(&file)?)?;
        let hint = suggestion(reference, rules.keys().map(String::as_str));
        need!(rules.contains_key(reference), "No property named {reference} in ethotype.toml.{hint} Try ethotype list");
        return Ok(Choice::Own(reference.into()));
    }
    let (key, local) = resolve(world, reference, false)?;
    let name = reference.split_once('/').map_or(reference, |(_, name)| name);
    remark(world, origin(reference), name, &key);
    let rule = read_rule(world, &key, local)?;
    let label = if local_name(name) { name.into() } else { format!("rule-{}", &key[key.len() - 8..]) };
    let source = origin(reference).map(String::from);
    Ok(Choice::Published { names: names(world, &key), rule, label, source })
}

/// The domains and documents that the choices in ethotype.toml were saved from, by their names. ethotype add, init and prove
/// write them. Their notices count, so a file that cannot be read is an error and never no source.
fn saved_sources(world: &dyn World) -> Result<BTreeMap<String, String>> {
    let file = world.folder().join(catalog::FILE);
    if sys::present(&file) { catalog::sources(&file) } else { Ok(BTreeMap::new()) }
}

/// Where the rule with this name in ethotype.toml was saved from. None for every other way to name a rule.
fn saved_source(world: &dyn World, reference: &str) -> Result<Option<String>> {
    Ok(if local_name(reference) { saved_sources(world)?.remove(reference) } else { None })
}

fn read_rule(world: &dyn World, key: &str, local: Option<Rule>) -> Result<Rule> {
    if let Some(rule) = local {
        return Ok(rule);
    }
    need!(valid(key, Codec::Dag), "Expected a property CID. ethotype list DOMAIN shows them");
    world.rule(key)
}

fn publish_rules(world: &dyn World, rules: &BTreeMap<String, Rule>) -> Result {
    // Check every expression and its CID before pinning any block.
    let (mut blocks, mut required) = (vec![], vec![]);
    for (key, rule) in rules {
        let block = identity::predicate(rule)?;
        need!(cid(&block, Codec::Dag) == *key, "Rule differs from the list");
        world.inspect(rule, None)?;
        blocks.push((rule, block));
        required.push(&**rule.model());
    }
    property_dag::publish_models(&|data, codec| world.put(data, codec), &required)?;
    for (rule, block) in blocks {
        world.put(rule, Codec::Raw)?;
        world.put(&block, Codec::Dag)?;
    }
    Ok(())
}

/// The document that a publish command sends after everything else, and the domain that is to name it.
struct Plan<'a> {
    domain: Option<&'a str>,
    /// The CID that the domain names now.
    present: Option<String>,
    /// Whether nothing but the word of the user says that the domain has no record.
    trusted: bool,
    /// The document that the new one starts from.
    base: Option<String>,
    whole: Whole,
    /// Warnings about models that nobody places on a chain. They are read before the first block goes.
    undescribed: Vec<String>,
}

/// Where a new document starts. What this computer has published for the domain and the domain does not name yet comes
/// first, so that two publications in a row need one record.
fn start(world: &dyn World, domain: &str, present: Option<&str>) -> Option<String> {
    let known = world.pending().and_then(|folder| pending::load(&folder, domain));
    let Some(known) = known.filter(|known| known.last() != present) else { return present.map(String::from) };
    let document = known.last().map(String::from)?;
    if known.leads_from(present) {
        // There is nothing to start from if the record names no document.
        let named = present.filter(|key| valid(key, Codec::Dag)).unwrap_or("none");
        world.progress(&format!(
            "Starting from {document}, which you have published for {domain} from this computer. The domain does not name it \
             yet. To start from what it names, add --on {named}"
        ));
        return Some(document);
    }
    let named = present.unwrap_or("none");
    world.progress(&format!(
        "WARNING {domain} names {named}, and that is not what you have published for it from this computer last. What only \
         {document} has is not in the new document. To start from that one, add --on {document}"
    ));
    present.map(String::from)
}

/// Read what a domain publishes now, and put what this command publishes into it. All of this comes before the first
/// block is sent. A document without the replacements that the domain has now would let verdicts count that they
/// withhold. So without the present one there is no new one.
fn plan<'a>(world: &dyn World, args: &'a Args, part: &Part) -> Result<Plan<'a>> {
    let first = args.has("--first");
    let on = args.get("--on").map(|key| Some(key.to_string()).filter(|key| key != "none"));
    need!(on.iter().flatten().all(|key| valid(key, Codec::Dag)), "Expected the CID of a document, or none, after --on");
    let get = |key: &str, limit: usize| world.get(key, limit);
    let read = |key: &String| publisher::load(world, key, false).map(|found| found.document);
    let make = |old: Option<Document>| publication::make(old.unwrap_or_default(), part, &get);
    let Some(domain) = args.get("--domain") else {
        let base = on.flatten();
        let whole = make(base.as_ref().map(read).transpose()?)?;
        let undescribed = undescribed(world, &whole.document)?;
        return Ok(Plan { domain: None, present: None, trusted: false, base, whole, undescribed });
    };
    domains::name(domain)?;
    world.progress(&format!("Reading what {domain} publishes now…"));
    let unread = |err: Error| {
        invalid!(
            "Nothing was published, because what {domain} publishes now could not be read, and a new document could drop \
             its warnings. {err}"
        )
    };
    let is_document = |key: &str| publisher::named(&get, key).map(|block| block.is_some()).map_err(unread);
    let (present, trusted) = match world.present(domain).map_err(unread)? {
        Named::Link(key) => {
            need!(
                !first || !is_document(&key)?,
                "Nothing was published. {domain} has a document already, {key}, so leave out --first"
            );
            (Some(key), false)
        }
        Named::Nothing { proved: true } => (None, false),
        Named::Nothing { proved: false } if first => (None, true),
        Named::Nothing { proved: false } => {
            return Err(invalid!(
                "Nothing was published. No record was found for {domain}, and nothing proves that there is none. Only if \
                 the settings of {domain} show no record _dnslink.{}, publish its first document with {} --first",
                domains::name(domain)?,
                args.line()
            ));
        }
    };
    let mut base = match on {
        Some(on) => on,
        None => start(world, domain, present.as_deref()),
    };
    if let Some(key) = base.as_ref().filter(|_| base == present)
        && !is_document(key)?
    {
        need!(
            first,
            "Nothing was published. {domain} names no document that this version can read. Begin with --first, and the \
             new document has only what this command publishes"
        );
        base = None;
    }
    let from = |key: &String| {
        read(key).map_err(|err| {
            // The block is there, so another try will not help: it is damaged, or another version has written it.
            let hopeless = is_document(key).unwrap_or(false);
            let anew = if hopeless { ". To give up all that it says and begin anew, add --on none" } else { "" };
            unread(Error::new(err.kind, format!("{err}{anew}")))
        })
    };
    let whole = make(base.as_ref().map(from).transpose()?)?;
    let undescribed = undescribed(world, &whole.document)?;
    Ok(Plan { domain: Some(domain), present, trusted, base, whole, undescribed })
}

impl Plan<'_> {
    /// Send the document, and say which record names it.
    fn finish(self, world: &dyn World) -> Result<String> {
        for page in &self.whole.pages {
            publish(world, "page of older proofs", &page.raw()?)?;
        }
        let key = publish(world, "document", &self.whole.raw()?)?;
        match &self.base {
            Some(base) if *base == key => {}
            Some(base) => world.progress(&format!("Compared with {base}:")),
            None => world.progress("A new document:"),
        }
        self.whole.said.iter().for_each(|line| world.progress(&format!("  {line}")));
        self.undescribed.iter().for_each(|line| world.progress(line));
        let Some(domain) = self.domain else {
            world.progress(
                "It has only what this command publishes. With --domain DOMAIN it keeps the rest of a domain.",
            );
            return Ok(key);
        };
        if let Some(folder) = world.pending() {
            pending::add(&folder, domain, self.present.as_deref(), self.base.as_deref(), &key);
        }
        let present = self.present.as_deref();
        if present == Some(&key) {
            world.progress(&format!("{domain} names this document already, so there is no record to change."));
            return Ok(key);
        }
        world.progress(match present {
            Some(_) => "Put this record in place of the present one:",
            None if self.trusted => {
                "Add this record. If there is one with this name already, do not replace it, because its warnings would \
                 be lost. Publish again without --first then:"
            }
            None => "Add this record:",
        });
        world.progress(&domains::record(domain, &key)?);
        // A text record of ENS is there as soon as its transaction is.
        if !domain.ends_with(".eth") {
            world.progress("DNS can take a while to show it.");
        }
        if self.trusted {
            world.progress(&format!(
                "ethotype check reads only signed records, so the zone of {domain} needs DNSSEC. Without it nobody can \
                 check with this domain."
            ));
        }
        Ok(key)
    }
}

/// A warning for each model that no list places on a chain. A check of an address has no verdict on such a model.
fn undescribed(world: &dyn World, document: &Document) -> Result<Vec<String>> {
    let mut models = BTreeMap::<&str, Vec<&str>>::new();
    for rule in &document.rules {
        let placed = document.places.iter().any(|place| place.model.as_ref() == Some(&rule.model));
        // One without definitions of its own says nothing about a chain.
        let whole =
            || property_dag::model(&world.get(&rule.model, limits::BLOCK).ok()?).ok()?.map(|parts| !parts.is_empty());
        if !placed && whole() == Some(true) {
            models.entry(&rule.model).or_default().push(&rule.name);
        }
    }
    if models.is_empty() {
        return Ok(vec![]);
    }
    let watch = Watch::start(world, &[], vec![])?;
    let notices = watch.scope(&[]);
    let models = models.into_iter().filter(|(model, _)| notices.is_placed(model) == Some(false));
    let line = |(model, rules): (&str, Vec<&str>)| {
        format!(
            "WARNING nobody says which chain the model {model} describes, so a check of an address answers UNKNOWN for \
             {}. Say it with [[places]], see ethotype help publish.",
            rules.join(", ")
        )
    };
    Ok(models.map(line).collect())
}

/// The proofs of others that a file lists, and all blocks that go along with them. With `code`, that includes the code of
/// a contract if the node has it. Its CID follows from the hash that each proof names.
fn adopted(world: &dyn World, keys: &[String], code: bool) -> Result<(Vec<document::Proof>, Vec<String>)> {
    let (mut rows, mut blocks) = (vec![], vec![]);
    let get = |key: &str, limit: usize| world.get(key, limit);
    for key in keys {
        let mut row = document::Proof::of(&world.get(key, limits::BLOCK)?)?;
        row.code = content::cid_of(&row.contract).filter(|key| code && world.holds(key));
        // Whoever keeps the document keeps the question of each proof too.
        for below in [Some(&row.rule), row.library.as_ref()].into_iter().flatten() {
            property_dag::blocks(&get, below, &mut blocks)?;
        }
        for key in row.code.iter().chain([key]) {
            if !blocks.contains(key) {
                blocks.push(key.clone());
            }
        }
        rows.push(row);
    }
    Ok((rows, blocks))
}

/// A row about something that nobody has published would be about nothing, and nobody would see the mistake.
fn known(world: &dyn World, part: &Part) -> Result {
    let get = |key: &str, limit: usize| world.get(key, limit);
    let places = part.places.iter().flatten().filter_map(|place| place.model.as_ref());
    for model in places.chain(part.models.iter().flatten().map(|row| &row.model)) {
        need!(
            property_dag::is_model(&get, model)?,
            "{model} is not the CID of a published model. ethotype show prints it as Definitions"
        );
    }
    for by in part.replaced.iter().filter_map(|row| row.by.as_ref()) {
        let block = world.get(by, limits::BLOCK)?;
        need!(
            property_dag::links(&block).is_ok() || property_dag::is_model(&get, by)?,
            "{by} is neither a published rule nor a published model"
        );
    }
    Ok(())
}

fn send(world: &dyn World, keys: impl IntoIterator<Item = String>) -> Result {
    for key in keys {
        let codec = if valid(&key, Codec::Dag) { Codec::Dag } else { Codec::Raw };
        world.put(&world.get(&key, limits::BLOCK)?, codec)?;
    }
    Ok(())
}

/// Send all blocks of the last build. Nothing is compiled, and everything is there and checked before the first one goes.
fn publish_project(world: &dyn World, args: &Args) -> Result<String> {
    need!(
        world.authored()?,
        "No rule and no proof of your own here. To publish a list of published rules, use ethotype publish catalog"
    );
    let parcel = world.parcel()?;
    let built = &parcel.document;
    need!(
        args.get("--expect").is_none_or(|expected| built == expected),
        "The last build has the document {built}, which is another one than --expect says"
    );
    let mut part = parcel.part.clone();
    if args.has("--without-code") {
        part.proofs.iter_mut().for_each(|proof| proof.code = None);
    }
    let (rows, more) = adopted(world, &parcel.others, !args.has("--without-code"))?;
    part.proofs.extend(rows);
    known(world, &part)?;
    let plan = plan(world, args, &part)?;
    if !parcel.foreign.is_empty() {
        world.progress(&format!("From others, by CID, and sent along: {}.", parcel.foreign.join(", ")));
    }
    let codes = if args.has("--without-code") { &[][..] } else { &parcel.codes[..] };
    let keys: BTreeSet<_> = codes.iter().map(|code| &code.key).collect();
    let with = match codes.len() {
        0 => String::new(),
        1 => "the code of 1 contract, ".into(),
        count => format!("the code of {count} contracts, "),
    };
    let blocks: Vec<_> = parcel.blocks.iter().chain(more.iter().filter(|key| !parcel.blocks.contains(key))).collect();
    world.progress(&format!("Publishing {with}{}, {} blocks…", parcel.summary, keys.len() + blocks.len()));
    for Code { contract, key, size } in codes {
        world.progress(&format!("Code of {contract}, {size} bytes: {key}"));
    }
    if args.has("--without-code") && parcel.evidence {
        // Lean needs the code to say anything about it, and nobody can tell how much of it a term gives away.
        world.progress(
            "The code of your contracts is left out as such. The libraries and proofs that go along can contain it all \
             the same, in whole or in part. Nothing that is published can be taken back.",
        );
    }
    send(world, keys.into_iter().chain(blocks).cloned())?;
    plan.finish(world)
}

/// The domains that the rules of these proofs were saved from. An indexer that does not know a rule yet can look there.
fn origins(world: &dyn World, proofs: &[document::Proof]) -> Result<Vec<String>> {
    const MOST: usize = 8;
    let file = world.folder().join(catalog::FILE);
    if !sys::present(&file) {
        return Ok(vec![]);
    }
    let (entries, sources) = catalog::saved(&file)?;
    let proved = |label: &String| proofs.iter().any(|proof| entries.get(label) == Some(&proof.rule));
    let names = sources.into_iter().filter(|(label, source)| !is_key(source) && proved(label));
    let names: BTreeSet<String> = names.map(|(_, source)| source).collect();
    Ok(names.into_iter().take(MOST).collect())
}

/// Hand the proofs of the last build to an indexer. That needs neither a domain nor an IPFS node.
fn hand_over(world: &dyn World, args: &Args, address: &str) -> Result<String> {
    need!(world.authored()?, "No proof of your own here");
    let parcel = world.parcel()?;
    need!(!parcel.part.proofs.is_empty(), "The last build has no proof. Whoever has only rules needs a domain");
    let mut proofs = parcel.part.proofs;
    if args.has("--without-code") {
        proofs.iter_mut().for_each(|proof| proof.code = None);
    }
    let (document, left) = publication::loose(&proofs, &|key, limit| world.get(key, limit))?;
    let raw = document.raw()?;
    let key = cid(&raw, Codec::Dag);
    let count = |count: usize| if count == 1 { "1 proof".into() } else { format!("{count} proofs") };
    let names = origins(world, &document.proofs)?;
    let from = if names.is_empty() { String::new() } else { format!(" The rules are from {}.", names.join(", ")) };
    world.progress(&format!("Sending {} to {address}, {} bytes…{from}", count(document.proofs.len()), raw.len()));
    // A library that somebody else has made came from IPFS, and a check finds it there as this project did.
    let mut theirs = vec![];
    if let Some(library) = parcel.library.as_ref().filter(|_| !left.is_empty()) {
        property_dag::blocks(&|key, limit| world.get(key, limit), library, &mut theirs)?;
    }
    let (theirs, own): (Vec<String>, Vec<String>) = left.into_iter().partition(|key| theirs.contains(key));
    if let (Some(library), false) = (&parcel.library, theirs.is_empty()) {
        let (blocks, them) =
            if theirs.len() == 1 { ("1 block".into(), "it") } else { (format!("{} blocks", theirs.len()), "them") };
        world.progress(&format!(
            "There is no room for {blocks} of the library {library}, which somebody else has made. A check gets {them} \
             from IPFS."
        ));
    }
    if !own.is_empty() {
        world.progress(&format!(
            "WARNING there is no room for {}, so somebody has to keep that online on IPFS, or nobody can check the \
             proofs.",
            own.join(", ")
        ));
    }
    let failed = |err: Error| {
        Error::new(err.kind, format!("{address} has not answered like an indexer of proofs. {}", err.text))
    };
    let answer = world.hand_over(address, &names, &raw).map_err(failed)?;
    let answer = json::parse(&answer).map_err(|_| invalid!("{address} is no indexer of proofs"))?;
    if let Some(why) = answer["error"].as_str() {
        return Err(invalid!("{address} did not take the proofs. {}", http::escaped(why, 300)));
    }
    need!(answer["document"] == *key, "{address} is no indexer of proofs");
    let taken: Vec<_> = answer["proofs"].as_array().into_iter().flatten().filter_map(|proof| proof.as_str()).collect();
    for proof in &document.proofs {
        let line = if taken.contains(&&*proof.proof) { "Listed" } else { "Not listed" };
        world.progress(&format!("{line}: {}", proof.proof));
    }
    need!(!taken.is_empty(), "{address} did not take the proofs");
    Ok(key)
}

/// Send what a file lists: rules and proofs that others have published, what is replaced, and what describes a chain.
fn publish_file(world: &dyn World, args: &Args) -> Result<String> {
    let file = world.folder().join(path(args.get("FILE").unwrap_or(catalog::FILE)));
    let (source, said) = catalog::whole(&file)?;
    let mut rules = BTreeMap::new();
    for key in source.iter().flat_map(|source| source.entries.values()).collect::<BTreeSet<_>>() {
        rules.insert(key.clone(), world.rule(key)?);
    }
    let rows = |source: &Catalog| {
        publication::rules(source, &|label| Ok(identity::model_cid(rules[&source.entries[label]].model())))
    };
    let (proofs, blocks) = adopted(world, &said.proofs, true)?;
    let part = Part {
        whole: true,
        rules: source.as_ref().map(rows).transpose()?,
        replaced: said.replaced,
        withdrawn: said.withdrawn,
        places: said.places,
        models: catalog::models(said.models, None)?,
        proofs,
        indexers: said.indexers,
    };
    known(world, &part)?;
    let plan = plan(world, args, &part)?;
    if let Some(source) = &source {
        publish_catalog(world, source, &rules)?;
    }
    send(world, blocks)?;
    plan.finish(world)
}

/// Send a list of rules that others have published, with everything that they need.
fn publish_catalog(world: &dyn World, source: &Catalog, rules: &BTreeMap<String, Rule>) -> Result {
    let keys: BTreeSet<_> = source.entries.values().collect();
    need!(keys.into_iter().eq(rules.keys()), "Missing or unexpected catalog entries");
    let mut names = vec![];
    for (label, key) in &source.names {
        let found = world.get(key, limits::NAMES)?;
        if let Err(why) = world.named(&rules[&source.entries[label]], &found)? {
            return Err(invalid!("The names for {label} do not fit it: {why}. Remove them from the file"));
        }
        names.push(found);
    }
    publish_rules(world, rules)?;
    names.iter().try_for_each(|names| world.put(names, Codec::Raw).map(drop))
}

/// The names that a publisher has for the definitions of this rule. Nothing depends on them, so it is no error if
/// they are gone.
fn names(world: &dyn World, key: &str) -> Option<Vec<u8>> {
    let names = world.names(key)?;
    let found = world.get(&names, limits::NAMES);
    found.map_err(|err| world.progress(&format!("The names for this rule are left out. {err}"))).ok()
}

/// The rule or one of its definitions as Lean prints it.
fn render(world: &dyn World, key: &str, rule: &Rule, definition: Option<&str>) -> Result<String> {
    world.require()?;
    let names = if definition.is_none() { names(world, key) } else { None };
    world.progress("Checking the rule with Lean…");
    let named = match names.map(|names| world.named(rule, &names)).transpose()? {
        Some(Err(why)) => {
            world.progress(&format!("The publisher's names for this rule are left out. They do not fit it: {why}."));
            None
        }
        Some(Ok(text)) => Some(text),
        None => None,
    };
    // The author chooses the names in a rule, even PASS.
    let text = quoted(&named.map_or_else(|| world.inspect(rule, definition), Ok)?);
    let model = identity::model_cid(rule.model());
    let called = display::model(rule.model().parts().is_empty(), library::model(key, &model).as_ref());
    Ok(format!("{text}\n\nProperty     {key}\nDefinitions  {model}{called}"))
}

fn show(world: &dyn World, reference: &str, definition: Option<&str>) -> Result {
    if definition.is_none() && publisher::is_publisher(world, reference) {
        print_rules(world, &listing(world, Some(reference))?, Some(reference))?;
        world.progress(&format!("Read one of these rules with ethotype show {reference}/NAME."));
        return Ok(());
    }
    let (key, local) = resolve(world, reference, true)?;
    let saved = saved_source(world, reference)?;
    let from: Vec<_> = saved.as_deref().or_else(|| origin(reference)).into_iter().collect();
    let rule = read_rule(world, &key, local)?;
    // The lists are read while Lean prints the rule.
    let watch = Watch::start(world, &from, vec![])?;
    world.print(&display::overview(&rule, reference, library::about(&key).as_ref())?)?;
    world.print(&format!("\n{}", render(world, &key, &rule, definition)?))?;
    // What the publishers say about this rule, its model and the checker. Nobody verifies it.
    watch.scope(&from).lines(&key, &rule)?.iter().try_for_each(|line| world.print(line))
}

fn fetch(world: &dyn World, args: &Args) -> Result {
    let reference = args.need("PROPERTY")?;
    let export = ["--raw", "--predicate", "--definitions"].iter().any(|kind| args.has(kind));
    if !export && !valid(reference, Codec::Raw) {
        return fetch_copy(world, args, reference);
    }
    need!(!args.has("--out"), "--out names a property directory. Redirect block output with > FILE");
    let block = valid(reference, Codec::Raw);
    let (key, local) = if block { (reference.into(), None) } else { resolve(world, reference, true)? };
    remark(world, origin(reference), reference.rsplit('/').next().unwrap_or_default(), &key);
    let get = |key: &str, limit: usize| world.get(key, limit);
    let (data, file) = if args.has("--predicate") {
        (read_rule(world, &key, local)?.to_vec(), "predicate.expr")
    } else if args.has("--definitions") {
        (read_rule(world, &key, local)?.model().unpack()?, "definitions.ndjson")
    } else {
        let data = local.map_or_else(|| get(&key, limits::BLOCK), |rule| identity::predicate(&rule))?;
        (data, if valid(&key, Codec::Dag) { "property.cbor" } else { "block.bin" })
    };
    if !world.terminal() {
        return world.write(&data);
    }
    world.print(&format!(
        "Read {} bytes for {key}. No file saved.\nTo save the bytes, append > {file} to the command.",
        data.len()
    ))
}

/// Save a rule in a new directory.
fn fetch_copy(world: &dyn World, args: &Args, reference: &str) -> Result {
    let short = reference.rsplit('/').next().unwrap_or_default();
    let name = if is_key(reference) { "property" } else { short };
    let out = world.folder().join(path(args.get("--out").unwrap_or(short)));
    validate_name(name)?;
    need!(!sys::present(&out), "Refusing to overwrite {}. Choose a new directory with --out DIR", out.display());
    let (key, local) = resolve(world, reference, false)?;
    remark(world, origin(reference), short, &key);
    let rule = read_rule(world, &key, local)?;
    let overview = display::overview(&rule, name, library::about(&key).as_ref())?;
    let text = format!("{overview}\n\n{}", render(world, &key, &rule, None)?);
    bundle::save(&out, name, &key, &rule, &text)?;
    library::remember_copy(&out)?;
    let absolute = fs::canonicalize(&out).map_err(|err| Error::file(&out, err))?;
    world.print(&format!(
        "Saved {key} in {}\nRead {} or run ethotype show {name} inside the directory.",
        absolute.display(),
        out.join("statement.txt").display()
    ))
}

/// Save a choice from a domain or a document in ethotype.toml, or adopt its new version.
fn track(world: &dyn World, reference: &str, update: bool, expected: Option<&str>) -> Result {
    let source = origin(reference).ok_or_else(|| invalid!("Expected DOMAIN/NAME or CID/NAME"))?;
    let label = &reference[source.len() + 1..];
    validate_name(label)?;
    let file = world.folder().join(catalog::FILE);
    need!(!bundle::saved(world.folder())?, "Use a separate directory for saved choices");
    if update {
        need!(!is_key(source), "A document with a CID never changes. Update works for DOMAIN/NAME");
        need!(
            saved_source(world, label)?.is_some_and(|known| known == source),
            "No tracked property {reference}. Run ethotype add {reference} first"
        );
    } else {
        let taken = file.exists() && catalog::table(&catalog::read_text(&file)?)?.contains_key(label);
        need!(!taken, "{label} already exists in ethotype.toml. Try ethotype outdated");
    }
    let (key, names) = catalog::find(world, reference, false)?;
    remark(world, Some(source), label, &key);
    need!(expected.is_none_or(|expected| key == expected), "The published property differs from the reviewed CID");
    let rule = read_rule(world, &key, None)?;
    world.progress("Checking the property in Lean before saving…");
    world.inspect(&rule, None)?;
    catalog::edit(&file, source, label, &key, names.as_deref(), update)?;
    let absolute = std::path::absolute(&file)?;
    world.progress(&format!("Saved {label} at this version in {}. Only the reference was saved.", absolute.display()));
    fixed(world, Some(source));
    world.print(&format!("{label} {key}"))
}

fn outdated(world: &dyn World) -> Result {
    let (entries, sources) = catalog::saved(&world.folder().join(catalog::FILE))?;
    let mut snapshots = BTreeMap::new();
    // What a fixed document says never changes.
    for (label, domain) in sources.iter().filter(|(_, source)| !is_key(source)) {
        if !snapshots.contains_key(domain) {
            snapshots.insert(domain, catalog::current(world, domain, false)?.unwrap_or_default().entries);
        }
        let (old, new) = (&entries[label], snapshots[domain].get(label));
        remark(world, Some(domain), label, old);
        if new != Some(old) {
            world.print(&format!("{domain}/{label} {old} -> {}", new.map_or("removed", String::as_str)))?;
            if let Some(new) = new {
                world.progress(&format!(
                    "Read the new one with ethotype show {domain}/{label}, and take it with\n  \
                     ethotype update {domain}/{label} --expect {new}"
                ));
            }
        }
    }
    Ok(())
}

/// ethotype check
fn check_command(world: &dyn World, args: &Args) -> Result<i32> {
    let usage = |text: &str| args.command.error(text);
    let wallet = inputs::wallet_values(&args.all("--input")).map_err(|err| usage(&err.text))?;
    let local = args.has("--local");
    let mut words = args.all("inputs");
    if words.len() != 1 + usize::from(!local) {
        return Err(usage("Expected a rule and a target, which is an address or a file with runtime bytecode"));
    }
    let target = words.pop().unwrap_or_default();
    let reference = words.pop();
    let also = args.all("--also");
    // What a check of all rules cannot do.
    let single = |every: bool| {
        if !also.is_empty() && (every || !target.starts_with("0x") || !also.iter().all(|address| is_address(address))) {
            return Err(usage("--also requires one property and deployed addresses"));
        }
        if args.has("--json") && (every || !also.is_empty()) {
            return Err(usage("--json currently supports one property and one target"));
        }
        if every && args.has("--proof") { Err(usage("--proof requires a single property")) } else { Ok(()) }
    };
    let every = local || reference.as_deref().is_some_and(publisher::is_reference);
    single(every)?;
    let accepted = args.all("--accept-model");
    if !accepted.iter().all(|model| valid(model, Codec::Dag)) {
        return Err(usage("--accept-model requires the CID of a model, which ethotype show prints as Definitions"));
    }
    let reference = match reference {
        Some(reference) if !every => reference,
        whole => {
            let target = target_of(&target).map_err(|err| usage(&err.text))?;
            return check_all(world, whole.as_deref(), &target, &wallet, accepted);
        }
    };
    let proof = proof_source(args)?;
    // A name that is neither an address nor a file is a wrong command line. Nothing was checked.
    let found = target_of(&target).map_err(|err| usage(&err.text))?;
    // Only its block says whether a CID is a rule or a whole document, so this comes after all that needs no block.
    if publisher::is_publisher(world, &reference) {
        single(true)?;
        return check_all(world, Some(&reference), &found, &wallet, accepted);
    }
    let target = found;
    let (prop, local) = resolve(world, &reference, false)?;
    let source = saved_source(world, &reference)?;
    let source = source.as_deref();
    let publisher = source.or_else(|| origin(&reference));
    let from: Vec<_> = publisher.into_iter().collect();
    // The documents with notices are read beside the check, which does not wait for them before it has a verdict.
    let watch = Watch::start(world, &from, accepted)?;
    let watch = watch.shown_by_caller(also.is_empty() && (args.has("--json") || world.terminal()));
    let notices = watch.scope(&from);
    let (wallet, proof) = (&wallet, proof.as_ref());
    let given = Given { reference: Some(&reference), source, publisher, wallet, proof, shared: false, notices };
    if also.is_empty() {
        return check(world, &prop, local, &target, given, args.has("--json"));
    }
    let targets: Vec<_> = [target].into_iter().chain(also.into_iter().map(Target::Address)).collect();
    check_batch(world, &prop, local, &targets, given)
}

/// ethotype publish and its nested commands
fn publish_command(world: &dyn World, args: &Args) -> Result {
    let kind = args.command.name.strip_prefix("publish ");
    if !args.outer.is_empty() {
        return Err(commands::find("publish")
            .error("Use project flags with bare publish, or put --domain after publish catalog."));
    }
    if args.has("--first") && !args.has("--domain") {
        return Err(args.command.error("--first says that the domain names no document yet, so it needs --domain"));
    }
    args.get("--domain").map(domains::name).transpose()?;
    if let Some(address) = args.get("--to") {
        if ["--domain", "--on", "--expect"].iter().any(|option| args.has(option)) {
            return Err(args.command.error("--to hands proofs to an indexer, and that needs no domain"));
        }
        need!(
            document::is_address(address),
            "Expected the HTTPS address of an indexer without a path after --to, like https://index.example.org"
        );
        return world.print(&hand_over(world, args, address)?);
    }
    world.publisher()?;
    let key = if kind.is_none() { publish_project(world, args)? } else { publish_file(world, args)? };
    world.print(&key)
}

fn main(world: &dyn World, args: &Args) -> Result<i32> {
    let file = world.folder().join(catalog::FILE);
    match args.command.name {
        "setup" => toolchain::setup()?,
        "init" => match args.get("RULE") {
            None => project::init()?,
            Some(reference) => {
                need!(
                    !sys::present(&file),
                    "This directory has an ethotype.toml. ethotype prove {reference} RUNTIME.hex adds the rule to it"
                );
                let choice = choice(world, reference)?;
                let Choice::Published { rule, source, .. } = &choice else {
                    return Err(invalid!("Expected a published rule"));
                };
                world.progress("Looking for the library that proofs of this rule use…");
                let library = shared::library(world, rule)?;
                world.print(&harmless(&project::adopt(&choice, library.as_ref())?))?;
                fixed(world, source.as_deref());
            }
        },
        "build" => {
            need!(file.is_file(), "No ethotype.toml here. Run ethotype init in a new directory or enter your project.");
            world.require()?;
            let key = project::build()?;
            world.print(&if world.terminal() { format!("Document {key}") } else { key })?;
        }
        "env" => {
            world.require()?;
            return project::env(&path(args.need("FILE.lean")?));
        }
        "prove" => {
            let (reference, runtime) = (args.need("PROPERTY")?, args.need("RUNTIME")?);
            let choice = choice(world, reference)?;
            world.require()?;
            world.print(&harmless(&project::prove(&choice, runtime)?))?;
            if let Choice::Published { source, .. } = &choice {
                fixed(world, source.as_deref());
            }
        }
        "id" => {
            let (key, _) = resolve(world, args.need("PROPERTY")?, false)?;
            world.print(&key)?;
        }
        "list" => {
            let source = args.get("SOURCE");
            if args.has("--all") || source.is_none() && !file.exists() {
                let data = library::overview();
                let whole = args.has("--json").then(|| json::canonical(&data.json()));
                world.print(&whole.unwrap_or_else(|| display::library_overview(&data)))?;
            } else {
                let found = listing(world, source)?;
                if args.has("--json") {
                    world.print(&json::canonical(&serde_json::json!(found.entries)))?;
                } else {
                    print_rules(world, &found, source)?;
                }
            }
        }
        "show" => show(world, args.need("PROPERTY")?, args.get("--print"))?,
        "fetch" => fetch(world, args)?,
        "add" | "update" => {
            let expected = args.get("--expect");
            if expected.is_some_and(|key| !valid(key, Codec::Dag)) {
                return Err(args
                    .command
                    .error("--expect requires a property CID. Review it with ethotype show DOMAIN/NAME."));
            }
            track(world, args.need("DOMAIN/NAME")?, args.command.name == "update", expected)?;
        }
        "outdated" => outdated(world)?,
        "check" => return check_command(world, args),
        _ => publish_command(world, args)?,
    }
    Ok(0)
}

/// Report every failure in one line, with the exit codes scripts rely on.
pub fn run(args: &[String]) -> i32 {
    lean::tool(args).unwrap_or_else(|| run_in(&Real, args))
}

pub(crate) fn run_in(world: &dyn World, args: &[String]) -> i32 {
    notices::begin();
    let result = commands::parse(args).and_then(|args| args.map_or(Ok(0), |args| main(world, &args)));
    let err = match result {
        Ok(status) => return status,
        Err(err) => err,
    };
    if err.kind == Kind::Usage {
        // It can repeat words of the command line, such as the name of a file.
        world.progress(&harmless(&err.text));
        return commands::USAGE_ERROR;
    }
    let (command, options) = args.split_first().map_or(("", args), |(command, options)| (command.as_str(), options));
    let printed = if command != "check" {
        world.progress(&format!("ERROR {err}"));
        return 2;
    } else if options.iter().any(|option| option == "--json") {
        world.print(&json::canonical(&serde_json::json!({"verdict": "UNKNOWN", "reason": err.text})))
    } else {
        world.print(&harmless(&format!("UNKNOWN {err}")))
    };
    if let Err(lost) = printed {
        world.progress(&format!("ERROR {lost}"));
    }
    2
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        catalog::Note,
        cbor,
        composition::{Claim, Header},
        content::{hex, sha256},
        document::{self, Document, Place, Proof, Replaced},
        models::deflate,
        project::Parcel,
        verifier::Verdict::{Fail, Pass, Uncovered, Unknown},
        world::fake::Fake,
    };
    use serde_json::{Value, json};

    const TERM: &str = "ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";
    const DOMAIN: &str = "example.org";
    /// What a check says if it knows nobody who lists proofs.
    const NOWHERE: &str = "No proof can be found without a document that lists proofs, or a proof file. \
                           Name the rule as DOMAIN/NAME, or use --proof CID_OR_FILE.";
    const FIRST: &str = "0x0101010101010101010101010101010101010101";
    const SECOND: &str = "0x0202020202020202020202020202020202020202";

    fn term() -> Rule {
        Rule::plain(TERM)
    }

    fn other() -> Rule {
        Rule::plain(TERM.replace("True", "False"))
    }

    fn key(rule: &Rule) -> String {
        identity::property_id(rule).unwrap()
    }

    /// A proof of this rule for the contract with this code, with something that makes it another one.
    fn proof_of(prop: &str, header: &Header, code: &[u8], note: &str) -> Vec<u8> {
        deflate(format!("{}\n{note}\n", header.line(prop, code)).as_bytes(), 9)
    }

    /// The same with the claim PASS.
    fn made(prop: &str, code: &[u8], note: &str) -> Vec<u8> {
        proof_of(prop, &Header::new(Claim::Pass), code, note)
    }

    /// The exit status and what the command printed on stdout and stderr.
    fn run(world: &Fake, args: &[&str]) -> (i32, String, String) {
        let args: Vec<_> = args.iter().map(|arg| arg.to_string()).collect();
        let status = run_in(world, &args);
        (status, world.printed(), world.err.take())
    }

    /// A project with one rule, a runtime file and a proof file.
    fn project() -> (Fake, String, String) {
        let mut world = Fake::new();
        world.terms = Some(Terms::from([("rule".into(), term())]));
        let (code, proof) =
            (world.file("one.hex", "0x00"), world.file("proof.proof", made(&key(&term()), b"\0", "example")));
        (world, code, proof)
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

    fn describe(world: &mut Fake, note: &[(&str, &str)]) {
        let mut known = catalog(&[("rule", &key(&term()))]);
        let note: Note = note.iter().map(|(name, text)| (name.to_string(), text.to_string())).collect();
        known.notes.insert("rule".into(), note);
        world.domains.insert(DOMAIN.into(), world.document(&known, &[]));
        library::saw(DOMAIN, Some(&known), &[]);
    }

    #[test]
    fn overall_status() {
        for (verdicts, expected) in [
            (&[Pass, Unknown, Fail][..], 1),
            (&[Pass, Unknown], 2),
            (&[Pass, Pass], 0),
            // Nothing was checked, so nothing passed.
            (&[], 2),
        ] {
            assert_eq!(status(verdicts.iter().copied()), expected);
        }
    }

    #[test]
    fn a_local_proof_never_triggers_discovery() {
        let (world, code, proof) = project();
        assert_eq!(run(&world, &["check", "rule", &code, "--proof", ""]).0, 64);
        for (verdict, expected) in [(Pass, 0), (Fail, 1), (Unknown, 2)] {
            world.verdicts.borrow_mut().push_back(verdict);
            let args = ["check", "rule", &code, "--proof", &proof, "--json"];
            let (status, out, _) = run(&world, &args);
            assert_eq!((status, out.lines().count()), (expected, 1));
            let result: Value = serde_json::from_str(&out).unwrap();
            assert_eq!(result["verdict"], word(verdict));
            assert_eq!((&result["property"], &result["target"]), (&json!(key(&term())), &json!(code)));
            assert!(result["checker"].is_string());
            if verdict == Unknown {
                assert!(result["reason"].as_str().unwrap().contains("supplied") && result.get("proof").is_none());
            } else {
                assert_eq!(result["proof"], cid(&made(&key(&term()), b"\0", "example"), Codec::Raw));
            }
            let evidence = Evidence::new(vec![0], term(), made(&key(&term()), b"\0", "example"));
            assert_eq!(world.verified.take(), [(key(&term()), vec![vec![0]], vec![vec![]], vec![evidence])]);
        }
        assert!(world.calls.take().is_empty());
    }

    #[test]
    fn a_file_that_does_not_exist_is_no_verdict() {
        let (world, code, proof) = project();
        let missing = format!("{code}.missing");
        // Neither is a malformed address or a folder a target.
        for target in ["absent.hex", "0x1234", "."] {
            for more in [&[][..], &["--json"]] {
                let (status, out, err) = run(&world, &[&["check", "rule", target], more].concat());
                assert_eq!((status, &out[..]), (64, ""), "{target}");
                assert!(err.contains("is neither a contract address nor a file"), "{err}");
            }
        }
        for args in [
            &["check", "rule", &missing][..],
            &["check", "rule", &missing, "--json"],
            &["check", "rule", &missing, "--proof", &proof],
            &["check", "rule", &code, "--proof", &missing],
            &["check", "--local", &missing],
        ] {
            let (status, out, err) = run(&world, args);
            assert_eq!((status, &out[..]), (64, ""), "{args:?}");
            assert!(err.contains(&missing) && err.contains("--help"), "{err}");
        }
        assert!(world.calls.take().is_empty() && world.verified.take().is_empty());
    }

    #[test]
    fn an_incomplete_check_reports_what_it_knows() {
        let (mut world, code, _) = project();
        let rule = Rule::plain(TERM.replacen("v1", "v1 storage:0", 1));
        world.terms = Some(Terms::from([("rule".into(), rule.clone())]));
        let (status, out, _) = run(&world, &["check", "rule", &code, "--json"]);
        let expected = json!({"property": key(&rule), "target": code, "verdict": "UNKNOWN",
                              "reason": "Cannot observe storage:0"});
        assert_eq!((status, out), (2, json::canonical(&expected) + "\n"));
        assert_eq!(run(&world, &["check", "rule", &code]).1, "UNKNOWN Cannot observe storage:0\n");
    }

    #[test]
    fn people_read_an_answer_and_scripts_one_line() {
        let (mut world, code, proof) = project();
        describe(&mut world, &[("summary", "Is it short?"), ("fail", "It is too long.")]);
        for (verdict, text) in [
            (Pass, "PASS  Yes."),
            (Fail, "FAIL  It is too long."),
            (Unknown, "UNKNOWN  The supplied proof is not valid for this contract and rule."),
        ] {
            for people in [true, false] {
                world.people = people;
                world.verdicts.borrow_mut().push_back(verdict);
                let (code_of, out, err) = run(&world, &["check", "rule", &code, "--proof", &proof]);
                assert_eq!(code_of, status([verdict]));
                if people {
                    assert!(out.contains("Is it short?  (example.org)") && out.contains(&format!("\n{text}\n")));
                    assert!(out.contains(&code) && !err.contains("Is it short?"));
                } else {
                    assert_eq!(out.lines().count(), 1);
                    assert!(out.starts_with(&format!("{} source=runtime", word(verdict))), "{out}");
                    assert!(err.contains("Is it short?"));
                    assert_eq!(err.contains("It is too long."), verdict == Fail);
                }
            }
        }
    }

    #[test]
    fn a_proof_in_this_directory_comes_first() {
        let (mut world, code, _) = project();
        world.saved = vec![("a.rule.proof".into(), made(&key(&term()), b"\0", "saved"))];
        let published = world.offer(&key(&term()), b"\0", &made(&key(&term()), b"\0", "proof"));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 0);
        assert!(out.contains(&format!("proof={}", cid(&made(&key(&term()), b"\0", "saved"), Codec::Raw))), "{out}");
        assert!(world.calls.take().is_empty());
        // An invalid one decides nothing. Published proofs are still tried, and a missing one is no FAIL.
        world.verdicts.borrow_mut().extend([Unknown, Fail]);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 1);
        assert!(out.contains(&format!("proof={published}")));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 2);
        assert!(out.contains("Lean refused"), "{out}");
        // A proof that names a library is left out if the library is nowhere, with the reason. The next one is tried.
        let header = Header { library: Some(cid(b"library", Codec::Dag)), ..Header::new(Claim::Pass) };
        world.saved = vec![
            ("a.rule.proof".into(), proof_of(&key(&term()), &header, b"\0", "first")),
            ("b.rule.proof".into(), made(&key(&term()), b"\0", "saved")),
        ];
        world.verdicts.borrow_mut().push_back(Pass);
        world.verified.take();
        let (status, out, err) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 0);
        assert!(out.contains(&format!("proof={}", cid(&made(&key(&term()), b"\0", "saved"), Codec::Raw))), "{out}");
        assert!(err.contains("Leaving out a.rule.proof. "), "{err}");
        assert_eq!(world.verified.take().len(), 1);
        (world.saved, world.proofs) = (vec![], BTreeMap::new());
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        let hint = format!("To prove it yourself, run ethotype prove rule {}", display::shell(&code));
        assert_eq!(
            (status, out),
            (
                2,
                format!(
                    "UNKNOWN source=runtime No published proof found for this contract \
                                               and rule. {hint}\n"
                )
            )
        );
        // Without an index nothing was looked up. The way to prove it stays.
        world.indexed = false;
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.starts_with(&format!("UNKNOWN source=runtime {NOWHERE}")), "{out}");
        assert!(out.ends_with(&format!(" {hint}\n")), "{out}");
    }

    #[test]
    fn a_proof_that_does_not_cover_the_inputs_leaves_the_others_their_turn() {
        let (mut world, code, _) = project();
        let rule = Rule::plain(TERM.replacen("v1", "v1 wallet:a", 1));
        world.terms = Some(Terms::from([("rule".into(), rule.clone())]));
        let one_way = |note: &str| proof_of(&key(&rule), &Header::new(Claim::If), b"\0", note);
        let file = world.file("one-way.proof", one_way("saved"));
        let args = ["check", "rule", &code, "--input", "a=1"];
        let supplied = format!("The supplied proof {UNCOVERED}");
        // One proof that the user names. For people, for scripts and as JSON.
        for people in [false, true] {
            world.people = people;
            world.verdicts.borrow_mut().extend([Uncovered, Uncovered]);
            let (status, out, _) = run(&world, &[&args[..], &["--proof", &file]].concat());
            let start = if people { "UNKNOWN  " } else { "UNKNOWN source=runtime " };
            assert!(status == 2 && out.contains(&format!("{start}{supplied}\n")), "{out}");
            assert!(!out.contains("PASS") && !out.contains("FAIL"), "{out}");
            let (status, out, _) = run(&world, &[&args[..], &["--proof", &file, "--json"]].concat());
            let result: Value = serde_json::from_str(&out).unwrap();
            assert_eq!((status, &result["verdict"], &result["reason"]), (2, &json!("UNKNOWN"), &json!(supplied)));
            assert!(result.get("proof").is_none(), "{out}");
        }
        world.people = false;
        world.verdicts.borrow_mut().push_back(Pass);
        assert_eq!(run(&world, &[&args[..], &["--proof", &file]].concat()).0, 0);
        // A saved one and the first published one do not cover the inputs. The next one answers.
        world.saved = vec![("a.rule.proof".into(), one_way("saved"))];
        world.offer(&key(&rule), b"\0", &one_way("first"));
        let last = world.offer(&key(&rule), b"\0", &proof_of(&key(&rule), &Header::new(Claim::Iff), b"\0", ""));
        for (verdict, expected) in [(Pass, 0), (Fail, 1)] {
            world.verified.take();
            world.verdicts.borrow_mut().extend([Uncovered, Uncovered, verdict]);
            let (status, out, _) = run(&world, &args);
            assert_eq!((status, world.verified.take().len()), (expected, 3));
            assert!(out.starts_with(&format!("{} source=runtime proof={last} ", word(verdict))), "{out}");
        }
        // None answers. That Lean accepted two of them says more than that it refused the last one.
        let open = format!("The proof for this contract and rule {UNCOVERED}");
        world.verdicts.borrow_mut().extend([Uncovered, Uncovered]);
        assert_eq!(run(&world, &args).1, format!("UNKNOWN source=runtime {open}\n"));
        world.saved = vec![];
        world.proofs.values_mut().for_each(|keys| *keys = vec![last.clone()]);
        assert!(run(&world, &args).1.contains("Lean refused the ones that exist."));
        // The search for another proof fails. The answer still says what is known about the first one.
        (world.saved, world.proofs) = (vec![("a.rule.proof".into(), one_way("saved"))], BTreeMap::new());
        let gone = cid(b"gone", Codec::Dag);
        (world.chosen, world.broken) = (Some(gone.clone()), vec![gone]);
        world.verdicts.borrow_mut().push_back(Uncovered);
        let (status, out, _) = run(&world, &args);
        let start = format!("UNKNOWN {open} The search for another one failed. IPFS proof discovery failed.");
        assert!(status == 2 && out.starts_with(&start), "{out}");
        world.saved = vec![("a.rule.proof".into(), made(&key(&term()), b"\0", "refused"))];
        assert!(run(&world, &args).1.starts_with("UNKNOWN IPFS proof discovery failed."));
    }

    #[test]
    fn a_batch_and_a_catalog_with_a_proof_that_does_not_cover_the_inputs() {
        let mut world = Fake::new();
        contract(&mut world, FIRST, b"\x01");
        contract(&mut world, SECOND, b"\x01");
        for (address, value) in [(FIRST, 1), (SECOND, 2)] {
            world.values.insert((address.into(), "storage:0".into()), value.into());
        }
        let scalar = world.publish(&Rule::plain(TERM.replacen("v1", "v1 storage:0", 1)));
        let plain = world.publish(&term());
        world.offer(&scalar, b"\x01", &proof_of(&scalar, &Header::new(Claim::If), b"\x01", ""));
        world.offer(&plain, b"\x01", &made(&plain, b"\x01", "proof"));
        // Each address has its own answer from the same proof, and its own reason if there is none.
        let batch = ["check", &scalar, FIRST, "--also", SECOND];
        for (answers, expected) in [
            ([Uncovered, Uncovered], ["UNKNOWN", "UNKNOWN"]),
            ([Uncovered, Pass], ["UNKNOWN", "PASS"]),
            ([Unknown, Pass], ["UNKNOWN", "PASS"]),
            ([Pass, Uncovered], ["PASS", "UNKNOWN"]),
        ] {
            world.rows.borrow_mut().push_back(answers.into());
            let (status, out, _) = run(&world, &batch);
            assert_eq!((status, out.lines().count()), (2, 2));
            for (at, line) in out.lines().enumerate() {
                assert!(line.starts_with(&format!("{} {} ", [FIRST, SECOND][at], expected[at])), "{line}");
                assert_eq!(line.contains(UNCOVERED), answers[at] == Uncovered, "{line}");
                assert_eq!(line.contains("has no answer for these values."), answers[at] == Unknown, "{line}");
            }
        }
        // Another proof is only asked about the address that has no answer yet, and takes back nothing.
        world.offer(&scalar, b"\x01", &proof_of(&scalar, &Header::new(Claim::Iff), b"\x01", "second"));
        world.verified.take();
        world.rows.borrow_mut().extend([vec![Pass, Uncovered], vec![Fail]]);
        let (status, out, _) = run(&world, &batch);
        let words: Vec<_> = out.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>()).collect();
        assert_eq!((status, words), (1, vec![vec![FIRST, "PASS"], vec![SECOND, "FAIL"]]));
        let rows: Vec<_> = world.verified.take().into_iter().map(|(_, _, rows, _)| rows).collect();
        assert_eq!(rows, [vec![vec![1.into()], vec![2.into()]], vec![vec![2.into()]]]);
        world.proofs.get_mut(&(scalar.clone(), hex(&sha256(b"\x01")))).unwrap().pop();
        // Another rule of a catalog keeps its answer.
        let source = world.document(&catalog(&[("a", &scalar), ("b", &plain)]), &[]);
        for (verdict, expected) in [(Pass, 2), (Fail, 1)] {
            world.verdicts.borrow_mut().extend([Uncovered, verdict]);
            let (status, out, _) = run(&world, &["check", &source, FIRST]);
            assert_eq!(status, expected);
            let lines: Vec<_> = out.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>()).collect();
            assert_eq!(lines, [["a", "UNKNOWN"], ["b", word(verdict)]]);
            assert!(out.lines().next().unwrap().contains(UNCOVERED), "{out}");
        }
    }

    #[test]
    fn a_rule_alone_does_not_say_where_its_proofs_are() {
        let mut world = Fake::new();
        let (prop, code) = (world.publish(&term()), world.file("one.hex", "0x00"));
        for people in [false, true] {
            world.people = people;
            let (status, out, _) = run(&world, &["check", &prop, &code]);
            assert_eq!(status, 2);
            assert!(
                out.contains(&format!("UNKNOWN{}{NOWHERE}", if people { "  " } else { " source=runtime " })),
                "{out}"
            );
        }
        let (status, out, _) = run(&world, &["check", &prop, &code, "--json"]);
        let result: Value = serde_json::from_str(&out).unwrap();
        assert_eq!((status, &result["verdict"]), (2, &json!("UNKNOWN")));
        assert!(result["reason"].as_str().unwrap().starts_with(NOWHERE), "{out}");
        assert!(world.verified.take().is_empty());
        // A publisher that was read, the project file or the user names a proof. Then the same rule has an answer.
        world.offer(&prop, b"\0", &made(&prop, b"\0", "proof"));
        world.verdicts.borrow_mut().push_back(Fail);
        assert_eq!(run(&world, &["check", &prop, &code]).0, 1);
    }

    /// A folder with one choice, the way ethotype add saves it from DOMAIN. Returns its CID and a runtime file.
    fn choice(world: &Fake) -> (String, String) {
        let prop = world.publish(&term());
        world.file(catalog::FILE, format!("[properties]\nrule = {{ cid = \"{prop}\", source = \"{DOMAIN}\" }}\n"));
        (prop, world.file("one.hex", "0x00"))
    }

    /// Let the document of DOMAIN name this page of proofs. By now it lists another rule under the name of the choice.
    fn name_page(world: &mut Fake, page: Option<&str>) {
        let pages: Vec<_> = page.into_iter().map(String::from).collect();
        world.domains.insert(DOMAIN.into(), world.document(&catalog(&[("rule", &key(&other()))]), &pages));
    }

    #[test]
    fn a_saved_choice_asks_its_source_where_the_proofs_are() {
        // This machine has never read the document. The library is in a folder, like for a real command.
        let (mut world, cache) = (Fake::new(), sys::TempDir::new().unwrap());
        library::start(Some(cache.path().join("library")));
        let (prop, code) = choice(&world);
        let page = cid(b"page", Codec::Dag);
        name_page(&mut world, Some(&page));
        let proof = world.list(&page, &prop, b"\0", &made(&prop, b"\0", "proof"));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
        // Only the page came from the document. The rule is the saved one, not what the document lists today.
        let asked = world.verified.take();
        assert_eq!((asked.len(), &asked[0].0, &asked[0].3[0].rule), (1, &prop, &term()));
        let calls = world.calls.take();
        let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
        assert_eq!((count("discover"), count("domain")), (2, 1));
        // The next command knows the document and asks nobody.
        library::start(Some(cache.path().join("library")));
        world.verdicts.borrow_mut().push_back(Fail);
        assert_eq!(run(&world, &["check", "rule", &code]).0, 1);
        assert_eq!(world.called("domain"), 0);
        // So does a check of everything in the folder, on a machine that knows nothing.
        library::start(None);
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "--local", &code]);
        assert!(status == 0 && out.starts_with(&format!("rule PASS source=runtime proof={proof} ")), "{out}");
        // A project with contracts and rules of its own keeps its choices too.
        library::start(None);
        let more = "mine = \"Mine.lean\"\n[contracts.token]\ncode = \"one.hex\"\n";
        let saved = std::fs::read_to_string(world.folder.path().join(catalog::FILE)).unwrap();
        world.file(catalog::FILE, format!("{saved}{more}"));
        world.terms = Some(Terms::from([("rule".into(), term()), ("mine".into(), other())]));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
        world.file(catalog::FILE, saved);
        world.terms = None;
        // Lean still decides. A proof that it refuses is no answer.
        library::start(None);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.contains("Lean refused the ones that exist."), "{out}");
    }

    /// Services that collect the proofs of everybody are asked in the end, and only those that ethotype.eth names.
    #[test]
    fn an_indexer_is_asked_if_nobody_else_has_a_proof() {
        const INDEXER: &str = "https://index.example.org";
        let mut world = Fake { notices: None, ..Fake::new() };
        let (prop, code) = (world.publish(&term()), world.file("one.hex", "0x00"));
        let place =
            Place { chain: "eip155:1".into(), model: Some(identity::model_cid(term().model())), ..Place::default() };
        let home = Document { indexers: vec![INDEXER.into()], places: vec![place], ..Document::default() };
        let home = world.block(&home.raw().unwrap(), Codec::Dag);
        world.noticed.insert("ethotype.eth".into(), home);
        let proof = world.list(INDEXER, &prop, b"\0", &made(&prop, b"\0", "sent"));
        let asking = format!("Asking {INDEXER} for its proofs…");
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, err) = run(&world, &["check", &prop, &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}{err}");
        assert!(err.contains(&asking), "{err}");
        // Lean sees a proof once, however many searches find it.
        library::start(None);
        world.verified.take();
        let index = cid(b"index", Codec::Dag);
        library::saw(DOMAIN, None, std::slice::from_ref(&index));
        let refused = world.list(&index, &prop, b"\0", &made(&prop, b"\0", "refused"));
        world.verdicts.borrow_mut().extend([Unknown, Pass]);
        let (status, out, err) = run(&world, &["check", &prop, &code]);
        assert!(status == 0 && out.contains(&format!("proof={proof}")), "{out}{err}");
        let asked: Vec<_> = world.verified.take().iter().map(|asked| cid(&asked.3[0].proof, Codec::Raw)).collect();
        assert_eq!(asked, [refused, proof]);
        // Another proof that is good leaves nothing to ask for.
        library::start(None);
        library::saw(DOMAIN, None, &[index]);
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, _, err) = run(&world, &["check", &prop, &code]);
        assert!(status == 0 && !err.contains("Asking"), "{err}");
        // Whoever chooses their own places, or leaves ethotype.eth out, asks no indexer.
        let own = cid(b"own", Codec::Dag);
        for (chosen, notices) in [(Some(own), None), (None, Some("none".to_string()))] {
            library::start(None);
            (world.chosen, world.notices) = (chosen, notices);
            let (status, out, err) = run(&world, &["check", &prop, &code]);
            assert!(
                status == 2 && out.contains("No proof can be found without") && !err.contains("Asking"),
                "{out}{err}"
            );
        }
        (world.chosen, world.notices) = (None, None);
        // Also if the command has read ethotype.eth for the rule.
        let rules =
            Document { rules: rows(&[("rule", term())]), indexers: vec![INDEXER.into()], ..Document::default() };
        world.domains.insert("ethotype.eth".into(), world.block(&rules.raw().unwrap(), Codec::Dag));
        world.notices = Some("none".into());
        let (status, _, err) = run(&world, &["check", "ethotype.eth/rule", &code]);
        assert!(status == 2 && !err.contains("Asking"), "{err}");
        world.notices = None;
        // A rule without a proof does not change who is asked first for the next one.
        library::start(None);
        let (second, index) = (world.publish(&other()), cid(b"of the publisher", Codec::Dag));
        let rules = catalog(&[("a", &cid(b"none", Codec::Dag)), ("b", &second)]);
        world.domains.insert(DOMAIN.into(), world.document(&rules, std::slice::from_ref(&index)));
        let first = world.list(&index, &second, b"\0", &made(&second, b"\0", "of the publisher"));
        world.list(INDEXER, &second, b"\0", &made(&second, b"\0", "of the indexer"));
        world.rules.insert(cid(b"none", Codec::Dag), Rule::plain(TERM.replace("True", "Nat")));
        world.verified.take();
        world.verdicts.borrow_mut().push_back(Pass);
        let (_, out, err) = run(&world, &["check", DOMAIN, &code]);
        assert!(out.contains(&format!("b PASS source=runtime proof={first} ")), "{out}{err}");
        assert_eq!((world.verified.take().len(), err.matches("Asking").count()), (1, 1), "{err}");
        // A proof in this folder can need a premise that only the indexer has.
        library::start(None);
        let (top, leaf) = (Rule::plain(TERM.replace("True", "Prop")), Rule::plain(TERM.replace("True", "Type")));
        let (top, leaf) = (world.publish(&top), world.publish(&leaf));
        let link = Header { premises: vec![(vec![0], leaf.clone())], ..Header::new(Claim::Pass) };
        world.saved = vec![(format!("a.{top}.proof").into(), proof_of(&top, &link, b"\0", ""))];
        let leaf = world.list(INDEXER, &leaf, b"\0", &made(&leaf, b"\0", ""));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, err) = run(&world, &["check", &top, &code]);
        assert!(status == 0 && out.contains(&format!("components={leaf}")) && err.contains(&asking), "{out}{err}");
    }

    const DOWN: &str = "https://down.example.org";
    const UP: &str = "https://up.example.org";
    const PART: &str = "https://part.example.org";

    /// A world in which ethotype.eth names these services. DOWN has no answer, and PART names a page that is gone.
    fn serviced(services: &[&str]) -> Fake {
        library::start(None);
        let page = cid(b"page", Codec::Dag);
        let mut world = Fake { notices: None, broken: vec![DOWN.into(), page.clone()], ..Fake::new() };
        world.pages.insert(PART.into(), vec![page]);
        let model = Some(identity::model_cid(term().model()));
        let place = Place { chain: "eip155:1".into(), model, ..Place::default() };
        let indexers = services.iter().map(|name| name.to_string()).collect();
        let home = Document { indexers, places: vec![place], ..Document::default() };
        let home = world.block(&home.raw().unwrap(), Codec::Dag);
        world.noticed.insert("ethotype.eth".into(), home);
        world
    }

    /// What a check says in such a world, and how many proofs Lean has seen. UP and PART list a proof of another rule.
    /// fill makes the rest of the world and returns the rule to check.
    fn beside(services: &[&str], fill: &dyn Fn(&mut Fake) -> String) -> (String, usize) {
        let mut world = serviced(services);
        for service in [UP, PART] {
            world.list(service, &key(&other()), b"\0", &made(&key(&other()), b"\0", "another rule"));
        }
        let rule = fill(&mut world);
        let code = world.file("one.hex", "0x00");
        let (status, out, err) = run(&world, &["check", &rule, &code]);
        assert!(status == 2 && err.contains("Asking") != services.is_empty(), "{out}{err}");
        let place = world.folder.path().display().to_string();
        (out.replace(&place, ""), world.verified.take().len())
    }

    /// The user has not chosen these services. So one that is down changes nothing but a remark.
    #[test]
    fn an_indexer_that_is_down_leaves_every_answer_as_it_is_without_it() {
        let remark = format!(" The list of {DOWN} could not be read.");
        let same = |start: &str, seen: usize, fill: &dyn Fn(&mut Fake) -> String| {
            let without = beside(&[], fill);
            assert!(without.0.starts_with(&format!("UNKNOWN {start}")) && without.1 == seen, "{start} {without:?}");
            let (out, verified) = beside(&[DOWN], fill);
            assert_eq!(out.matches(&remark).count(), 1, "{out}");
            assert_eq!((out.replace(&remark, ""), verified), without);
            // The same if it answers, and only an older page is gone. It is a place to look then.
            let (out, verified) = beside(&[PART], fill);
            assert!(out.contains(&format!(" The list of {PART} could not be read in full.")), "{start} {out}");
            assert_eq!(
                (verified, out.contains("discovery failed")),
                (seen, start.contains("discovery failed")),
                "{out}"
            );
            assert!(!start.contains("cannot be used") || out.starts_with(without.0.trim_end()), "{out}");
            // One that works has nothing here, and is not named with the other one.
            let (out, verified) = beside(&[DOWN, UP], fill);
            assert!(out.contains(&remark) && !out.contains(UP) && verified == seen, "{start} {out}");
            assert_eq!(out.contains("discovery failed"), without.0.contains("discovery failed"), "{out}");
        };
        let index = || cid(b"of the publisher", Codec::Dag);
        let lacks = |lacking: Header| proof_of(&key(&term()), &lacking, b"\0", "");
        let library = || Header { library: Some(cid(b"library", Codec::Dag)), ..Header::new(Claim::Pass) };
        let known = |world: &mut Fake, proofs: &[Vec<u8>]| {
            let prop = world.publish(&term());
            library::saw(DOMAIN, None, &[index()]);
            for proof in proofs {
                world.list(&index(), &prop, b"\0", proof);
            }
            prop
        };
        // Nobody else is there to ask. The advice stays.
        same("source=runtime No proof can be found without a document that", 0, &|world| world.publish(&term()));
        same(&format!("source=runtime {DOMAIN} lists no proof for this contract and rule."), 0, &|world| {
            let rules = catalog(&[("rule", &world.publish(&term()))]);
            world.domains.insert(DOMAIN.into(), world.document(&rules, &[]));
            format!("{DOMAIN}/rule")
        });
        // Another list has a proof that is refused, or that lacks something. The answer says what.
        same("source=runtime No valid proof found for this contract and rule.", 1, &|world| {
            world.verdicts.borrow_mut().push_back(Unknown);
            known(world, &[made(&key(&term()), b"\0", "refused")])
        });
        let unusable = "source=runtime A proof is listed for this contract and rule, but it cannot be used. No block";
        same(unusable, 0, &|world| known(world, &[lacks(library())]));
        same(unusable, 0, &|world| {
            let premise = Header { premises: vec![(vec![0], key(&other()))], ..Header::new(Claim::Pass) };
            world.publish(&other());
            // UP has the other rule, but not this proof of it.
            world.indexes.clear();
            for service in [UP, PART] {
                world.list(service, &key(&term()), b"\x01", b"about another contract");
            }
            known(world, &[lacks(premise), lacks(library())])
        });
        // The document of a publisher cannot be read. That was an error before, and it stays one.
        same("IPFS proof discovery failed.", 0, &|world| {
            world.broken.push(index());
            known(world, &[])
        });
        // If the search with a service that works fails because of somebody else, the service is not to blame.
        let (out, _) = beside(&[UP], &|world| {
            let gone = cid(b"gone", Codec::Dag);
            let prop = known(world, &[made(&key(&term()), b"\0", "refused")]);
            library::saw("gone.example", None, std::slice::from_ref(&gone));
            world.broken.push(gone);
            world.verdicts.borrow_mut().push_back(Unknown);
            world.indexes.remove(UP);
            let premise = Header { premises: vec![(vec![0], world.publish(&other()))], ..Header::new(Claim::Pass) };
            world.list(UP, &prop, b"\0", &lacks(premise));
            prop
        });
        assert!(out.starts_with("UNKNOWN source=runtime No valid proof found") && !out.contains(UP), "{out}");
        assert!(out.contains("cannot be used. Could not read a list of proofs. It is gone"), "{out}");
    }

    /// The search stops at the first proof that Lean accepts. What it has not needed can be slow, down or incomplete.
    #[test]
    fn a_proof_of_an_indexer_needs_nothing_else() {
        for services in [&[PART][..], &[PART, DOWN], &[DOWN, PART]] {
            let mut world = serviced(services);
            let (prop, code) = (world.publish(&term()), world.file("one.hex", "0x00"));
            let proof = world.list(PART, &prop, b"\0", &made(&prop, b"\0", "sent"));
            world.verdicts.borrow_mut().push_back(Pass);
            let (status, out, _) = run(&world, &["check", &prop, &code]);
            assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
            assert!(!out.contains("could not be read"), "{out}");
            let asked = world.asked.take();
            assert_eq!(asked.contains(&DOWN.to_string()), services[0] == DOWN, "{asked:?}");
            assert!(!asked.contains(&cid(b"page", Codec::Dag)), "{asked:?}");
        }
    }

    /// An indexer also delivers what it lists. So one that comes later can have what an earlier search has missed.
    #[test]
    fn what_was_missing_can_come_from_an_indexer_that_is_read_later() {
        // The first indexer lists the proof and does not deliver it.
        for services in [&[PART, UP][..], &[DOWN, PART, UP]] {
            let mut world = serviced(services);
            let (prop, code) = (world.publish(&term()), world.file("one.hex", "0x00"));
            let proof = made(&prop, b"\0", "sent");
            let key = world.list(PART, &prop, b"\0", &proof);
            world.list(UP, &prop, b"\0", &proof);
            world.hosts.insert(key.clone(), UP.into());
            world.verdicts.borrow_mut().push_back(Pass);
            let (status, out, _) = run(&world, &["check", &prop, &code]);
            assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={key} ")), "{out}");
            // Nobody waits twice for one that is down.
            let asked = world.asked.take();
            assert_eq!(asked.iter().filter(|source| *source == DOWN).count(), services.len() - 2, "{asked:?}");
        }
        // A proof in this folder needs a library that comes with the proof of another rule.
        let mut world = serviced(&[UP]);
        let (prop, code) = (world.publish(&term()), world.file("one.hex", "0x00"));
        let text = crate::models::Text::cut(b"library\n").unwrap();
        let library = crate::models::Library::new(&identity::model_cid(term().model()), text).unwrap();
        world.block(&library.text.blocks()[0], Codec::Raw);
        let below = world.block(&identity::library(&library), Codec::Dag);
        world.hosts.insert(below.clone(), UP.into());
        let header = Header { library: Some(below), ..Header::new(Claim::Pass) };
        world.list(UP, &key(&other()), b"\0", &made(&key(&other()), b"\0", "another rule"));
        world.saved = vec![(format!("a.{prop}.proof").into(), proof_of(&prop, &header, b"\0", ""))];
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, err) = run(&world, &["check", &prop, &code]);
        assert!(status == 0 && out.starts_with("PASS source=runtime"), "{out}{err}");
    }

    /// "No proof found" would hide that there is one, and which block is missing.
    #[test]
    fn a_listed_proof_that_cannot_be_used_is_named() {
        let mut world = Fake::new();
        let (prop, code) = (world.publish(&term()), world.file("one.hex", "0x00"));
        world.domains.insert(DOMAIN.into(), world.document(&catalog(&[("rule", &prop)]), &[]));
        let rule = format!("{DOMAIN}/rule");
        for args in [["check", &rule, &code], ["check", DOMAIN, &code]] {
            let (_, out, _) = run(&world, &args);
            // The advice works in every directory.
            assert!(out.contains(&format!("run ethotype prove {rule} ")), "{out}");
        }
        let library = cid(b"library", Codec::Dag);
        let header = Header { library: Some(library.clone()), ..Header::new(Claim::Pass) };
        world.offer(&prop, b"\0", &proof_of(&prop, &header, b"\0", ""));
        let (status, out, _) = run(&world, &["check", &prop, &code]);
        let why = format!("it cannot be used. No block {library}\n");
        assert!(status == 2 && out.ends_with(&format!("listed for this contract and rule, but {why}")), "{out}");
        world.offer(&prop, b"\0", &made(&prop, b"\0", "refused"));
        world.verdicts.borrow_mut().push_back(Unknown);
        let (status, out, _) = run(&world, &["check", &prop, &code]);
        let refused = format!(
            "Lean refused the ones that exist. Another one that is listed cannot be used. No block {library}\n"
        );
        assert!(status == 2 && out.ends_with(&refused), "{out}");
        // One that is good leaves nothing to say.
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", &prop, &code]);
        assert!(status == 0 && !out.contains("cannot be used"), "{out}");
    }

    #[test]
    fn a_source_is_only_asked_if_it_can_help() {
        let (mut world, page) = (Fake::new(), cid(b"page", Codec::Dag));
        let (prop, code) = choice(&world);
        // The document lists no proofs. Nothing new to look at, and the answer says so.
        name_page(&mut world, None);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        let none = format!("UNKNOWN source=runtime {DOMAIN} lists no proof for this contract and rule. To prove it");
        assert!(status == 2 && out.starts_with(&none), "{out}");
        let calls = world.calls.take();
        let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
        assert_eq!((count("discover"), count("domain")), (1, 1));
        // A proof that the user supplies or that a known source lists needs no document.
        name_page(&mut world, Some(&page));
        world.list(&page, &prop, b"\0", &made(&prop, b"\0", "listed"));
        let supplied = world.file("proof.proof", made(&key(&term()), b"\0", "example"));
        world.verdicts.borrow_mut().extend([Unknown, Pass]);
        assert_eq!(run(&world, &["check", "rule", &code, "--proof", &supplied]).0, 2);
        let known = world.offer(&prop, b"\0", &made(&prop, b"\0", "known"));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.contains(&format!("proof={known}")), "{out}");
        assert_eq!(world.called("domain"), 0);
        // A rule that was not saved from a domain has nobody to ask.
        let alone = world.publish(&other());
        let (status, out, _) = run(&world, &["check", &alone, &code]);
        assert!(status == 2 && out.starts_with("UNKNOWN source=runtime No published proof found"), "{out}");
        assert_eq!(world.called("domain"), 0);
    }

    #[test]
    fn a_saved_choice_asks_its_source_for_what_the_search_left_out() {
        // The machine has read the document before, so it remembers it. The user's own sources come first, and then a
        // search asks no remembered one.
        let (mut world, cache) = (Fake::new(), sys::TempDir::new().unwrap());
        library::start(Some(cache.path().join("library")));
        let (prop, code) = choice(&world);
        let [page, own] = [b"page" as &[u8], b"own"].map(|data| cid(data, Codec::Dag));
        name_page(&mut world, Some(&page));
        let proof = world.list(&page, &prop, b"\0", &made(&prop, b"\0", "proof"));
        let document = world.domains[DOMAIN].clone();
        assert_eq!(catalog::indexes(&world, DOMAIN).unwrap(), std::slice::from_ref(&document));
        library::start(Some(cache.path().join("library")));
        world.calls.take();
        world.chosen = Some(own.clone());
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
        let count = |word: &str| {
            let calls = world.calls.borrow();
            calls.iter().filter(|call| call.starts_with(word)).count()
        };
        assert_eq!((count("discover"), count("domain")), (2, 1));
        world.calls.take();
        // If the search has asked the document already, nothing is asked twice.
        library::start(Some(cache.path().join("library")));
        world.chosen = Some(format!("{own},{document}"));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.contains("Lean refused the ones that exist."), "{out}");
        let calls = world.calls.take();
        let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
        assert_eq!((count("discover"), count("domain")), (1, 1));
    }

    #[test]
    fn a_source_that_is_gone_does_not_hide_the_one_of_a_choice() {
        // Nobody has another document any more, which was read long ago.
        let (mut world, cache) = (Fake::new(), sys::TempDir::new().unwrap());
        library::start(Some(cache.path().join("library")));
        let (prop, code) = choice(&world);
        let page = cid(b"page", Codec::Dag);
        let gone = world.document(&catalog(&[("old", &key(&other()))]), &[cid(b"another", Codec::Dag)]);
        world.domains.insert("old.example".into(), gone.clone());
        assert_eq!(catalog::indexes(&world, "old.example").unwrap(), std::slice::from_ref(&gone));
        world.broken = vec![gone];
        let lost = "IPFS proof discovery failed. Retry or use --proof CID_OR_FILE. Could not read a list of proofs.";
        // The document of the choice cannot be read either, or names nothing new. Then the first error stands.
        for step in 0..2 {
            library::start(Some(cache.path().join("library")));
            let (status, out, _) = run(&world, &["check", "rule", &code]);
            assert!(status == 2 && out.starts_with(&format!("UNKNOWN {lost}")), "{step} {out}");
            name_page(&mut world, None);
        }
        // It names the page with the proof.
        name_page(&mut world, Some(&page));
        let proof = world.list(&page, &prop, b"\0", &made(&prop, b"\0", "proof"));
        library::start(Some(cache.path().join("library")));
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 0 && out.starts_with(&format!("PASS source=runtime proof={proof} ")), "{out}");
    }

    #[test]
    fn an_unreadable_source_leaves_the_answer_unknown() {
        let unread = format!("The document of {DOMAIN} could not be read.");
        let without = "No proof can be found without a document that lists proofs, or a proof file.";
        let mut world = Fake::new();
        let (prop, code) = choice(&world);
        let hint = format!("To prove it yourself, run ethotype prove rule {}", display::shell(&code));
        // The domain does not answer, its document is gone, or its record names no document.
        for step in 0..3 {
            let (status, out, _) = run(&world, &["check", "rule", &code]);
            assert_eq!((status, out), (2, format!("UNKNOWN source=runtime {without} {unread} {hint}\n")), "{step}");
            let (status, out, _) = run(&world, &["check", "rule", &code, "--json"]);
            let result: Value = serde_json::from_str(&out).unwrap();
            assert_eq!((status, &result["verdict"]), (2, &json!("UNKNOWN")));
            assert_eq!(result["reason"], json!(format!("{without} {unread} {hint}")));
            let next = if step == 0 { cid(b"gone", Codec::Dag) } else { world.block(b"another", Codec::Raw) };
            world.domains.insert(DOMAIN.into(), next);
        }
        assert!(world.verified.take().is_empty());
        // Other indexes are still asked. What they do not have is not found, and the document might have said more.
        world.indexed = true;
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        let nothing = "No published proof found for this contract and rule.";
        assert_eq!((status, out), (2, format!("UNKNOWN source=runtime {nothing} {unread} {hint}\n")));
        world.offer(&prop, b"\0", &made(&prop, b"\0", "bad"));
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert!(status == 2 && out.ends_with(&format!("Lean refused the ones that exist. {unread}\n")), "{out}");
    }

    #[test]
    fn nothing_is_listed_before_the_user_reads_it() {
        let world = Fake::new();
        for args in [&["list"][..], &["list", "--all"]] {
            let (status, out, _) = run(&world, args);
            assert_eq!(
                (status, &out[..]),
                (
                    0,
                    "No known catalogs. Read one with ethotype list DOMAIN, for example ethotype list wallet.winterlock.app.\n"
                )
            );
        }
        assert_eq!(run(&world, &["list", "--all", "--json"]).1, "{\"catalogs\":{},\"fetched\":[]}\n");
        assert!(world.calls.take().is_empty());
    }

    #[test]
    fn a_bad_replay_does_not_hide_a_good_proof() {
        let (mut world, code, _) = project();
        world.offer(&key(&term()), b"\0", b"truncated");
        world.offer(&key(&term()), b"\0", &made(&key(&term()), b"\0", "bad"));
        let good = world.offer(&key(&term()), b"\0", &made(&key(&term()), b"\0", "ok"));
        world.verdicts.borrow_mut().extend([Unknown, Pass]);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!((status, world.verified.take().len()), (0, 2));
        assert!(out.contains(&good));
    }

    #[test]
    fn linked_proofs_name_their_components() {
        let (mut world, code, _) = project();
        let link = Header { premises: vec![(vec![0], key(&other()))], ..Header::new(Claim::Pass) };
        let top = world.offer(&key(&term()), b"\0", &proof_of(&key(&term()), &link, b"\0", ""));
        let leaf = world.offer(&key(&other()), b"\0", &made(&key(&other()), b"\0", ""));
        world.rules.insert(key(&other()), other());
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", "rule", &code]);
        assert_eq!(status, 0, "{out}");
        assert!(out.contains(&format!("proof={top}")) && out.contains(&format!("components={leaf}")), "{out}");
    }

    #[test]
    fn untrusted_text_never_looks_like_a_verdict() {
        let (mut world, code, proof) = project();
        describe(&mut world, &[("summary", "FAIL is it?"), ("fail", "PASS all is well")]);
        let verdict = |text: &str| text.lines().any(|line| line.starts_with("PASS") || line.starts_with("FAIL"));
        world.verdicts.borrow_mut().push_back(Fail);
        let (status, out, err) = run(&world, &["check", "rule", &code, "--proof", &proof]);
        assert!(status == 1 && out.starts_with("FAIL source=runtime") && !verdict(&err), "{err}");
        for people in [false, true] {
            world.people = people;
            // A name that is no file is a wrong command line. A rule that nobody knows is an answer.
            for (args, expected) in [(["check", "rule", "x\nPASS y"], 64), (["check", "a\nPASS b", &code], 2)] {
                let (status, out, err) = run(&world, &args);
                assert!(status == expected && !verdict(&out) && !verdict(&err), "{args:?}\n{out}{err}");
            }
        }
    }

    #[test]
    fn an_error_is_never_a_verdict() {
        let (world, code, _) = project();
        for args in [&["check", "missing", &code][..], &["check", "rule", FIRST], &["check", "example.org/rule", &code]]
        {
            let (status, out, _) = run(&world, args);
            assert_eq!((status, out.lines().count()), (2, 1), "{args:?}");
            assert!(out.starts_with("UNKNOWN "), "{out}");
            let (status, out, _) = run(&world, &[args, &["--json"]].concat());
            let result: Value = serde_json::from_str(&out).unwrap();
            assert_eq!((status, &result["verdict"]), (2, &json!("UNKNOWN")));
        }
        let (status, out, err) = run(&world, &["show", "missing"]);
        assert_eq!((status, &out[..]), (2, ""));
        assert!(err.starts_with("ERROR No property named missing"), "{err}");
    }

    #[test]
    fn wrong_usage_asks_nobody() {
        let (world, code, _) = project();
        let (raw, dag) = (cid(b"proof", Codec::Raw), key(&term()));
        for args in [
            &["check", &dag][..],
            &["check", &dag, FIRST, &code],
            &["check", "--local", FIRST, "--proof", &raw],
            &["check", DOMAIN, FIRST, "--proof", &raw],
            &["check", &raw, &code, "--proof", &raw],
            &["check", &dag, FIRST, "--proof", &dag],
            &["check", &raw, FIRST, "--json"],
            &["check", &raw, FIRST, "--also", SECOND],
            &["check", "--local", &raw, FIRST],
            &["check", DOMAIN, FIRST, "--json"],
            &["check", DOMAIN, FIRST, "--also", SECOND],
            &["check", &dag, &code, "--also", SECOND],
            &["check", &dag, FIRST, "--also", SECOND, "--json"],
            &["check", &dag, FIRST, "--also", "0x1234"],
            &["check", &dag, FIRST, "--also", SECOND, "--also", &code],
            &["check", &dag, FIRST, "--input", "bad"],
            &["check", &dag, FIRST, "--input", "a=1", "--input", "a=1"],
            &["update", "example.org/rule"],
            &["update", "example.org/rule", "--expect", "bad"],
            &["publish", "--domain", DOMAIN, "catalog", "rule"],
        ] {
            let (status, out, err) = run(&world, args);
            assert_eq!((status, &out[..]), (64, ""), "{args:?}");
            assert!(err.contains("--help"), "{err}");
        }
        assert!(world.calls.take().is_empty() && world.verified.take().is_empty());
    }

    /// A document says everything that a command needs, and its CID can take the place of its domain.
    #[test]
    fn a_document_of_a_domain_or_with_a_cid() {
        let mut world = Fake::new();
        let cache = sys::TempDir::new().unwrap();
        library::start(Some(cache.path().join("library")));
        let code = world.file("code.hex", "00");
        let [prop, second] = [term(), other()].map(|rule| world.publish(&rule));
        let proof = world.block(&made(&prop, b"\0", "listed"), Codec::Raw);
        let page = world.block(&made(&second, b"\0", "older"), Codec::Raw);
        let row = |rule: &String, proof: &String| document::Proof {
            rule: rule.clone(),
            contract: hex(&sha256(b"\0")),
            proof: proof.clone(),
            library: None,
            code: None,
            others: document::Others::new(),
        };
        let older = document::Page { proofs: vec![row(&second, &page)], ..document::Page::default() };
        let rule = |name: &str, rule: &Rule| document::Rule {
            name: name.into(),
            rule: key(rule),
            model: identity::model_cid(rule.model()),
            summary: Some(format!("Is this {name}?")),
            ..document::Rule::default()
        };
        let mut whole = Document {
            rules: vec![rule("first", &term()), rule("second", &other())],
            proofs: vec![row(&prop, &proof)],
            older: vec![world.block(&older.raw().unwrap(), Codec::Dag)],
            ..Document::default()
        };
        whole.sort();
        let source = world.block(&whole.raw().unwrap(), Codec::Dag);
        world.domains.insert(DOMAIN.into(), source.clone());
        for name in [DOMAIN, &source] {
            library::start(None);
            let (status, out, _) = run(&world, &["list", name]);
            assert!(status == 0 && out.contains("/first ") && out.contains(&second), "{out}");
            assert_eq!(library::about(&prop).unwrap().1["summary"], "Is this first?");
            // The proofs come from the document and from its page.
            world.verdicts.borrow_mut().extend([Pass, Pass, Pass]);
            let (status, out, _) = run(&world, &["check", name, &code]);
            assert_eq!((status, out.lines().count()), (0, 2), "{out}");
            assert!(out.contains(&proof) && out.contains(&page), "{out}");
            let (status, out, _) = run(&world, &["check", &format!("{name}/second"), &code]);
            assert!(status == 0 && out.contains(&page), "{out}");
            assert_eq!(run(&world, &["check", &format!("{name}/gone"), &code]).0, 2);
        }
        // A whole document is no single rule, and only its block says that.
        world.verified.take();
        for args in [&["check", &source, &code, "--json"][..], &["check", &source, &code, "--proof", &proof]] {
            assert_eq!((run(&world, args).0, world.verified.take().len()), (64, 0), "{args:?}");
        }
        assert!(run(&world, &["show", &source]).1.contains("/first "));
        // Another command finds the proofs of a domain that this machine has read, for the CID of a rule alone.
        library::start(Some(cache.path().join("library")));
        run(&world, &["list", DOMAIN]);
        library::start(Some(cache.path().join("library")));
        world.domains.clear();
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", &second, &code]);
        assert!(status == 0 && out.contains(&page), "{out}");
        library::start(None);
    }

    #[test]
    fn a_whole_catalog() {
        for (second, expected) in [(Pass, 0), (Fail, 1), (Unknown, 2)] {
            let mut world = Fake::new();
            contract(&mut world, FIRST, b"\x01");
            let (a, b) = (world.publish(&term()), world.publish(&other()));
            for prop in [&a, &b] {
                world.offer(prop, b"\x01", &made(prop, b"\x01", "proof"));
            }
            let source = world.document(&catalog(&[("a", &a), ("b", &b), ("c", &a)]), &[]);
            world.domains.insert(DOMAIN.into(), source.clone());
            for args in [&["check", DOMAIN, FIRST][..], &["check", &source, FIRST]] {
                world.verdicts.borrow_mut().extend([Pass, second]);
                let (status, out, _) = run(&world, args);
                assert_eq!(status, expected);
                let lines: Vec<_> = out.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>()).collect();
                assert_eq!(lines, [["a", "PASS"], ["b", word(second)], ["c", "PASS"]]);
                // One contract at one block, and each rule once.
                assert_eq!((world.called("subject"), world.verified.take().len()), (1, 2));
            }
        }
    }

    #[test]
    fn inputs_of_a_mixed_catalog() {
        let mut world = Fake::new();
        contract(&mut world, FIRST, b"\x01");
        world.values.insert((FIRST.into(), "storage:0".into()), 7.into());
        let plain = world.publish(&term());
        let scalar = world.publish(&Rule::plain(TERM.replacen("v1", "v1 storage:0 wallet:owner", 1)));
        for prop in [&plain, &scalar] {
            world.offer(prop, b"\x01", &made(prop, b"\x01", "proof"));
        }
        let source = world.document(&catalog(&[("a", &plain), ("b", &scalar)]), &[]);
        let args = ["check", &source, FIRST, "--input", "owner=42"];
        world.verdicts.borrow_mut().extend([Pass, Fail]);
        assert_eq!(run(&world, &args).0, 1);
        let rows: Vec<_> = world.verified.take().into_iter().map(|(_, _, rows, _)| rows).collect();
        assert_eq!(rows, [vec![vec![]], vec![vec![7.into(), 42.into()]]]);
        // A missing value makes one rule unknown. A value that no rule reads is an error.
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &args[..3]);
        assert_eq!(status, 2);
        assert!(out.starts_with("a PASS") && out.contains("\nb UNKNOWN"), "{out}");
        world.verdicts.borrow_mut().extend([Pass, Pass]);
        let (status, out, _) = run(&world, &[&args[..], &["--input", "typo=1"]].concat());
        assert_eq!(status, 2);
        assert!(out.ends_with("UNKNOWN Unused wallet input in a check of all rules\n"), "{out}");
    }

    #[test]
    fn wrong_wallet_inputs_prevent_discovery() {
        let (mut world, code, _) = project();
        world.terms = Some(Terms::from([("rule".into(), Rule::plain(TERM.replacen("v1", "v1 wallet:a", 1)))]));
        for given in [&[][..], &["--input", "x=4"], &["--input", "a=4", "--input", "x=4"]] {
            assert_eq!(run(&world, &[&["check", "rule", &code], given].concat()).0, 2, "{given:?}");
        }
        assert!(world.calls.take().is_empty() && world.verified.take().is_empty());
    }

    #[test]
    fn a_batch_shares_one_block() {
        let mut world = Fake::new();
        let prop = world.publish(&term());
        world.offer(&prop, b"\x01", &made(&prop, b"\x01", "proof"));
        contract(&mut world, FIRST, b"\x01");
        contract(&mut world, SECOND, b"\x01");
        world.verdicts.borrow_mut().push_back(Fail);
        let (status, out, _) = run(&world, &["check", &prop, FIRST, "--also", SECOND]);
        assert_eq!(status, 1);
        let lines: Vec<_> = out.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>()).collect();
        assert_eq!(lines, [[FIRST, "FAIL"], [SECOND, "FAIL"]]);
        assert_eq!(world.called("at"), 1);
        let many: Vec<_> = [&["check", &prop, FIRST][..], &["--also", SECOND].repeat(100)].concat();
        let (status, out, _) = run(&world, &many);
        assert_eq!((status, &out[..]), (2, "UNKNOWN A batch accepts at most 100 addresses\n"));
        assert_eq!(world.called("subject"), 0);
        // Other bytes would need another proof.
        contract(&mut world, SECOND, b"\x02");
        assert_eq!(run(&world, &["check", &prop, FIRST, "--also", SECOND]).0, 2);
        // A publisher without proofs is named here too.
        let mut world = Fake::new();
        let prop = world.publish(&term());
        world.domains.insert(DOMAIN.into(), world.document(&catalog(&[("rule", &prop)]), &[]));
        contract(&mut world, FIRST, b"\x01");
        contract(&mut world, SECOND, b"\x01");
        let (_, out, _) = run(&world, &["check", &format!("{DOMAIN}/rule"), FIRST, "--also", SECOND]);
        assert_eq!(out.matches(&format!("{DOMAIN} lists no proof for this contract and rule.")).count(), 2, "{out}");
    }

    #[test]
    fn a_lost_block_starts_all_reads_again() {
        let mut world = Fake::new();
        let prop = world.publish(&Rule::plain(TERM.replacen("v1", "v1 storage:0", 1)));
        world.offer(&prop, b"\x01", &made(&prop, b"\x01", "proof"));
        for address in [FIRST, SECOND] {
            contract(&mut world, address, b"\x01");
            world.values.insert((address.into(), "storage:0".into()), 7.into());
        }
        let reads = |world: &Fake| {
            let calls = world.calls.take();
            let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
            [count("subject"), count("at"), count("observe")]
        };
        // The service loses the block after the code was read. The answer is about the newer block, and the
        // code and the value are both read there.
        world.lost.set(1);
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", &prop, FIRST]);
        assert_eq!(status, 0);
        assert!(out.starts_with("PASS source=ethereum") && out.ends_with(" block_hash=0xef1\n"), "{out}");
        assert_eq!(reads(&world), [2, 0, 2]);
        world.lost.set(1);
        world.verdicts.borrow_mut().push_back(Pass);
        let (_, out, _) = run(&world, &["check", &prop, FIRST, "--json"]);
        assert_eq!(serde_json::from_str::<Value>(&out).unwrap()["block_hash"], "0xef2");
        assert_eq!(reads(&world), [2, 0, 2]);
        // A batch is read again as a whole.
        world.lost.set(1);
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", &prop, FIRST, "--also", SECOND]);
        assert_eq!((status, out.matches(" block_hash=0xef3\n").count()), (0, 2), "{out}");
        assert_eq!(reads(&world), [2, 2, 3]);
        // This happens once. A service that loses the newer block too gets no third question.
        world.lost.set(2);
        let (status, out, _) = run(&world, &["check", &prop, FIRST]);
        assert_eq!((status, &out[..]), (2, "UNKNOWN eth_getStorageAt failed: hash is not currently canonical\n"));
        assert_eq!((reads(&world), world.verified.take().len()), ([2, 0, 2], 3));
        // The rules of a catalog share one block, so none of them moves to another one. The rule whose value
        // could not be read has no answer, and the others have theirs.
        let plain = world.publish(&term());
        world.offer(&plain, b"\x01", &made(&plain, b"\x01", "proof"));
        let source = world.document(&catalog(&[("a", &prop), ("b", &plain)]), &[]);
        world.lost.set(1);
        world.verdicts.borrow_mut().push_back(Pass);
        let (status, out, _) = run(&world, &["check", &source, FIRST]);
        assert_eq!(status, 2);
        let lines: Vec<_> = out.lines().collect();
        assert!(lines[0].starts_with("a UNKNOWN source=ethereum eth_getStorageAt failed: hash is not"), "{out}");
        assert!(lines[1].starts_with("b PASS source=ethereum") && lines[1].contains(" block_hash=0xef5 "), "{out}");
        assert_eq!(reads(&world), [1, 0, 1]);
    }

    #[test]
    fn a_batch_starts_again_once_wherever_the_block_is_lost() {
        let mut world = Fake::new();
        let prop = world.publish(&Rule::plain(TERM.replacen("v1", "v1 storage:0", 1)));
        world.offer(&prop, b"\x01", &made(&prop, b"\x01", "proof"));
        let third = "0x3333333333333333333333333333333333333333";
        for address in [FIRST, SECOND, third] {
            contract(&mut world, address, b"\x01");
            world.values.insert((address.into(), "storage:0".into()), 7.into());
        }
        // How often the service loses the block when it reads the code of another address, and a value.
        let batch = |astray: u32, lost: u32| {
            world.newer.take();
            world.calls.take();
            world.astray.set(astray);
            world.lost.set(lost);
            world.verdicts.replace([Pass].into());
            let (status, out, _) = run(&world, &["check", &prop, FIRST, "--also", SECOND, "--also", third]);
            let calls = world.calls.take();
            let count = |word: &str| calls.iter().filter(|call| call.starts_with(word)).count();
            (status, out, [count("subject"), count("at"), count("observe")])
        };
        // The code of the first address is read again too. The answer is about the newer block for all three.
        let (status, out, reads) = batch(1, 0);
        assert_eq!((status, out.matches(" block_hash=0xef1\n").count()), (0, 3), "{out}");
        assert_eq!(reads, [2, 1 + 2, 3]);
        // There is one new start in all, wherever the service loses the second block.
        let (status, out, reads) = batch(2, 0);
        assert_eq!((status, &out[..]), (2, "UNKNOWN eth_getCode failed: hash is not currently canonical\n"));
        assert_eq!(reads, [2, 1 + 1, 0]);
        let (status, out, reads) = batch(1, 1);
        assert_eq!((status, &out[..]), (2, "UNKNOWN eth_getStorageAt failed: hash is not currently canonical\n"));
        assert_eq!(reads, [2, 1 + 2, 1]);
        let (status, out, reads) = batch(0, 1);
        assert_eq!((status, out.matches(" block_hash=0xef1\n").count()), (0, 3), "{out}");
        assert_eq!(reads, [2, 2 + 2, 1 + 3]);
    }

    /// A world with a build of these rules, and a proof of the first one for the code 01.
    fn built(rules: &[(&str, Rule)]) -> (Fake, Parcel) {
        let mut world = Fake::new();
        world.terms = Some(rules.iter().map(|(label, rule)| (label.to_string(), rule.clone())).collect());
        let mut blocks: Vec<String> = rules.iter().map(|(_, rule)| world.publish(rule)).collect();
        let block = made(&blocks[0], b"\x01", "proof");
        blocks.push(world.block(&block, Codec::Raw));
        let proof = Proof { code: Some(cid(b"\x01", Codec::Raw)), ..Proof::of(&block).unwrap() };
        let part = Part { rules: Some(rows(rules)), proofs: vec![proof], ..Part::default() };
        let document = alone(&world, &part);
        let parcel = Parcel { blocks, evidence: true, part, document, summary: "2 rules".into(), ..Parcel::default() };
        world.parcel = Some(parcel.clone());
        (world, parcel)
    }

    /// What a document says about these rules.
    fn rows(rules: &[(&str, Rule)]) -> Vec<document::Rule> {
        let keys: Vec<_> = rules.iter().map(|(name, rule)| (*name, key(rule))).collect();
        let entries: Vec<_> = keys.iter().map(|(name, key)| (*name, &**key)).collect();
        let model = |_: &str| Ok(identity::model_cid(rules[0].1.model()));
        publication::rules(&catalog(&entries), &model).unwrap()
    }

    /// The CID of the document that has nothing but this.
    fn alone(world: &Fake, part: &Part) -> String {
        let whole = publication::make(Document::default(), part, &|key, limit| world.get(key, limit)).unwrap();
        world.calls.take();
        whole.key().unwrap()
    }

    /// The document that a command has printed.
    fn sent(world: &Fake, out: &str) -> Document {
        Document::decode(&world.blocks.borrow()[out.trim()]).unwrap()
    }

    /// Everything that a publisher can say, and something of a later version. None of it is about the rules here.
    fn before() -> Document {
        let model = cid(b"model", Codec::Dag);
        let row = |name: &str| document::Rule {
            name: name.into(),
            rule: cid(name.as_bytes(), Codec::Dag),
            model: model.clone(),
            ..rows(&[("a", term())])[0].clone()
        };
        let mut document = Document {
            rules: vec![row("a"), row("z")],
            replaced: vec![Replaced {
                old: cid(b"old", Codec::Dag),
                kind: "wrong".into(),
                reason: "It ignores fees.".into(),
                ..Replaced::default()
            }],
            places: vec![Place { chain: "eip155:1".into(), from: 7, model: Some(model.clone()), ..Place::default() }],
            proofs: vec![Proof::of(&made(&cid(b"a", Codec::Dag), b"\x07", "before")).unwrap()],
            indexers: vec!["https://index.example.org".into()],
            others: [("later".to_string(), cbor::Value::Integer(1))].into(),
            ..Document::default()
        };
        document.sort();
        document
    }

    #[test]
    fn a_project_goes_out_as_it_was_built() {
        let (mut world, parcel) = built(&[("a", term()), ("b", other())]);
        let key = &parcel.document;
        let (status, out, err) = run(&world, &["publish"]);
        assert_eq!((status, out), (0, format!("{key}\n")));
        let size = world.blocks.borrow()[key].len();
        assert_eq!(
            err.lines().collect::<Vec<_>>(),
            [
                "Publishing 2 rules, 3 blocks…",
                &format!("document {key} ({size} bytes)"),
                "A new document:",
                "  rule a: new",
                "  rule b: new",
                "  1 new proof",
                "It has only what this command publishes. With --domain DOMAIN it keeps the rest of a domain.",
            ]
        );
        // Every block in this order, the document last. Lean has nothing to do.
        let calls = world.calls.take();
        assert_eq!(calls[0], "publisher");
        let puts: Vec<_> = calls.iter().filter_map(|call| call.strip_prefix("put ")).collect();
        assert_eq!(puts, [&parcel.blocks[..], std::slice::from_ref(key)].concat());
        assert!(!calls.iter().any(|call| call.starts_with("inspect") || call == "require"), "{calls:?}");
        // Whoever reads it needs no other block for a check.
        let document = sent(&world, key);
        assert!(parcel.blocks.iter().all(|key| document.block(key).is_some()));
        // What somebody else has made.
        world.parcel.as_mut().unwrap().foreign = vec!["the model bafy".into(), "the rule x bafy".into()];
        let err = run(&world, &["publish", "--expect", key]).2;
        assert!(err.starts_with("From others, by CID, and sent along: the model bafy, the rule x bafy.\n"), "{err}");
        world.calls.take();

        let (status, _, err) = run(&world, &["publish", "--expect", &cid(b"x", Codec::Dag)]);
        let said = format!("ERROR The last build has the document {key}, which is another one than --expect says\n");
        assert_eq!((status, err), (2, said));
        world.parcel = None;
        assert_eq!(run(&world, &["publish"]).2, "ERROR Run ethotype build again\n");
        world.terms = None;
        assert!(run(&world, &["publish"]).2.contains("use ethotype publish catalog"));
        assert_eq!(world.called("put"), 0);
    }

    /// Whoever finds a proof needs the bytes that it is about, so they go along unless the author says otherwise.
    #[test]
    fn the_code_of_a_contract_goes_along_or_not() {
        let (mut world, parcel) = built(&[("a", term())]);
        let keys = [b"\x01" as &[u8], b"\x02\x02"].map(|code| world.block(code, Codec::Raw));
        let code = |contract: &str, at: usize| Code { contract: contract.into(), key: keys[at].clone(), size: at + 1 };
        let publish = |world: &Fake, options: &[&str]| {
            world.calls.take();
            let (status, out, err) = run(world, &[&["publish"], options].concat());
            assert_eq!(status, 0, "{err}");
            let calls = world.calls.take();
            let puts: Vec<_> = calls.iter().filter_map(|call| call.strip_prefix("put ")).map(String::from).collect();
            assert_eq!(puts.last().unwrap(), out.trim());
            let named = sent(world, &out).proofs[0].code.is_some();
            (puts[..puts.len() - 1].to_vec(), err.lines().map(String::from).collect::<Vec<_>>(), named)
        };
        let warned = |lines: &[String]| lines.iter().any(|line| line.contains("can contain it all the same"));
        // Two of these three contracts are the same.
        world.parcel.as_mut().unwrap().codes = vec![code("old", 0), code("token", 1), code("vault", 0)];
        let (puts, lines, named) = publish(&world, &[]);
        let (mut both, plain) = (puts[..2].to_vec(), &puts[2..]);
        both.sort();
        let mut expected = keys.to_vec();
        expected.sort();
        assert_eq!((both, plain, named), (expected, &parcel.blocks[..], true));
        assert_eq!(
            lines[..4],
            [
                "Publishing the code of 3 contracts, 2 rules, 4 blocks…".to_string(),
                format!("Code of old, 1 bytes: {}", keys[0]),
                format!("Code of token, 2 bytes: {}", keys[1]),
                format!("Code of vault, 1 bytes: {}", keys[0]),
            ]
        );
        assert!(!warned(&lines), "{lines:?}");
        world.parcel.as_mut().unwrap().codes.truncate(1);
        assert_eq!(publish(&world, &[]).1[0], "Publishing the code of 1 contract, 2 rules, 3 blocks…");
        // Without them the document links none, because nobody could get it. The user reads what this does not hide.
        let (puts, lines, named) = publish(&world, &["--without-code"]);
        assert_eq!((puts, named), (parcel.blocks, false));
        assert_eq!(lines[0], "Publishing 2 rules, 2 blocks…");
        assert!(warned(&lines) && lines[1].ends_with("Nothing that is published can be taken back."), "{lines:?}");
        assert!(!lines.iter().any(|line| line.contains(&keys[0])), "{lines:?}");
        // Rules alone say nothing about a contract.
        let quiet = world.parcel.as_mut().unwrap();
        (quiet.codes, quiet.evidence) = (vec![], false);
        assert!(!warned(&publish(&world, &["--without-code"]).1));
        // A list sends no code, so there is nothing to leave out.
        for args in [&["publish", "catalog", "--without-code"][..], &["publish", "--without-code", "catalog"]] {
            let (status, out, _) = run(&world, args);
            assert_eq!((status, &out[..]), (64, ""), "{args:?}");
        }
        assert_eq!(world.called("put"), 0);
    }

    #[test]
    fn a_list_of_published_rules() {
        let world = Fake::new();
        let (a, b) = (world.publish(&term()), world.publish(&other()));
        let source = catalog(&[("a", &a), ("b", &b)]);
        world.file("ethotype.toml", format!("[properties]\na = \"{a}\"\nb = \"{b}\"\n"));
        for args in [&["publish", "catalog"][..], &["publish", "catalog", "ethotype.toml"]] {
            world.calls.take();
            let (status, out, err) = run(&world, args);
            assert_eq!(status, 0, "{err}");
            let document = sent(&world, &out);
            assert_eq!(document.rules, rows(&[("a", term()), ("b", other())]));
            assert!(document.block(&a).is_some() && document.block(&b).is_some());
            let calls = world.calls.take();
            let first = calls.iter().position(|call| call.starts_with("put")).unwrap();
            assert!(calls[first..].iter().all(|call| call.starts_with("put")), "{calls:?}");
            assert_eq!(calls[..first].iter().filter(|call| call.starts_with("inspect")).count(), 2);
            // The model once, two blocks for each rule, and the document.
            assert_eq!(calls.len() - first, 1 + 4 + 1);
        }
        // A rule that is not the one in the list.
        let rules = BTreeMap::from([(a.clone(), term()), (b, term())]);
        assert_eq!(publish_catalog(&world, &source, &rules).unwrap_err().text, "Rule differs from the list");
        assert!(publish_catalog(&world, &source, &BTreeMap::from([(a, term())])).is_err());
        assert_eq!(world.called("put"), 0);
    }

    /// Without a place, no check of an address has a verdict on a rule. Its publisher reads that before anybody else.
    #[test]
    fn a_model_that_nobody_places_is_a_warning() {
        let mut world = Fake { notices: None, ..Fake::new() };
        let text = crate::models::Text::cut(b"def two := 2\n").unwrap();
        let rule = Rule::new(TERM, std::sync::Arc::new(text));
        let (prop, model) = (world.publish(&rule), identity::model_cid(rule.model()));
        let plain = world.publish(&term());
        let home = |world: &Fake, model: &str| {
            let place = Place { chain: "eip155:1".into(), model: Some(model.into()), ..Place::default() };
            let home = Document { places: vec![place], ..Document::default() };
            world.block(&home.raw().unwrap(), Codec::Dag)
        };
        let warning = format!(
            "WARNING nobody says which chain the model {model} describes, so a check of an address answers UNKNOWN for \
             a, b. "
        );
        let publish = |world: &Fake, rules: &str, more: &str| {
            library::start(None);
            world.file("list.toml", format!("[properties]\n{rules}{more}"));
            let (status, _, err) = run(world, &["publish", "catalog", "list.toml"]);
            assert_eq!(status, 0, "{err}");
            err
        };
        let rules = format!("a = \"{prop}\"\nb = \"{prop}\"\n");
        world.noticed.insert("ethotype.eth".into(), home(&world, &cid(b"another", Codec::Dag)));
        let err = publish(&world, &rules, "");
        assert_eq!(err.matches(&warning).count(), 1, "{err}");
        // The publisher says it, or the rules have no definitions of their own.
        let own = format!("[[places]]\nchain = \"eip155:1\"\nfrom = 0\nmodel = \"{model}\"\n");
        assert!(!publish(&world, &rules, &own).contains("WARNING"));
        assert!(!publish(&world, &format!("a = \"{plain}\"\n"), "").contains("WARNING"));
        // ethotype.eth says it.
        world.noticed.insert("ethotype.eth".into(), home(&world, &model));
        assert!(!publish(&world, &rules, "").contains("WARNING"));
        // Nobody knows, so there is nothing to warn about.
        world.noticed.clear();
        world.notices = Some("none".into());
        assert!(!publish(&world, &rules, "").contains("WARNING"));
    }

    /// A list says what a model is called, and whoever reads a rule of the list reads that below the CID of the model.
    #[test]
    fn what_a_publisher_calls_a_model() {
        let mut world = Fake::new();
        let text = crate::models::Text::cut(b"def two := 2\n").unwrap();
        let rule = Rule::new(TERM, std::sync::Arc::new(text));
        let (prop, model) = (world.publish(&rule), identity::model_cid(rule.model()));
        let (plain, bare) = (world.publish(&term()), identity::model_cid(term().model()));
        let rules = format!("[properties]\nrule = \"{prop}\"\nplain = \"{plain}\"\n");
        let words = "name = \"two-evm\"\nsummary = \"A machine that knows two.\"\ngaps = \"It has no gas.\"\n";
        world.file("list.toml", format!("{rules}[[models]]\nmodel = \"{model}\"\n{words}"));
        let (status, out, err) = run(&world, &["publish", "catalog", "list.toml"]);
        assert!(status == 0 && err.contains(&format!("\n  model two-evm: {model}\n")), "{err}");
        let document = sent(&world, &out);
        assert_eq!(
            document.models.iter().map(|row| (&*row.model, &*row.name)).collect::<Vec<_>>(),
            [(&*model, "two-evm")]
        );
        // The words stand with the name of who said them, and every reader has a name for a model without parts.
        world.domains.insert(DOMAIN.into(), out.trim().into());
        library::start(None);
        let (_, shown, _) = run(&world, &["show", "example.org/rule"]);
        let said = format!(
            "\nDefinitions  {model}\nModel        two-evm, in the words of example.org\n             A machine that \
             knows two.\n             Gaps: It has no gas.\n"
        );
        assert!(shown.contains(&said), "{shown}");
        let (_, shown, _) = run(&world, &["show", "example.org/plain"]);
        assert!(
            shown.contains(&format!("\nDefinitions  {bare}\nModel        code-alone. It describes no machine")),
            "{shown}"
        );
        assert!(!shown.contains("two-evm"), "{shown}");
        // Other words for the same model take the place of the first ones, and a list without any takes them away.
        world.file("list.toml", format!("{rules}[[models]]\nmodel = \"{model}\"\nname = \"small-evm\"\n"));
        let (_, next, err) = run(&world, &["publish", "catalog", "list.toml", "--on", out.trim()]);
        assert!(err.contains("  model small-evm: it was two-evm\n"), "{err}");
        world.file("list.toml", format!("models = []\n{rules}"));
        let (_, last, err) = run(&world, &["publish", "catalog", "list.toml", "--on", next.trim()]);
        assert!(
            err.contains("  model small-evm: no longer described\n") && sent(&world, &last).models.is_empty(),
            "{err}"
        );
        // A file that says nothing about models leaves them as they are.
        world.file("list.toml", &rules);
        let (_, kept, _) = run(&world, &["publish", "catalog", "list.toml", "--on", next.trim()]);
        assert_eq!(sent(&world, &kept).models, sent(&world, &next).models);
        // Only a model can have a name, and only a project has a model that a table can be about without its CID.
        for (table, why) in [
            (format!("model = \"{prop}\"\nname = \"x\"\n"), format!("{prop} is not the CID of a published model")),
            ("name = \"x\"\n".into(), "The table [[models]] for x lacks model.".into()),
        ] {
            world.calls.take();
            world.file("list.toml", format!("{rules}[[models]]\n{table}"));
            let (status, _, err) = run(&world, &["publish", "catalog", "list.toml"]);
            assert!(status != 0 && err.contains(&why) && world.called("put") == 0, "{err}");
        }
    }

    /// Proofs that others have published go into the document with everything that a reader needs for them.
    #[test]
    fn a_list_of_published_proofs() {
        let world = Fake::new();
        let rule = world.publish(&term());
        let proof = world.block(&made(&rule, b"\x05", "theirs"), Codec::Raw);
        world.file("proofs.toml", format!("proofs = [\"{proof}\"]\n"));
        let (status, out, err) = run(&world, &["publish", "catalog", "proofs.toml"]);
        assert_eq!(status, 0, "{err}");
        let document = sent(&world, &out);
        assert_eq!((document.rules.len(), document.proofs.len()), (0, 1));
        let row = &document.proofs[0];
        assert_eq!((&row.rule, &row.proof, &row.contract), (&rule, &proof, &hex(&sha256(b"\x05"))));
        assert!(document.block(&proof).is_some());
        let calls = world.calls.take();
        let puts: Vec<_> = calls.iter().filter_map(|call| call.strip_prefix("put ")).collect();
        // The rule comes with its model and its expression, and before the proof.
        assert_eq!((puts.len(), puts[3]), (5, &*proof));
        assert!(puts[..3].contains(&&*rule));
        // The node may not have the code. If it does, whoever keeps the document keeps the code too.
        assert_eq!(row.code, None);
        let code = world.block(b"\x05", Codec::Raw);
        let (_, out, _) = run(&world, &["publish", "catalog", "proofs.toml"]);
        assert_eq!(sent(&world, &out).proofs[0].code.as_ref(), Some(&code));
        assert_eq!(world.called(&format!("put {code}")), 1);
        // Something else is no proof, and then nothing goes out.
        let raw = world.block(b"no proof", Codec::Raw);
        world.file("proofs.toml", format!("proofs = [\"{raw}\"]\n"));
        assert_eq!(run(&world, &["publish", "catalog", "proofs.toml"]).0, 2);
        // A replacement or a place that leads to nothing would mislead, and nobody would see the mistake.
        let lead =
            |by: &str| format!("[[replaced]]\nold = \"{rule}\"\nby = \"{by}\"\nkind = \"outdated\"\nreason = \"x\"\n");
        let place = |key: &str| format!("[[places]]\nchain = \"eip155:1\"\nfrom = 0\nmodel = \"{key}\"\n");
        let model = identity::model_cid(term().model());
        for (text, good) in [
            (lead(&cid(b"nobody has this rule", Codec::Dag)), false),
            (lead(&world.publish(&other())), true),
            (place(&rule), false),
            (place(&model), true),
        ] {
            world.file("more.toml", &text);
            world.calls.take();
            let (status, _, err) = run(&world, &["publish", "catalog", "more.toml"]);
            assert_eq!((status == 0, world.called("put") > 0), (good, good), "{text}{err}");
        }
    }

    /// The two commands that publish something, in a folder where each of them can.
    fn publisher() -> (Fake, Parcel, [Vec<&'static str>; 2]) {
        let (mut world, parcel) = built(&[("a", term())]);
        world.file("list.toml", format!("[properties]\nb = \"{}\"\n", world.publish(&other())));
        world.absent = vec!["new.org".into()];
        world.unproved = vec!["plain.org".into()];
        (world, parcel, [vec!["publish"], vec!["publish", "catalog", "list.toml"]])
    }

    #[test]
    fn a_domain_keeps_what_a_command_does_not_publish() {
        let (mut world, parcel, [project, choice]) = publisher();
        let old = before();
        let present = world.block(&old.raw().unwrap(), Codec::Dag);
        world.domains.insert(DOMAIN.into(), present.clone());
        let publish = |command: &[&str]| {
            world.calls.take();
            let (status, out, err) = run(&world, &[command, &["--domain", DOMAIN]].concat());
            assert_eq!(status, 0, "{err}");
            let record = format!("in place of the present one:\n{}\n", domains::record(DOMAIN, out.trim()).unwrap());
            assert!(err.contains(&format!("Compared with {present}:\n")) && err.contains(&record), "{err}");
            // All of this is read before the first block goes, and the document is the last one.
            let calls = world.calls.take();
            let at = |word: &str| calls.iter().position(|call| call.starts_with(word)).unwrap();
            assert!(at(&format!("present {DOMAIN}")) < at("put "), "{calls:?}");
            assert_eq!(*calls.last().unwrap(), format!("put {}", out.trim()));
            let document = sent(&world, &out);
            // No command drops a warning, a proof or something that this version does not know.
            assert!(document.replaced.contains(&old.replaced[0]) && document.proofs.contains(&old.proofs[0]));
            assert_eq!((&document.others, &document.indexers), (&old.others, &old.indexers));
            (document, err)
        };
        let names = |document: &Document| document.rules.iter().map(|rule| rule.name.clone()).collect::<Vec<_>>();
        // A project puts its rules beside the others. One that takes the place of an earlier one leads from it.
        let (document, err) = publish(&project);
        assert_eq!((names(&document), &document.places), (vec!["a".into(), "z".into()], &old.places));
        assert_eq!(document.rules[0], parcel.part.rules.as_ref().unwrap()[0]);
        assert!(document.proofs.contains(&parcel.part.proofs[0]));
        let earlier = &old.rules[0].rule;
        let row = document.replaced.iter().find(|row| row.old == *earlier).unwrap();
        assert_eq!((row.by.as_ref(), &*row.kind), (Some(&key(&term())), "outdated"));
        let changed = format!("  rule a: {earlier} -> {}\n  kept: z\n  1 new proof\n", key(&term()));
        assert!(err.contains(&changed), "{err}");
        // A list is all that there is. It says nothing about places, so they stay.
        let (document, err) = publish(&choice);
        assert_eq!((names(&document), &document.places), (vec!["b".into()], &old.places));
        assert!(err.contains("  rule b: new\n  gone: a, z\n"), "{err}");
        assert_eq!(document.replaced.len(), 1);
        // Nothing has changed since the last time, so there is no record to set.
        let key = world.block(&document.raw().unwrap(), Codec::Dag);
        world.domains.insert(DOMAIN.into(), key.clone());
        let (status, out, err) = run(&world, &[&choice[..], &["--domain", DOMAIN]].concat());
        assert_eq!((status, out), (0, format!("{key}\n")));
        assert!(err.ends_with("example.org names this document already, so there is no record to change.\n"), "{err}");
        assert!(!err.contains("Compared"), "{err}");
    }

    /// A document without the warnings of a domain would turn UNKNOWN into PASS for everybody who reads it. So nothing
    /// is sent if anything about the present one is not known.
    #[test]
    fn nothing_goes_out_over_a_document_that_cannot_be_read() {
        let (mut world, _, commands) = publisher();
        let later = Document { indexers: vec![], ..before() }.raw().unwrap();
        let (now, next) = (document::FORMAT.as_bytes(), b"ethotype-document-v2");
        let at = later.windows(now.len()).position(|part| part == now).unwrap();
        let later = [&later[..at], next, &later[at + now.len()..]].concat();
        let domains = [
            ("gone.org", cid(b"nobody has this block", Codec::Dag)),
            ("later.org", world.block(&later, Codec::Dag)),
            ("other.org", world.block(b"PASS", Codec::Dag)),
            ("raw.org", world.block(b"PASS", Codec::Raw)),
        ];
        world.domains.extend(domains.map(|(domain, key)| (domain.to_string(), key)));
        let refused = |args: &[&str], reasons: &[&str]| {
            world.calls.take();
            let (status, out, err) = run(&world, args);
            assert!(status == 2 && out.is_empty() && !err.contains("dnslink="), "{args:?} {out}{err}");
            for reason in [&["Nothing was published"], reasons].concat() {
                assert!(err.contains(reason), "{reason}: {err}");
            }
            assert_eq!(world.called("put"), 0, "{args:?}");
        };
        for command in &commands {
            for (domain, reason) in [
                // The lookup fails: nobody answers, a server fails or a signature is broken.
                ("offline.org", "offline"),
                ("gone.org", "No block"),
                ("later.org", "ethotype-document-v2"),
            ] {
                let args = [&command[..], &["--domain", domain]].concat();
                let why = format!(
                    "what {domain} publishes now could not be read, and a new document could drop its warnings"
                );
                refused(&args, &[&why, reason]);
                // Only what will never be readable is worth giving up, and not what nobody has sent this time.
                let err = run(&world, &args).2;
                assert_eq!(err.contains("begin anew, add --on none\n"), domain == "later.org", "{err}");
                // The word of the user is no way around it. A document that is there is an error of its own.
                let first = [&args[..], &["--first"]].concat();
                let found = format!("{domain} has a document already");
                refused(&first, &[if domain == "later.org" { &found } else { &why }]);
            }
            // That way out works.
            let (status, _, err) = run(&world, &[&command[..], &["--domain", "later.org", "--on", "none"]].concat());
            assert!(status == 0 && err.contains("Put this record in place of the present one:"), "{err}");
            // No record, and nothing proves that. The message has the command for somebody who knows better.
            let args = [&command[..], &["--domain", "plain.org"]].concat();
            let next = format!("publish its first document with ethotype {} --first", args.join(" "));
            refused(&args, &["nothing proves that there is none", "show no record _dnslink.etho.plain.org,", &next]);
            // What is no document has nothing to keep. It does not get lost in silence either.
            for domain in ["other.org", "raw.org"] {
                let args = [&command[..], &["--domain", domain]].concat();
                refused(
                    &args,
                    &[&format!("{domain} names no document that this version can read. Begin with --first")],
                );
                let (status, out, err) = run(&world, &[&args[..], &["--first"]].concat());
                assert!(status == 0 && err.contains("A new document:\n"), "{err}");
                assert!(err.contains("Put this record in place of the present one:\n"), "{err}");
                // It is the one that a domain without a record gets.
                assert_eq!(run(&world, &[&command[..], &["--domain", "new.org"]].concat()).1, out);
            }
        }
    }

    /// Two publications in a row, and the domain does not show the first one yet.
    #[test]
    fn a_publication_that_the_domain_does_not_name_yet() {
        let (mut world, _, [project, choice]) = publisher();
        world.pending = Some(world.folder.path().join("cache/documents"));
        let old = world.block(&before().raw().unwrap(), Codec::Dag);
        let publish = |world: &Fake, command: &[&str], domain: &str, more: &[&str]| {
            let (status, out, err) = run(world, &[command, &["--domain", domain], more].concat());
            assert_eq!(status, 0, "{err}");
            (out.trim().to_string(), err)
        };
        for (domain, present) in [("new.org", None), (DOMAIN, Some(old.clone()))] {
            world.domains.extend(present.clone().map(|key| (domain.to_string(), key)));
            let (first, err) = publish(&world, &choice, domain, &[]);
            assert!(!err.contains("Starting from") && !err.contains("WARNING"), "{err}");
            // The second one has everything of the first, so one record is enough.
            let (second, err) = publish(&world, &project, domain, &[]);
            assert!(
                err.starts_with(&format!("Reading what {domain} publishes now…\nStarting from {first}, which")),
                "{err}"
            );
            assert!(err.contains(&format!("Compared with {first}:\n")), "{err}");
            let has = |world: &Fake, key: &str, name: &str| sent(world, key).rules.iter().any(|rule| rule.name == name);
            assert!(has(&world, &second, "a") && has(&world, &second, "b"));
            // The same thing again, whichever of them the domain names in the meantime. DNS can show the first one late.
            assert_eq!(publish(&world, &project, domain, &[]).0, second);
            world.domains.insert(domain.into(), first.clone());
            let (again, err) = publish(&world, &project, domain, &[]);
            assert!(again == second && err.contains(&format!("Starting from {second}, which")), "{err}");
            match &present {
                Some(key) => world.domains.insert(domain.into(), key.clone()),
                None => world.domains.remove(domain),
            };
            // The user can start from what the domain names, or from nothing.
            let named = present.clone().unwrap_or("none".into());
            let (other, err) = publish(&world, &project, domain, &["--on", &named]);
            assert!(!err.contains("Starting from") && !has(&world, &other, "b"), "{err}");
            assert_eq!(sent(&world, &other).replaced.is_empty(), present.is_none());
            // Now that one is the last, and it is not built on the second one. A domain that names the second one can have a
            // warning that this one lacks, so the new document starts from there.
            world.domains.insert(domain.into(), second.clone());
            let (_, err) = publish(&world, &choice, domain, &[]);
            let warning = format!("WARNING {domain} names {second}, and that is not what you have published");
            assert!(err.contains(&warning) && err.contains(&format!("add --on {other}\n")), "{err}");
            // As soon as the domain names the last one, nothing is pending.
            let (last, _) = publish(&world, &project, domain, &[]);
            world.domains.insert(domain.into(), last);
            let (_, err) = publish(&world, &choice, domain, &[]);
            assert!(!err.contains("Starting from") && !err.contains("WARNING"), "{err}");
        }
        // Where nothing proves that there is no record, every publication needs --first until the record is there. The
        // second one is not the first document all the same. So it is where the record names something else.
        world.domains.insert("raw.org".into(), cid(b"something else", Codec::Raw));
        for domain in ["plain.org", "raw.org"] {
            let (first, _) = publish(&world, &choice, domain, &["--first"]);
            let (second, err) = publish(&world, &project, domain, &["--first"]);
            assert!(err.contains(&format!("Starting from {first}, which")), "{err}");
            assert!(err.contains("To start from what it names, add --on none\n"), "{err}");
            assert_eq!(sent(&world, &second).rules.len(), 2);
        }
        // Then the last one is there to start from, so nobody has to say it again.
        let (third, err) = publish(&world, &choice, "raw.org", &[]);
        assert!(err.contains("Starting from ") && sent(&world, &third).rules.len() == 1, "{err}");
        assert_eq!(run(&world, &["publish", "--on", "example.org"]).0, 2);
    }

    #[test]
    fn a_domain_gets_its_first_document() {
        let (mut world, parcel, commands) = publisher();
        world.absent.push("wallet.eth".into());
        let list = Part { whole: true, rules: Some(rows(&[("b", other())])), ..Part::default() };
        let documents = [parcel.document, alone(&world, &list)];
        for (command, document) in commands.iter().zip(documents) {
            for (domain, first) in [("new.org", false), ("new.org", true), ("plain.org", true), ("wallet.eth", false)] {
                let flag = &["--first"][..usize::from(first)];
                let (status, out, err) = run(&world, &[&command[..], &["--domain", domain], flag].concat());
                assert_eq!((status, out.trim()), (0, &*document), "{err}");
                let record = format!("{}\n", domains::record(domain, out.trim()).unwrap());
                // Nobody has proved that there is no record, so there can be one with warnings behind it. Such a zone
                // is not signed either, or nobody has looked.
                let trusted = domain == "plain.org";
                assert_eq!(err.contains("do not replace it, because its warnings would be lost"), trusted);
                let slow = if domain.ends_with(".eth") { "" } else { "DNS can take a while to show it.\n" };
                let end = "ethotype check reads only signed records, so the zone of plain.org needs DNSSEC. Without it \
                           nobody can check with this domain.\n";
                let end = format!("{record}{slow}{}", if trusted { end } else { "" });
                assert!(err.contains("A new document:\n") && err.ends_with(&end), "{err}");
            }
        }
        world.calls.take();
        for command in &commands {
            let (status, _, err) = run(&world, &[&command[..], &["--first"]].concat());
            assert!(status == 64 && err.contains("so it needs --domain"), "{err}");
            assert_eq!(run(&world, &[&command[..], &["--domain", "Bad_domain"]].concat()).0, 2);
        }
        assert!(world.calls.take().iter().all(|call| !call.starts_with("put") && !call.starts_with("present")));
    }

    /// Whoever has neither a domain nor a node can still give a proof to everybody who needs it.
    #[test]
    fn proofs_are_handed_to_an_indexer() {
        const INDEXER: &str = "https://index.example.org";
        let (mut world, parcel) = built(&[("a", term())]);
        world.block(b"\x01", Codec::Raw);
        let proof = &parcel.part.proofs[0].proof;
        let command = ["publish", "--to", INDEXER];
        let document = |world: &Fake, more: &[&str]| {
            run(world, &[&command, more].concat());
            let calls = world.calls.take();
            // Nothing goes to an IPFS node, and nobody has to have one.
            assert!(!calls.iter().any(|call| call == "publisher" || call.starts_with("put")), "{calls:?}");
            let known = |raw: &Vec<u8>| Document::decode(raw).ok().map(|document| (cid(raw, Codec::Dag), document));
            let sent = world.blocks.borrow().values().find_map(known).unwrap();
            world.blocks.borrow_mut().remove(&sent.0);
            sent
        };
        // Whoever does not know the rule can look where it was saved from. A CID is no name.
        let saved =
            |source: &str| format!("[properties]\na = {{ cid = \"{}\", source = \"{source}\" }}\n", key(&term()));
        for (source, names) in [("vendor.eth", " vendor.eth"), (&*cid(b"document", Codec::Dag), "")] {
            world.file(catalog::FILE, saved(source));
            let (_, _, err) = run(&world, &command);
            assert_eq!(err.contains("bytes… The rules are from vendor.eth.\n"), !names.is_empty(), "{err}");
            assert!(err.contains(&format!("{INDEXER} has not answered like an indexer of proofs. offline")), "{err}");
            assert!(world.calls.borrow().contains(&format!("hand over {INDEXER}{names}")));
            document(&world, &[]);
        }
        std::fs::remove_file(world.folder.path().join(catalog::FILE)).unwrap();
        let (key, whole) = document(&world, &[]);
        assert!(whole.rules.is_empty() && whole.proofs == parcel.part.proofs && whole.blocks.len() == 2);
        let (other, less) = document(&world, &["--without-code"]);
        assert!(key != other && less.proofs[0].code.is_none() && less.blocks.len() == 1);
        let answer = |world: &mut Fake, text: String| {
            world.answers.insert(INDEXER.into(), text.into_bytes());
            run(world, &command)
        };
        let (status, out, err) = answer(&mut world, format!("{{\"document\":\"{key}\",\"proofs\":[\"{proof}\"]}}"));
        assert_eq!((status, out), (0, format!("{key}\n")), "{err}");
        assert!(err.starts_with("Sending 1 proof to https://index.example.org, "), "{err}");
        assert!(err.ends_with(&format!("\nListed: {proof}\n")), "{err}");
        for (text, why) in [
            (format!("{{\"document\":\"{key}\",\"proofs\":[]}}"), "did not take the proofs"),
            (
                "{\"error\":\"No name has published the rule\\u001b[1m\"}".into(),
                "No name has published the rule\\x1b[1m",
            ),
            (format!("{{\"document\":\"{other}\",\"proofs\":[\"{proof}\"]}}"), "is no indexer of proofs"),
            ("<html>".into(), "is no indexer of proofs"),
        ] {
            let (status, out, err) = answer(&mut world, text);
            assert!(status == 2 && out.is_empty() && err.contains(why), "{err}");
        }
        world.calls.take();
        for (args, status) in [
            (&["publish", "--to", "http://index.example.org"][..], 2),
            (&["publish", "--to", "example.org"], 2),
            (&["publish", "--to", INDEXER, "--domain", DOMAIN], 64),
            (&["publish", "catalog", "--to", INDEXER], 64),
        ] {
            assert_eq!(run(&world, args).0, status, "{args:?}");
        }
        assert!(world.calls.take().is_empty());
        // A library that is too large to go along. If the author has made it, nobody else has it. If the project
        // names it by its CID, it is from IPFS, and that is no reason for a warning.
        let lines: String = (0..40_000u32).map(|n| format!("{}\n", hex(&sha256(&n.to_be_bytes())))).collect();
        let text = crate::models::Text::cut(lines.as_bytes()).unwrap();
        let library = crate::models::Library::new(&identity::model_cid(term().model()), text).unwrap();
        library.text.blocks().iter().for_each(|block| drop(world.block(block, Codec::Raw)));
        let named = world.block(&identity::library(&library), Codec::Dag);
        world.parcel.as_mut().unwrap().part.proofs[0].library = Some(named.clone());
        let err = run(&world, &command).2;
        assert!(err.contains("WARNING there is no room for bafkrei") && !err.contains("somebody else"), "{err}");
        world.parcel.as_mut().unwrap().library = Some(named.clone());
        let err = run(&world, &command).2;
        let said = format!(
            "There is no room for 1 block of the library {named}, which somebody else has made. A check gets it from IPFS.\n"
        );
        assert!(err.contains(&said) && !err.contains("WARNING"), "{err}");
    }

    #[test]
    fn exports_are_exact_bytes_for_scripts() {
        let mut world = Fake::new();
        let (prop, raw) = (world.publish(&term()), identity::predicate(&term()).unwrap());
        world.people = true;
        let out = run(&world, &["fetch", "--raw", &prop]).1;
        assert!(out.contains(&format!("{} bytes for {prop}", raw.len())), "{out}");
        assert!(out.contains("No file saved") && out.contains("> property.cbor"));
        world.people = false;
        for (kind, expected) in [("--raw", &raw[..]), ("--predicate", TERM.as_bytes())] {
            let args = ["fetch", kind, &prop].map(String::from);
            assert_eq!(run_in(&world, &args), 0);
            assert_eq!(world.out.take(), expected);
        }
        assert_eq!(run(&world, &["fetch", "--raw", &prop, "--out", "x"]).0, 64);
        let (status, _, err) = run(&world, &["fetch", &cid(b"x", Codec::Raw), "--out", "x"]);
        assert_eq!(status, 2);
        assert!(err.contains("--out names a property directory"));
    }

    #[test]
    fn a_saved_copy_is_complete_and_never_overwrites() {
        let mut world = Fake::new();
        let prop = world.publish(&term());
        property_dag::publish_models(&|data, codec| world.put(data, codec), &[&**term().model()]).unwrap();
        let source = world.document(&catalog(&[("test", &prop)]), &[]);
        world.domains.insert(DOMAIN.into(), source);
        let out = world.folder.path().join("copy");
        let args = ["fetch", "example.org/test", "--out", "copy"];
        let (status, text, err) = run(&world, &args);
        assert_eq!(status, 0, "{err}");
        assert!(text.starts_with(&format!("Saved {prop} in ")) && text.contains("ethotype show test"));
        assert_eq!(bundle::read(&out).unwrap().unwrap()["test"], term());
        let (status, _, err) = run(&world, &args);
        assert_eq!(status, 2);
        assert!(err.contains("Refusing to overwrite"), "{err}");
    }

    #[test]
    fn descriptions_only_go_to_people() {
        let mut world = Fake::new();
        describe(&mut world, &[("summary", "Can the owner leave?")]);
        for command in ["list", "show"] {
            for people in [true, false] {
                world.people = people;
                let (status, out, _) = run(&world, &[command, DOMAIN]);
                assert_eq!(status, 0);
                assert!(out.starts_with(&format!("{DOMAIN}/rule  {}\n", key(&term()))), "{out}");
                assert_eq!(out.contains("  Can the owner leave?\n"), people);
            }
        }
        let json = run(&world, &["list", DOMAIN, "--json"]).1;
        assert_eq!(json, json::canonical(&json!({"rule": key(&term())})) + "\n");
        assert!(!world.folder.path().join(catalog::FILE).exists());
        let (_, _, err) = run(&world, &["show", "example.org/rul"]);
        assert!(err.contains("Did you mean rule?"), "{err}");
    }

    #[test]
    fn names_change_what_show_prints_and_nothing_else() {
        let mut world = Fake::new();
        let prop = world.publish(&term());
        let named = |world: &mut Fake, names: Option<&[u8]>| {
            let mut known = catalog(&[("rule", &prop)]);
            // Without a block there is only its CID.
            let names = names.map_or(cid(b"gone", Codec::Raw), |names| world.block(names, Codec::Raw));
            known.names.insert("rule".into(), names.clone());
            world.domains.insert(DOMAIN.into(), world.document(&known, &[]));
            library::start(None);
            names
        };
        world.domains.insert(DOMAIN.into(), world.document(&catalog(&[("rule", &prop)]), &[]));
        let (_, plain, said) = run(&world, &["show", "example.org/rule"]);
        assert!(plain.contains("\nTrue\n") && !said.contains("names"), "{plain}{said}");
        named(&mut world, Some(b"ethotype-names-v1\nPASS"));
        let (status, out, said) = run(&world, &["show", "example.org/rule"]);
        // A name can't imitate a verdict either.
        assert!(
            status == 0 && out.contains("\nethotype-names-v1\n PASS\n") && !said.contains("left out"),
            "{out}{said}"
        );
        for (names, reason) in [
            (
                Some(&b"other"[..]),
                "The publisher's names for this rule are left out. They do not fit it: they are something else.",
            ),
            (None, "The names for this rule are left out. "),
        ] {
            named(&mut world, names);
            let (status, out, said) = run(&world, &["show", "example.org/rule"]);
            assert_eq!((status, &out), (0, &plain));
            assert_eq!(said.lines().filter(|line| line.starts_with(reason)).count(), 1, "{said}");
            // Somebody who asks for one definition of the model gets that.
            assert!(!run(&world, &["show", "example.org/rule", "--print", "Own.fact"]).2.contains("names"));
        }
        // No check asks for them, whatever they are.
        let (code, proof) =
            (world.file("one.hex", "0x00"), world.file("proof.proof", made(&key(&term()), b"\0", "example")));
        for names in [Some(&b"ethotype-names-v1\n"[..]), Some(b"other"), None] {
            let names = named(&mut world, names);
            world.calls.take();
            world.verdicts.borrow_mut().push_back(Pass);
            let (status, out, said) = run(&world, &["check", "example.org/rule", &code, "--proof", &proof]);
            assert!(status == 0 && out.starts_with("PASS ") && !said.contains("names"), "{out}{said}");
            assert!(!world.calls.take().iter().any(|call| call.starts_with("named") || call.contains(&names)));
        }
    }

    #[test]
    fn a_published_list_has_only_names_that_fit() {
        let world = Fake::new();
        let prop = world.publish(&term());
        for (names, status) in [("ethotype-names-v1\n", 0), ("other", 2)] {
            let names = world.block(names.as_bytes(), Codec::Raw);
            let text = format!("[properties]\nrule = {{ cid = \"{prop}\", names = \"{names}\" }}\n");
            fs::write(world.folder.path().join(catalog::FILE), text).unwrap();
            world.calls.take();
            let (found, _, said) = run(&world, &["publish", "catalog"]);
            assert_eq!(found, status, "{said}");
            // The names go out before the document that names them.
            let sent: Vec<_> = world.calls.take().into_iter().filter(|call| call.starts_with("put ")).collect();
            if status == 0 {
                assert_eq!(sent[sent.len() - 2], format!("put {names}"));
            } else {
                assert!(sent.is_empty() && said.contains("The names for rule do not fit it: "), "{said}");
            }
        }
    }

    #[test]
    fn tracked_choices_need_a_reviewed_cid() {
        let mut world = Fake::new();
        let file = world.folder.path().join(catalog::FILE);
        let read = || fs::read_to_string(&file).unwrap();
        let (old, new) = (world.publish(&term()), world.publish(&other()));
        let serve = |world: &mut Fake, prop: &str| {
            let source = world.document(&catalog(&[("rule", prop)]), &[]);
            world.domains.insert(DOMAIN.into(), source);
        };
        serve(&mut world, &old);
        let reference = "example.org/rule";
        let (status, _, err) = run(&world, &["update", reference, "--expect", &old]);
        assert_eq!(status, 2);
        assert!(err.contains("Run ethotype add example.org/rule first") && world.called("domain") == 0);
        assert_eq!(run(&world, &["add", reference, "--expect", &new]).0, 2);
        assert!(!file.exists());
        assert_eq!(run(&world, &["add", reference, "--expect", &old]).1, format!("rule {old}\n"));
        assert_eq!(run(&world, &["outdated"]), (0, String::new(), String::new()));
        let saved = read();
        assert_eq!(run(&world, &["add", reference]).0, 2);
        serve(&mut world, &new);
        let (_, out, err) = run(&world, &["outdated"]);
        assert_eq!(out, format!("example.org/rule {old} -> {new}\n"));
        assert!(err.ends_with(&format!("\n  ethotype update example.org/rule --expect {new}\n")), "{err}");
        let (status, _, err) = run(&world, &["update", reference, "--expect", &old]);
        assert_eq!(
            (status, &err[..]),
            (
                2,
                &format!(
                    "property rule {new}\nERROR The published property differs from \
                                                    the reviewed CID\n"
                )[..]
            )
        );
        assert_eq!(read(), saved);
        assert_eq!(run(&world, &["update", reference, "--expect", &new]).0, 0);
        assert_eq!(read(), saved.replace(&old, &new));
        // ethotype init has written the names of the rule too. Those of the old one do not fit the new one.
        let [first, second] = [b"first" as &[u8], b"second"].map(|names| cid(names, Codec::Raw));
        let row = |prop: &str, names: &str| {
            let names = if names.is_empty() { String::new() } else { format!(", names = \"{names}\"") };
            format!("rule = {{ cid = \"{prop}\", source = \"{DOMAIN}\"{names}, summary = \"?\" }}\nplain = \"{old}\"\n")
        };
        for (known, published, expected) in
            [(&first[..], Some(&second[..]), &second[..]), (&first, None, ""), ("", Some(&second), "")]
        {
            world.file(catalog::FILE, format!("[properties]\n{}", row(&old, known)));
            let mut listed = catalog(&[("rule", &new)]);
            listed.names.extend(published.map(|names| ("rule".to_string(), names.to_string())));
            world.domains.insert(DOMAIN.into(), world.document(&listed, &[]));
            let (status, _, err) = run(&world, &["update", reference, "--expect", &new]);
            assert_eq!((status, read()), (0, format!("[properties]\n{}", row(&new, expected))), "{err}");
        }
        // In a project with rules of its own and contracts, a published rule is a saved choice all the same.
        world.file("Mine.lean", "");
        world.file("token.hex", "00");
        let project = |more: &str| {
            format!("[properties]\nmine = \"Mine.lean\"\n{more}\n[contracts.token]\ncode = \"token.hex\"\n")
        };
        let row = |prop: &str| format!("rule = {{ cid = \"{prop}\", source = \"{DOMAIN}\" }}\n");
        world.file(catalog::FILE, project(""));
        world.terms = Some(Terms::new());
        assert_eq!(run(&world, &["outdated"]), (0, String::new(), String::new()));
        serve(&mut world, &old);
        assert_eq!(run(&world, &["add", reference]).0, 0);
        assert_eq!(read(), project(&row(&old)));
        serve(&mut world, &new);
        assert_eq!(run(&world, &["outdated"]).1, format!("example.org/rule {old} -> {new}\n"));
        assert_eq!(run(&world, &["update", reference, "--expect", &new]).0, 0);
        assert_eq!(read(), project(&row(&new)));
        // Nothing has to be built for its name, so it works in a copy of the project from somebody else too.
        assert_eq!(run(&world, &["id", "rule"]).1, format!("{new}\n"));
        assert!(world.calls.borrow().iter().all(|call| !call.starts_with("terms")));
        let (_, _, err) = run(&world, &["add", "example.org/mine"]);
        assert_eq!(err, "ERROR mine already exists in ethotype.toml. Try ethotype outdated\n");
    }

    #[test]
    fn paths_are_shown_in_short_form() {
        for (given, short) in
            [("./x", "x"), ("a//b/", "a/b"), ("a/./b", "a/b"), ("", "."), (".", "."), ("../x", "../x"), ("/", "/")]
        {
            assert_eq!(path(given), Path::new(short), "{given}");
        }
    }
}
