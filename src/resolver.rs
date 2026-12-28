//! Collect snapshot inputs and discover candidate proof sets. Only the offline verifier decides.
use crate::{
    composition::{self, Claim, Header},
    content::{hex, sha256},
    document,
    error::{Error, Kind, Result},
    ethereum::Snapshot,
    inputs::{self, Wallet},
    invalid, ipfs, limits,
    models::Rule,
    need, property_dag,
    uint::U256,
    verifier::{self, Evidence},
    world::World,
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap},
    mem,
    rc::Rc,
};

/// Proofs about the same rule and contract that a search takes from one source: those of its document and of three pages.
/// Each source has its own number, so nobody can use up the tries of somebody else.
const MAX_OFFERS: usize = 4 * document::TRIES;
/// Proofs of one premise from one source. They multiply with those of the others.
const MAX_PREMISE: usize = 4;
/// Work for one proof with everything that can show its premises.
const MAX_STEPS: usize = 256;
/// Sets of a proof and those of its premises that Lean gets to see, for each way to take them from the sources. For the
/// proofs of one source that need others, there are at most `MAX_OFFERS` sets in all.
pub const MAX_REPLAYS: usize = 4;

/// The source of what is in this directory or was chosen by the user. No other one has a name with a space.
const HERE: &str = "this directory";

/// A proof that the user has chosen.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Proof {
    Cid(String),
    /// The bytes of a local file.
    Block(Vec<u8>),
}

/// Receives one item after the other and returns false to stop. Nothing is fetched ahead.
type Visit<'a, T> = &'a mut dyn FnMut(T) -> Result<bool>;

/// The proof that the user has chosen.
fn chosen(world: &dyn World, proof: &Proof) -> Result<Vec<u8>> {
    match proof {
        Proof::Block(block) => Ok(block.clone()),
        Proof::Cid(key) => {
            let block = world.get(key, limits::BLOCK);
            block.map_err(|err| Error::new(err.kind, format!("Fetching proof {key} failed. {err}")))
        }
    }
}

/// The proofs for one property and runtime that one source lists, each with its CID. None for a block that nobody has.
/// Returns why a part of the list could not be read.
fn offers(
    world: &dyn World,
    source: &str,
    prop: &str,
    code: &[u8],
    left: &Left,
    visit: Visit<(String, Option<Vec<u8>>)>,
) -> Result<Option<Error>> {
    world.discover(source, prop, &hex(&sha256(code)), &mut |key| {
        let block = world.get(&key, limits::BLOCK).map_err(|err| left.add(world, err)).ok();
        visit((key, block))
    })
}

/// Why listed proofs could not be used. "Nothing found" alone would hide that.
#[derive(Default)]
struct Left(RefCell<Vec<String>>);

impl Left {
    fn add(&self, world: &dyn World, why: Error) {
        let mut known = self.0.borrow_mut();
        if !known.contains(&why.text) {
            world.progress(&format!("Leaving out a proof that is listed. {why}"));
            known.push(why.text);
        }
    }
}

/// Compressed proofs that many facts can share, and why the list that has them could not be read in full.
type Blocks = Rc<(Vec<Vec<u8>>, Option<Error>)>;
/// A fact is identified by its property and ordered positions in the wallet's observations.
type Fact = (String, Vec<usize>);

/// Evidence for a fact, and who lists it.
#[derive(Clone)]
struct Part {
    fact: Fact,
    source: String,
    evidence: Evidence,
}

/// Children before parents.
type Plan = Vec<Part>;
type Extend<'a> = &'a mut dyn FnMut(&mut Search, Plan) -> Result<bool>;

struct Search<'a> {
    world: &'a dyn World,
    target: Fact,
    codes: &'a [Vec<u8>],
    rules: BTreeMap<String, Rule>,
    /// Proofs by property, code and source.
    cache: HashMap<(String, Vec<u8>, String), Blocks>,
    /// Where to look for a proof of a premise, the first one first.
    sources: Rc<Vec<String>>,
    /// Whether there are more sources than these.
    more: bool,
    /// Whether the last proof has a premise.
    linked: bool,
    steps: usize,
    left: &'a Left,
    /// Whether the user has chosen the proof that answers the question. Then they learn why its library fails.
    chosen: bool,
}

impl Search<'_> {
    /// The facts that a proof of this fact uses.
    fn dependencies(&mut self, (prop, positions): &Fact, header: &Header) -> Result<Vec<Fact>> {
        let rule = self.rules[prop].clone();
        let (paths, _) = inputs::split(&inputs::names(&rule)?);
        let mut found = vec![];
        for (local, child) in &header.premises {
            if !self.rules.contains_key(child) {
                self.rules.insert(child.clone(), self.world.rule(child)?);
            }
            need!(self.rules[child].model() == rule.model(), "A premise is a rule on the same model");
            found.push((child.clone(), composition::subjects(&paths, positions, local, &self.rules[child])?));
        }
        Ok(found)
    }

    /// Blocks for a premise from one source. Many facts can share them.
    fn blocks(&mut self, prop: &str, code: &[u8], source: &str) -> Result<Blocks> {
        let key = (prop.to_string(), code.to_vec(), source.to_string());
        if let Some(blocks) = self.cache.get(&key) {
            return Ok(blocks.clone());
        }
        let (mut blocks, mut unread) = (vec![], None);
        if source == HERE {
            blocks.extend(self.world.saved(prop, code).into_iter().take(MAX_PREMISE).map(|(_, block)| block));
        } else {
            // One that says something only under a condition answers no premise, so it must not take the place of another.
            let usable = |block: &Vec<u8>| {
                let header = composition::unpack(block).and_then(|raw| Header::read(&raw, prop, code));
                header.is_ok_and(|header| header.claim == Claim::Pass)
            };
            let mut asked = 0;
            unread = offers(self.world, source, prop, code, self.left, &mut |(_, block)| {
                asked += 1;
                blocks.extend(block.filter(usable));
                Ok(blocks.len() < MAX_PREMISE && asked < MAX_OFFERS)
            })?;
        }
        Ok(self.cache.entry(key).or_insert(Rc::new((blocks, unread))).clone())
    }

    /// Visit plans with children before parents. Backtrack on bad providers within a work budget.
    fn plans(&mut self, fact: &Fact, active: &[Fact], plan: Plan, visit: Extend) -> Result<bool> {
        self.linked = true;
        if plan.iter().any(|known| known.fact == *fact) {
            return visit(self, plan);
        }
        if active.contains(fact) || active.len() + plan.len() >= limits::NODES || self.steps >= MAX_STEPS {
            return Ok(true);
        }
        let code = &self.codes[fact.1[0]];
        let (mut seen, mut unread) = (BTreeSet::new(), None);
        // Nothing is looked up as long as the proofs of this project are enough.
        for source in self.sources.clone().iter() {
            let blocks = self.blocks(&fact.0, code, source)?;
            unread = blocks.1.clone().or(unread);
            for block in &blocks.0 {
                if seen.insert(sha256(block)) && !self.offer(fact, active, &plan, source, block, visit)? {
                    return Ok(false);
                }
            }
        }
        // Then nobody knows whether there is one. The next proof can do without this premise.
        match unread.filter(|_| seen.is_empty() && !self.more) {
            Some(err) if self.chosen => Err(ipfs::unread(err)),
            Some(err) => {
                self.left.add(self.world, ipfs::unread(err));
                Ok(true)
            }
            None => Ok(true),
        }
    }

    /// All plans that end with this block.
    fn offer(
        &mut self,
        fact: &Fact,
        active: &[Fact],
        plan: &Plan,
        source: &str,
        block: &[u8],
        visit: Extend,
    ) -> Result<bool> {
        if self.steps >= MAX_STEPS {
            return Ok(true);
        }
        self.steps += 1;
        let top = *fact == self.target;
        let Ok(raw) = composition::unpack(block) else { return Ok(true) };
        let header = match Header::read(&raw, &fact.0, &self.codes[fact.1[0]]) {
            Ok(header) => header,
            // Whoever has chosen a proof of another rule learns that.
            Err(err) if self.chosen && top && composition::about(&raw).is_some_and(|about| about.rule != fact.0) => {
                return Err(err);
            }
            Err(_) => return Ok(true),
        };
        // A premise is a fact, so its own proof says without conditions that its rule holds.
        if !top && header.claim != Claim::Pass {
            return Ok(true);
        }
        // The libraries that the proof names, from the model of the rule upwards. Their blocks are fetched like those
        // of a model.
        let get = |key: &str, limit| self.world.get(key, limit);
        let libraries = match &header.library {
            Some(named) => property_dag::libraries(&get, named, &self.rules[&fact.0]),
            None => Ok(vec![]),
        };
        let libraries = match libraries {
            Ok(libraries) => libraries,
            Err(err) if self.chosen && top => return Err(err),
            Err(err) => {
                self.left.add(self.world, err);
                return Ok(true);
            }
        };
        let needed = match self.dependencies(fact, &header) {
            Ok(needed) => needed,
            Err(err) => {
                self.left.add(self.world, err);
                return Ok(true);
            }
        };
        let active = [active, std::slice::from_ref(fact)].concat();
        self.extend(&needed, &active, plan.clone(), &mut |search, mut extended| {
            let (positions, rule) = (fact.1.clone(), search.rules[&fact.0].clone());
            let evidence = Evidence { positions, rule, proof: block.to_vec(), libraries: libraries.clone() };
            extended.push(Part { fact: fact.clone(), source: source.into(), evidence });
            visit(search, extended)
        })
    }

    fn extend(&mut self, needed: &[Fact], active: &[Fact], plan: Plan, visit: Extend) -> Result<bool> {
        match needed {
            [] => visit(self, plan),
            [first, rest @ ..] => self
                .plans(first, active, plan, &mut |search, extended| search.extend(rest, active, extended, &mut *visit)),
        }
    }

    /// All plans for the question that end with this block. Whoever lists a proof has first of all to show its premises
    /// too. Only then others can help, so their proofs take nothing from a source that has everything.
    fn answer(&mut self, source: &str, block: &[u8], visit: Extend) -> Result<bool> {
        let target = self.target.clone();
        let mut near = vec![HERE.to_string()];
        near.extend((source != HERE).then(|| source.to_string()));
        for all in [false, true] {
            let mut sources = near.clone();
            if all {
                sources.extend(self.world.searched()?.into_iter().filter(|other| !near.contains(other)));
            }
            (self.sources, self.more, self.linked, self.steps) = (Rc::new(sources), !all, false, 0);
            if !self.offer(&target, &[], &vec![], source, block, visit)? {
                return Ok(false);
            }
            if !self.linked {
                break;
            }
        }
        Ok(true)
    }
}

/// What earlier searches for the same answer have tried. A later one asks more places and meets these proofs again. They
/// use up none of its budget then, and nobody sees the same evidence twice.
#[derive(Default)]
pub struct Tried {
    offers: BTreeSet<String>,
    evidence: BTreeSet<Vec<[u8; 32]>>,
    /// Only those of the last search. A later one can have found what an earlier one lacked.
    left: Left,
    /// Whether a search could not use a proof because something was missing.
    lacking: bool,
}

impl Tried {
    /// Why the last search could not use a proof that somebody lists.
    pub fn left(&self) -> Option<String> {
        self.left.0.borrow().last().cloned()
    }

    /// Whether a search since the last call could not use a proof because something was missing. With more places to ask
    /// it can be there.
    pub fn lacked(&mut self) -> bool {
        mem::take(&mut self.lacking)
    }
}

/// Visit complete, untrusted candidates. The wallet can replay these after disconnecting.
pub fn resolve(
    world: &dyn World,
    prop: &str,
    rule: &Rule,
    codes: &[Vec<u8>],
    proof: Option<&Proof>,
    before: &mut Tried,
    visit: Visit<Vec<Evidence>>,
) -> Result {
    let target = (prop.to_string(), (0..codes.len()).collect());
    let Tried { offers: known, evidence: seen, left, lacking } = before;
    left.0.borrow_mut().clear();
    let left = &*left;
    let mut search = Search {
        world,
        target,
        codes,
        rules: BTreeMap::from([(prop.to_string(), rule.clone())]),
        cache: HashMap::new(),
        sources: Rc::default(),
        more: false,
        linked: false,
        steps: 0,
        left,
        chosen: proof.is_some(),
    };
    let (mut replays, mut helped, mut stopped) = (BTreeMap::new(), BTreeMap::new(), None);
    let mut show = |plan: Plan| {
        let linked = plan.len() > 1;
        let from: Vec<String> = plan.iter().map(|part| part.source.clone()).collect();
        let lister = from.last().cloned().unwrap_or_default();
        let mixed = from.iter().any(|source| *source != lister && source != HERE);
        let (tries, others) = (replays.entry(from).or_insert(0), helped.entry(lister).or_insert(0));
        if linked && (*tries == MAX_REPLAYS || mixed && *others == MAX_OFFERS) {
            return Ok(true);
        }
        let evidence: Vec<_> = plan.into_iter().map(|part| part.evidence).collect();
        if !seen.insert(evidence.iter().map(|part| sha256(&part.proof)).collect()) {
            return Ok(true);
        }
        // One check loads one chain of libraries. Another proof of a premise can still fit.
        if let Err(err) = verifier::libraries(&evidence) {
            world.progress(&format!("Leaving out a proof. {err}"));
            return Ok(true);
        }
        // Only what Lean gets to see.
        *tries += usize::from(linked);
        *others += usize::from(mixed);
        // An error of the receiver is no failed search. Keep it apart.
        Ok(visit(evidence).unwrap_or_else(|err| {
            stopped = Some(err);
            false
        }))
    };
    let mut look = || {
        if let Some(proof) = proof {
            search.answer(HERE, &chosen(world, proof)?, &mut |_, plan| show(plan))?;
            return Ok(());
        }
        let (mut nothing, mut unread) = (true, None);
        for source in world.searched()? {
            let (mut tried, mut more) = (0, true);
            let failed = offers(world, &source, prop, &codes[0], left, &mut |(key, block)| {
                nothing = false;
                tried += usize::from(!known.contains(&key));
                if let Some(block) = block {
                    known.insert(key);
                    more = search.answer(&source, &block, &mut |_, plan| show(plan))?;
                }
                Ok(more && tried < MAX_OFFERS)
            })?;
            if !more {
                return Ok(());
            }
            unread = failed.or(unread);
        }
        // No proof is no answer if a list could not be read.
        unread.filter(|_| nothing).map_or(Ok(()), |err| Err(ipfs::unread(err)))
    };
    let result: Result = look();
    *lacking |= !left.0.borrow().is_empty() || result.as_ref().is_err_and(|err| err.kind == Kind::Ipfs);
    match (stopped, result) {
        (Some(err), _) => Err(err),
        (None, Err(err)) if err.kind == Kind::Ipfs && proof.is_none() => {
            Err(Error::new(Kind::Ipfs, format!("IPFS proof discovery failed. Retry or use --proof CID_OR_FILE. {err}")))
        }
        (None, result) => result,
    }
}

/// What a check knows about its targets. One entry per target, except for the shared codes.
#[derive(Debug, PartialEq, Eq)]
pub struct Observed {
    pub codes: Vec<Vec<u8>>,
    pub addresses: Vec<Vec<String>>,
    pub rows: Vec<Vec<U256>>,
}

/// Resolve only declared paths, at one block, before processing any provider hints.
pub fn observe(world: &dyn World, snapshots: &[Snapshot], names: &[String], wallet: &Wallet) -> Result<Observed> {
    need!((1..=limits::ROWS).contains(&snapshots.len()), "Expected 1–{} targets", limits::ROWS);
    let (paths, scalars) = inputs::split(names);
    let mut result = Observed { codes: vec![], addresses: vec![], rows: vec![] };
    let mut seen: BTreeMap<String, Rc<Snapshot>> = BTreeMap::new();
    for (index, snapshot) in snapshots.iter().enumerate() {
        let pinned = snapshot.block_hash.is_some() || paths.is_empty() && snapshots.len() == 1;
        need!(snapshot.block_hash == snapshots[0].block_hash && pinned, "Batch and code inputs require one block hash");
        result.rows.push(inputs::collect(&scalars, wallet, |source| world.observe(snapshot, source))?);
        let mut subjects: Vec<(&str, Rc<Snapshot>)> = vec![];
        let mut row = vec![];
        for path in &paths {
            let (parent, slot) = path.rsplit_once('/').unwrap_or(("", path));
            let parent = match subjects.iter().find(|(known, _)| *known == parent) {
                Some((_, parent)) => parent,
                None if parent.is_empty() => snapshot,
                None => return Err(invalid!("Declare the parent code path first")),
            };
            let address = world.dependency(parent, &format!("code:{slot}"))?;
            if !seen.contains_key(&address) {
                seen.insert(address.clone(), Rc::new(world.at(snapshot, &address)?));
            }
            subjects.push((path, seen[&address].clone()));
            row.push(address);
        }
        let codes = [snapshot].into_iter().chain(subjects.iter().map(|(_, related)| &**related));
        let codes: Vec<_> = codes.map(|subject| subject.code.clone()).collect();
        need!(index == 0 || codes == result.codes, "Batch requires the same ordered runtimes");
        result.codes = codes;
        result.addresses.push(row);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{Codec, cid},
        identity,
        models::{Library, Text, deflate},
        world::fake::Fake,
    };
    use std::sync::Arc;

    const PROXY: &[u8] = b"\0\x01";
    const IMPL: &[u8] = b"\0\x02";

    fn key(name: &str) -> String {
        cid(name.as_bytes(), Codec::Dag)
    }

    /// A proof of the rule with this CID about this contract.
    fn proof_of(prop: &str, code: &[u8], header: &Header, extra: &str) -> Vec<u8> {
        deflate(format!("{}\n{extra}", header.line(prop, code)).as_bytes(), 9)
    }

    /// The same for the rule with this name.
    fn proof(name: &str, code: &[u8], header: &Header) -> Vec<u8> {
        proof_of(&key(name), code, header, "")
    }

    /// Rules without inputs, called target, root and leaf.
    fn world() -> Fake {
        let mut world = Fake::new();
        for name in ["target", "root", "leaf", "right"] {
            world.rules.insert(key(name), Rule::plain("ethotype-rule-v1\n"));
        }
        world
    }

    /// Publish a proof with these premises, like ["0:root"]. Returns its CID.
    fn offer(world: &mut Fake, name: &str, code: &[u8], refs: &[&str], extra: &str) -> String {
        let premise = |text: &&str| {
            let (at, name) = text.split_once(':').unwrap();
            (at.split(',').map(|place| place.parse().unwrap()).collect(), key(name))
        };
        let header = Header { premises: refs.iter().map(premise).collect(), ..Header::new(Claim::Pass) };
        world.offer(&key(name), code, &proof_of(&key(name), code, &header, extra))
    }

    /// The proofs and positions of the candidates, at most limit.
    fn candidates(world: &Fake, codes: &[&[u8]], limit: usize) -> Vec<Vec<(String, Vec<usize>)>> {
        let codes: Vec<_> = codes.iter().map(|code| code.to_vec()).collect();
        let mut found = vec![];
        let target = key("target");
        resolve(world, &target, &world.rules[&target], &codes, None, &mut Tried::default(), &mut |evidence| {
            found.push(evidence.into_iter().map(|part| (cid(&part.proof, Codec::Raw), part.positions)).collect());
            Ok(found.len() < limit)
        })
        .unwrap();
        found
    }

    #[test]
    fn shared_premises_appear_once() {
        let mut world = world();
        let top = offer(&mut world, "target", PROXY, &["0:root", "0:right"], "");
        let left = offer(&mut world, "root", PROXY, &["0:leaf"], "");
        let right = offer(&mut world, "right", PROXY, &["0:leaf"], "alternative");
        let leaf = offer(&mut world, "leaf", PROXY, &[], "");
        let expected = [leaf, left, right, top].map(|proof| (proof, vec![0]));
        assert_eq!(candidates(&world, &[PROXY], 1), [expected]);
        assert_eq!(world.called("discover"), 4);
    }

    #[test]
    fn a_second_proof_is_only_fetched_after_the_first_failed() {
        let mut world = world();
        let first = offer(&mut world, "target", PROXY, &[], "one");
        let second = offer(&mut world, "target", PROXY, &[], "two");
        assert_eq!(candidates(&world, &[PROXY], 1), [[(first.clone(), vec![0])]]);
        assert_eq!(world.calls.take(), [format!("discover {}", key("target")), format!("get {first}")]);
        assert_eq!(candidates(&world, &[PROXY], 9), [first, second].map(|proof| [(proof, vec![0])]));
    }

    #[test]
    fn positions_survive_equal_bytes_and_reuse_search() {
        let mut world = world();
        world.rules.insert(key("target"), Rule::plain("ethotype-rule-v1 code:1 code:2\n"));
        let top = offer(&mut world, "target", PROXY, &["1:leaf", "2:leaf"], "");
        let leaf = offer(&mut world, "leaf", IMPL, &[], "");
        let expected = [(leaf.clone(), vec![1]), (leaf, vec![2]), (top, vec![0, 1, 2])];
        assert_eq!(candidates(&world, &[PROXY, IMPL, IMPL], 1), [expected]);
        assert_eq!(world.called("discover"), 2);
    }

    #[test]
    fn a_relative_path_cannot_be_rewired() {
        let mut world = world();
        world.rules.insert(key("target"), Rule::plain("ethotype-rule-v1 code:1 code:2 code:1/2\n"));
        world.rules.insert(key("root"), Rule::plain("ethotype-rule-v1 code:2\n"));
        offer(&mut world, "target", PROXY, &["1,2:root"], "");
        offer(&mut world, "root", PROXY, &["1:leaf"], "");
        offer(&mut world, "leaf", PROXY, &[], "");
        assert!(candidates(&world, &[PROXY; 4], 1).is_empty());
        offer(&mut world, "target", PROXY, &["1,3:root"], "");
        let positions: Vec<_> = candidates(&world, &[PROXY; 4], 1).remove(0).into_iter().map(|(_, at)| at).collect();
        assert_eq!(positions, [vec![3], vec![1, 3], vec![0, 1, 2, 3]]);
    }

    #[test]
    fn a_provider_cannot_request_more_storage() {
        let mut world = world();
        world.rules.insert(key("target"), Rule::plain("ethotype-rule-v1 code:1\n"));
        world.rules.insert(key("root"), Rule::plain("ethotype-rule-v1 code:7\n"));
        offer(&mut world, "target", PROXY, &["1,0:root"], "");
        assert!(candidates(&world, &[PROXY, IMPL], 1).is_empty());
        let calls = world.calls.take();
        assert!(!calls.iter().any(|call| call.starts_with("observe") || call.starts_with("dependency")), "{calls:?}");
    }

    #[test]
    fn recover_from_a_cycle_and_wrong_bytes() {
        let mut world = world();
        let top = offer(&mut world, "target", PROXY, &["0:root"], "");
        offer(&mut world, "root", PROXY, &["0:target"], "");
        let wrong = proof("root", IMPL, &Header::new(Claim::Pass));
        world.offer(&key("root"), PROXY, &wrong);
        let bad = offer(&mut world, "root", PROXY, &[], "invalid");
        let good = offer(&mut world, "root", PROXY, &[], "");
        let plan = |root: String| vec![(root, vec![0]), (top.clone(), vec![0])];
        assert_eq!(candidates(&world, &[PROXY], 9), [plan(bad), plan(good)]);
    }

    #[test]
    fn corrupt_candidates_are_skipped() {
        let mut world = world();
        world.offer(&key("target"), PROXY, b"x");
        let gone = offer(&mut world, "target", PROXY, &[], "gone");
        world.blocks.borrow_mut().remove(&gone);
        let good = offer(&mut world, "target", PROXY, &[], "");
        assert_eq!(candidates(&world, &[PROXY], 9), [[(good, vec![0])]]);
    }

    #[test]
    fn too_deep() {
        let mut world = world();
        let mut parent = "target".to_string();
        for index in 0..limits::NODES {
            let child = index.to_string();
            world.rules.insert(key(&child), Rule::plain("ethotype-rule-v1\n"));
            offer(&mut world, &parent, PROXY, &[&format!("0:{child}")], "");
            parent = child;
        }
        offer(&mut world, &parent, PROXY, &[], "");
        assert!(candidates(&world, &[PROXY], 1).is_empty());
        assert_eq!(world.called("discover"), limits::NODES);
    }

    #[test]
    fn bad_candidates_have_a_work_budget() {
        let mut world = world();
        offer(&mut world, "target", PROXY, &["0:root"], "");
        for index in 0..2 * MAX_OFFERS {
            offer(&mut world, "root", PROXY, &[], &index.to_string());
        }
        assert_eq!(candidates(&world, &[PROXY], 99).len(), MAX_REPLAYS);
        assert_eq!(world.called("get"), 1 + MAX_PREMISE);
        // A provider of many proofs without an end.
        for index in 0..MAX_OFFERS + 50 {
            offer(&mut world, "target", IMPL, &[], &index.to_string());
        }
        assert_eq!(candidates(&world, &[IMPL], usize::MAX).len(), MAX_OFFERS);
    }

    /// Junk of one source, however much, leaves every other one all of its tries.
    #[test]
    fn nobody_uses_up_the_tries_of_others() {
        const JUNK: &str = "junk.example";
        let world = || {
            let mut world = world();
            world.chosen = Some(format!("{JUNK},good.example,more.example"));
            world
        };
        let list = |world: &mut Fake, source: &str, name: &str, premises: &[&str], extra: &str| {
            let premises = premises.iter().map(|name| (vec![0], key(name))).collect();
            let header = Header { premises, ..Header::new(Claim::Pass) };
            world.list(source, &key(name), PROXY, &proof_of(&key(name), PROXY, &header, extra))
        };
        // Lean refuses everything, so each search shows all that it would try.
        let all = |world: &Fake| candidates(world, &[PROXY], usize::MAX);
        let set = |proofs: &[&String]| proofs.iter().map(|&proof| (proof.clone(), vec![0])).collect::<Vec<_>>();

        // Proofs without premises, and blocks that are no proofs or that nobody has.
        let mut plain = world();
        for index in 0..MAX_OFFERS + 9 {
            list(&mut plain, JUNK, "target", &[], &index.to_string());
        }
        let good = list(&mut plain, "good.example", "target", &[], "good");
        let found = all(&plain);
        assert_eq!((found.len(), found.last().unwrap()), (MAX_OFFERS + 1, &set(&[&good])));
        for gone in [false, true] {
            let mut waste = world();
            for index in 0..MAX_STEPS + 9 {
                let block = waste.list(JUNK, &key("target"), PROXY, format!("waste {index}").as_bytes());
                if gone {
                    waste.blocks.borrow_mut().remove(&block);
                }
            }
            let good = list(&mut waste, "good.example", "target", &[], "good");
            waste.calls.take();
            assert_eq!((all(&waste), waste.called("get")), (vec![set(&[&good])], MAX_OFFERS + 1));
        }

        // Junk about the premise, and more proofs that need it. A source that shows it too needs nobody else.
        let mut linked = world();
        for index in 0..MAX_OFFERS {
            list(&mut linked, JUNK, "root", &[], &index.to_string());
            list(&mut linked, JUNK, "target", &["root"], &index.to_string());
        }
        let top = list(&mut linked, "good.example", "target", &["root"], "good");
        let root = list(&mut linked, "good.example", "root", &[], "good");
        let found = all(&linked);
        let at = found.iter().position(|proofs| *proofs == set(&[&root, &top])).unwrap();
        // Before it, the junk was tried alone and with the good proof of the premise. After it, the good one with junk.
        assert_eq!((at, found.len()), (2 * MAX_REPLAYS, 3 * MAX_REPLAYS + 1));

        // The proof of the premise is from a third one.
        let mut third = world();
        for index in 0..MAX_OFFERS {
            list(&mut third, JUNK, "root", &[], &index.to_string());
        }
        let top = list(&mut third, "good.example", "target", &["root"], "good");
        let root = list(&mut third, "more.example", "root", &[], "good");
        let found = all(&third);
        assert_eq!((found.len(), found.last().unwrap()), (MAX_REPLAYS + 1, &set(&[&root, &top])));

        // Whoever lists a proof that many others could help cannot keep a check busy with it.
        let mut busy = world();
        let names: Vec<_> = (0..9).map(|index| format!("s{index}.example")).collect();
        busy.chosen = Some([&[JUNK.to_string()], &names[..], &["good.example".into()]].concat().join(","));
        list(&mut busy, JUNK, "target", &["root", "right"], "");
        for (name, premise) in names.iter().flat_map(|name| [(name, "root"), (name, "right")]) {
            list(&mut busy, name, premise, &[], name);
        }
        let good = list(&mut busy, "good.example", "target", &[], "good");
        let found = all(&busy);
        assert_eq!((found.len(), found.last().unwrap()), (MAX_OFFERS + 1, &set(&[&good])));
    }

    /// A document can list four proofs about one question. If they are of no use, that is no reason to miss a good one.
    #[test]
    fn useless_proofs_do_not_hide_others() {
        let mut world = world();
        // One that holds under a condition answers no premise.
        offer(&mut world, "target", PROXY, &["0:root"], "");
        for index in 0..MAX_OFFERS - 1 {
            let conditional = proof_of(&key("root"), PROXY, &Header::new(Claim::If), &index.to_string());
            world.offer(&key("root"), PROXY, &conditional);
        }
        let good = offer(&mut world, "root", PROXY, &[], "");
        assert_eq!(candidates(&world, &[PROXY], 1)[0][0].0, good);
        // Whoever lists them without an end does not keep a check busy.
        offer(&mut world, "target", IMPL, &["0:right"], "");
        world.calls.take();
        for index in 0..2 * MAX_OFFERS {
            let conditional = proof_of(&key("right"), IMPL, &Header::new(Claim::If), &index.to_string());
            world.offer(&key("right"), IMPL, &conditional);
        }
        assert!(candidates(&world, &[IMPL], 1).is_empty());
        assert_eq!(world.called("get"), 1 + MAX_OFFERS);

        // Many proofs of two premises that Lean refuses leave room for one that needs none.
        let mut world = super::tests::world();
        offer(&mut world, "target", PROXY, &["0:root", "0:right"], "");
        for index in 0..MAX_OFFERS {
            offer(&mut world, "root", PROXY, &[], &index.to_string());
            offer(&mut world, "right", PROXY, &[], &index.to_string());
        }
        let direct = offer(&mut world, "target", PROXY, &[], "direct");
        assert_eq!(candidates(&world, &[PROXY], usize::MAX).last().unwrap(), &[(direct, vec![0])]);

        // A rule about two contracts, whose search has a budget. Later searches meet the same proofs before the new one.
        let rule = Rule::plain("ethotype-rule-v1\ni code:storage:0\n");
        let (target, codes) = (key("pair"), [PROXY.to_vec(), IMPL.to_vec()]);
        world.rules.insert(target.clone(), rule.clone());
        for index in 0..MAX_OFFERS {
            world.offer(&target, PROXY, &proof_of(&target, PROXY, &Header::new(Claim::Pass), &index.to_string()));
        }
        let mut before = Tried::default();
        let mut search = |world: &Fake| {
            let mut found = vec![];
            resolve(world, &target, &rule, &codes, None, &mut before, &mut |evidence| {
                found.push(cid(&evidence[0].proof, Codec::Raw));
                Ok(true)
            })
            .unwrap();
            found
        };
        assert_eq!(search(&world).len(), MAX_OFFERS);
        let last = world.offer(&target, PROXY, &proof_of(&target, PROXY, &Header::new(Claim::Pass), "last"));
        assert_eq!(search(&world), [last]);
    }

    #[test]
    fn a_list_that_is_gone_ends_no_search() {
        let mut world = world();
        let gone = key("gone");
        (world.chosen, world.broken) = (Some(gone.clone()), vec![gone]);
        // Nobody can say whether there is a proof of its premise.
        let needy = offer(&mut world, "target", PROXY, &["0:root"], "");
        let good = offer(&mut world, "target", PROXY, &[], "");
        assert_eq!(candidates(&world, &[PROXY], 9), [[(good, vec![0])]]);
        // Whoever has chosen it learns why it cannot be used.
        let (target, codes) = (key("target"), [PROXY.to_vec()]);
        let (rule, mut before) = (&world.rules[&target], Tried::default());
        let ask = &mut |_| panic!("no evidence");
        let found = resolve(&world, &target, rule, &codes, Some(&Proof::Cid(needy)), &mut before, ask);
        assert_eq!(found.unwrap_err().text, "Could not read a list of proofs. It is gone");
    }

    #[test]
    fn a_chosen_proof_is_the_only_one() {
        let mut world = world();
        offer(&mut world, "target", PROXY, &[], "");
        let rule = Rule::plain("ethotype-rule-v1\n");
        let codes = [PROXY.to_vec()];
        let ask = |proof: &Proof| {
            let mut found = vec![];
            let result =
                resolve(&world, &key("target"), &rule, &codes, Some(proof), &mut Tried::default(), &mut |evidence| {
                    found.extend(evidence);
                    Ok(true)
                });
            result.map(|()| found)
        };
        let mine = proof("target", PROXY, &Header::new(Claim::Fail));
        assert_eq!(ask(&Proof::Block(mine.clone())).unwrap(), [Evidence::new(vec![0], rule.clone(), mine)]);
        // Something that is no proof, or one about another contract.
        for bad in [b"any".to_vec(), proof("target", IMPL, &Header::new(Claim::Pass))] {
            assert_eq!(ask(&Proof::Block(bad)), Ok(vec![]));
        }
        // One of another rule says so.
        let other = ask(&Proof::Block(proof("leaf", PROXY, &Header::new(Claim::Pass)))).unwrap_err().text;
        assert_eq!(other, format!("This proof is about the rule {} and not about {}", key("leaf"), key("target")));
        assert!(world.calls.take().is_empty());
        let absent = cid(b"absent", Codec::Raw);
        let err = ask(&Proof::Cid(absent.clone())).unwrap_err();
        assert_eq!(err.text, format!("Fetching proof {absent} failed. No block {absent}"));
        assert_eq!(world.calls.take(), [format!("get {absent}")]);
    }

    #[test]
    fn a_proof_in_a_file_can_have_premises() {
        let mut world = world();
        let leaf = offer(&mut world, "leaf", IMPL, &[], "");
        let rule = Rule::plain("ethotype-rule-v1 code:1\n");
        let block =
            proof("target", PROXY, &Header { premises: vec![(vec![1], key("leaf"))], ..Header::new(Claim::Pass) });
        let (mut found, chosen) = (vec![], Proof::Block(block.clone()));
        world.calls.take();
        resolve(
            &world,
            &key("target"),
            &rule,
            &[PROXY.into(), IMPL.into()],
            Some(&chosen),
            &mut Tried::default(),
            &mut |evidence| {
                found = evidence;
                Ok(true)
            },
        )
        .unwrap();
        assert_eq!(found.iter().map(|part| &part.proof).collect::<Vec<_>>(), [&world.blocks.borrow()[&leaf], &block]);
        // Only the proof of the premise is looked up.
        assert_eq!(world.called("discover"), 1);
    }

    #[test]
    fn premises_from_this_directory_come_first() {
        let mut world = world();
        let top = offer(&mut world, "target", PROXY, &["0:leaf"], "");
        let known = offer(&mut world, "leaf", PROXY, &[], "one");
        let other = offer(&mut world, "leaf", PROXY, &[], "two");
        let block = |key: &String| world.blocks.borrow()[key].clone();
        let mine = proof_of(&key("leaf"), PROXY, &Header::new(Claim::Pass), "mine");
        let saved = [mine.clone(), block(&known)].map(|proof| (format!("a.{}.proof", key("leaf")).into(), proof));
        world.saved = saved.to_vec();
        world.calls.take();
        let plan = |leaf: &String| vec![(leaf.clone(), vec![0]), (top.clone(), vec![0])];
        let mine = cid(&mine, Codec::Raw);
        assert_eq!(candidates(&world, &[PROXY], 1), [plan(&mine)]);
        assert_eq!(world.called("discover"), 1);
        // They decide nothing. The published ones follow, each once.
        assert_eq!(candidates(&world, &[PROXY], 9), [mine, known, other].map(|leaf| plan(&leaf)));
    }

    #[test]
    fn a_premise_needs_the_claim_pass() {
        let mut world = world();
        // The proof that answers can have every claim, also for a rule with another contract among its inputs.
        world.rules.insert(key("target"), Rule::plain("ethotype-rule-v1 code:1 storage:0\n"));
        let one_way = proof("target", PROXY, &Header::new(Claim::If));
        let first = world.offer(&key("target"), PROXY, &one_way);
        assert_eq!(candidates(&world, &[PROXY, IMPL], 9), [[(first.clone(), vec![0, 1])]]);
        // As a premise any other claim is left out, and the next proof of the premise is tried.
        let linked = Header { premises: vec![(vec![1], key("leaf"))], ..Header::new(Claim::Iff) };
        let top = world.offer(&key("target"), PROXY, &proof("target", PROXY, &linked));
        for claim in [Claim::Fail, Claim::Iff, Claim::If] {
            world.offer(&key("leaf"), IMPL, &proof("leaf", IMPL, &Header::new(claim)));
        }
        assert_eq!(candidates(&world, &[PROXY, IMPL], 9).len(), 1);
        let leaf = offer(&mut world, "leaf", IMPL, &[], "");
        let expected = [vec![(first, vec![0, 1])], vec![(leaf, vec![1]), (top, vec![0, 1])]];
        assert_eq!(candidates(&world, &[PROXY, IMPL], 9), expected);
    }

    #[test]
    fn a_premise_on_another_model_is_left_out() {
        let mut world = world();
        offer(&mut world, "target", PROXY, &["0:leaf"], "");
        offer(&mut world, "leaf", PROXY, &[], "");
        assert_eq!(candidates(&world, &[PROXY], 9).len(), 1);
        let other = Rule::new("ethotype-rule-v1\n", Arc::new(Text::cut(b"other\n").unwrap()));
        world.rules.insert(key("leaf"), other);
        assert!(candidates(&world, &[PROXY], 9).is_empty());
    }

    /// A published library with this text on a model or a library.
    fn shelve(world: &Fake, base: &str, text: &str) -> (String, Arc<Library>) {
        let library = Library::new(base, Text::cut(text.as_bytes()).unwrap()).unwrap();
        world.block(&library.text.blocks()[0], Codec::Raw);
        (world.block(&identity::library(&library), Codec::Dag), Arc::new(library))
    }

    #[test]
    fn the_libraries_of_a_proof_are_fetched_with_it() {
        let mut world = Fake::new();
        let rule = Rule::new("ethotype-rule-v1\n", Arc::new(Text::cut(b"model\n").unwrap()));
        let (named, library) = shelve(&world, &identity::model_cid(rule.model()), "library\n");
        let prop = world.publish(&rule);
        let about = |prop: &str, header: &Header| proof_of(prop, PROXY, header, "");
        let header = Header { library: Some(named.clone()), ..Header::new(Claim::Pass) };
        let block = about(&prop, &header);
        let codes = [PROXY.to_vec()];
        let ask = |world: &Fake, rule: &Rule, proof: Option<&Proof>| {
            let mut found = vec![];
            resolve(world, &prop, rule, &codes, proof, &mut Tried::default(), &mut |evidence| {
                found.push(evidence);
                Ok(true)
            })
            .map(|()| found)
        };
        // A proof in a file, a proof that the user names, and one that an index lists.
        let expected =
            Evidence { libraries: vec![library.clone()], ..Evidence::new(vec![0], rule.clone(), block.clone()) };
        assert_eq!(ask(&world, &rule, Some(&Proof::Block(block.clone()))).unwrap(), [[expected.clone()]]);
        let key = world.offer(&prop, PROXY, &block);
        world.calls.take();
        assert_eq!(ask(&world, &rule, Some(&Proof::Cid(key.clone()))).unwrap(), [[expected.clone()]]);
        let part = &library.text.parts()[0].cid;
        assert_eq!(world.calls.take(), [format!("get {key}"), format!("get {named}"), format!("get {part}")]);
        assert_eq!(ask(&world, &rule, None).unwrap(), [[expected]]);
        // For a proof that names no library nothing is fetched.
        let plain = about(&prop, &Header::new(Claim::Pass));
        world.calls.take();
        let found = ask(&world, &rule, Some(&Proof::Block(plain.clone()))).unwrap();
        assert_eq!(found, [[Evidence::new(vec![0], rule.clone(), plain)]]);
        assert!(world.calls.take().is_empty());
        // Without a block of the library there is no evidence. The user learns why if the proof is theirs, and a proof
        // of an index is left out like any other bad one.
        world.blocks.borrow_mut().remove(part);
        for mine in [Proof::Block(block.clone()), Proof::Cid(key)] {
            assert_eq!(ask(&world, &rule, Some(&mine)).unwrap_err().text, format!("No block {part}"));
        }
        assert!(ask(&world, &rule, None).unwrap().is_empty());
        // A proof with this library for a rule on another model.
        let error = ask(&world, &Rule::plain(&rule[..]), Some(&Proof::Block(block))).unwrap_err().text;
        assert!(error.contains("No block") || error.contains("not the model of this rule"), "{error}");
    }

    #[test]
    fn the_libraries_of_linked_proofs_rest_on_each_other() {
        let mut world = world();
        let base = identity::model_cid(&Text::default());
        let (low, lower) = shelve(&world, &base, "lower\n");
        let (high, upper) = shelve(&world, &low, "upper\n");
        let (side, _) = shelve(&world, &low, "beside\n");
        let named =
            |name: &str, key: &str, header: Header| proof(name, PROXY, &Header { library: Some(key.into()), ..header });
        let linked = Header { premises: vec![(vec![0], key("leaf"))], ..Header::new(Claim::Pass) };
        let top = world.offer(&key("target"), PROXY, &named("target", &high, linked));
        world.offer(&key("leaf"), PROXY, &named("leaf", &side, Header::new(Claim::Pass)));
        let mut found = vec![];
        let mut ask = |world: &Fake| {
            found.clear();
            let target = key("target");
            resolve(
                world,
                &target,
                &world.rules[&target],
                &[PROXY.to_vec()],
                None,
                &mut Tried::default(),
                &mut |evidence| {
                    found.push(evidence);
                    Ok(true)
                },
            )
            .unwrap();
            found.clone()
        };
        // One proof of the premise has a library beside the ones of the parent, and the user reads that.
        assert!(ask(&world).is_empty());
        let said = world.err.take();
        assert!(said.contains("Leaving out a proof.") && said.contains(&side) && said.contains(&high), "{said}");
        // Another one of the same premise fits.
        let leaf = world.offer(&key("leaf"), PROXY, &named("leaf", &low, Header::new(Claim::Pass)));
        let [evidence] = &ask(&world)[..] else { panic!("expected one candidate") };
        let cids: Vec<_> = evidence.iter().map(|part| cid(&part.proof, Codec::Raw)).collect();
        assert_eq!(cids, [leaf, top]);
        assert_eq!(evidence[0].libraries, std::slice::from_ref(&lower));
        assert_eq!(evidence[1].libraries, [lower, upper]);
    }

    #[test]
    fn proofs_that_do_not_fit_together_use_up_no_replay() {
        let mut world = world();
        let (low, _) = shelve(&world, &identity::model_cid(&Text::default()), "lower\n");
        let named =
            |name: &str, key: &str, header: Header| proof(name, PROXY, &Header { library: Some(key.into()), ..header });
        let linked = Header { premises: vec![(vec![0], key("leaf"))], ..Header::new(Claim::Pass) };
        // More proofs of the target than one check replays, on libraries beside the one of the premise. The last fits.
        let sides: Vec<_> = (1..MAX_OFFERS).map(|at| shelve(&world, &low, &format!("beside {at}\n")).0).collect();
        let (other, _) = shelve(&world, &low, "of the premise\n");
        for side in sides.iter().chain([&other]) {
            world.offer(&key("target"), PROXY, &named("target", side, linked.clone()));
        }
        let (more, _) = shelve(&world, &low, "of another proof of the premise\n");
        for library in [&more, &other] {
            world.offer(&key("leaf"), PROXY, &named("leaf", library, Header::new(Claim::Pass)));
        }
        let (target, mut found) = (key("target"), 0);
        resolve(&world, &target, &world.rules[&target], &[PROXY.to_vec()], None, &mut Tried::default(), &mut |_| {
            found += 1;
            Ok(true)
        })
        .unwrap();
        assert!(world.err.take().matches("Leaving out a proof.").count() > MAX_REPLAYS);
        assert_eq!(found, 1);
    }

    #[test]
    fn an_error_of_the_receiver_is_no_failed_search() {
        let mut world = world();
        offer(&mut world, "target", PROXY, &[], "");
        let (target, codes) = (key("target"), [PROXY.to_vec()]);
        let err = resolve(&world, &target, &world.rules[&target], &codes, None, &mut Tried::default(), &mut |_| {
            Err(Error::new(Kind::Ipfs, "mine"))
        });
        assert_eq!(err.unwrap_err().text, "mine");
    }

    fn at(address: &str, code: &[u8]) -> Snapshot {
        let mut snapshot = Snapshot::local(code.to_vec());
        (snapshot.address, snapshot.block_hash) = (Some(address.into()), Some("0xef".into()));
        snapshot
    }

    fn names(table: &str) -> Vec<String> {
        inputs::names(format!("{table}\n").as_bytes()).unwrap()
    }

    #[test]
    fn one_block_separate_owners_and_shared_code() {
        let mut world = Fake::new();
        world.contracts.insert("child".into(), Snapshot::local(IMPL.into()));
        for (address, owner) in [("first", 42), ("second", 77)] {
            world.values.insert((address.into(), "storage:0".into()), owner.into());
            world.links.insert((address.into(), "code:1".into()), "child".into());
        }
        let wallet = Wallet::from([("owner".into(), 42.into())]);
        let targets = [at("first", PROXY), at("second", PROXY)];
        let rule = names("ethotype-rule-v1 code:1 storage:0 wallet:owner");
        let found = observe(&world, &targets, &rule, &wallet).unwrap();
        assert_eq!(found.codes, [PROXY, IMPL]);
        assert_eq!(found.addresses, [["child"], ["child"]]);
        assert_eq!(found.rows, [[U256::from(42), 42.into()], [77.into(), 42.into()]]);
        let expected = [
            "observe first storage:0",
            "dependency first code:1",
            "at child",
            "observe second storage:0",
            "dependency second code:1",
        ];
        assert_eq!(world.calls.take(), expected);
        assert!(observe(&world, &targets, &rule, &Wallet::new()).is_err());
    }

    #[test]
    fn nested_paths_use_the_storage_of_the_parent() {
        let mut world = Fake::new();
        world.contracts.insert("second".into(), at("second", IMPL));
        world.contracts.insert("child".into(), at("child", b"\x01"));
        for (parent, source, child) in
            [("first", "code:1", "second"), ("second", "code:2", "child"), ("first", "code:2", "child")]
        {
            world.links.insert((parent.into(), source.into()), child.into());
        }
        let rule = names("ethotype-rule-v1 code:1 code:1/2 code:2");
        let found = observe(&world, &[at("first", PROXY)], &rule, &Wallet::new()).unwrap();
        assert_eq!(found.codes, [PROXY, IMPL, b"\x01", b"\x01"]);
        assert_eq!(
            (found.addresses, found.rows),
            (vec![["second", "child", "child"].map(String::from).to_vec()], vec![vec![]])
        );
        assert_eq!(world.called("at"), 2);
    }

    #[test]
    fn observations_need_one_block() {
        let world = Fake::new();
        let (file, first, rule) = (Snapshot::local(PROXY.into()), at("first", PROXY), names("ethotype-rule-v1"));
        let mut later = at("second", PROXY);
        later.block_hash = Some("0xee".into());
        let ask = |targets: &[Snapshot], rule: &[String]| observe(&world, targets, rule, &Wallet::new());
        assert!(ask(std::slice::from_ref(&file), &rule).is_ok());
        assert!(ask(std::slice::from_ref(&file), &names("ethotype-rule-v1 code:1")).is_err());
        assert!(ask(&[file.clone(), file], &rule).is_err());
        assert!(ask(&[first.clone(), later], &rule).is_err());
        assert_eq!(
            ask(&[first.clone(), at("second", IMPL)], &rule).unwrap_err().text,
            "Batch requires the same ordered runtimes"
        );
        assert!(ask(&[], &rule).is_err());
        assert!(ask(&vec![first; limits::ROWS + 1], &rule).is_err());
        assert!(world.calls.take().is_empty());
    }
}
