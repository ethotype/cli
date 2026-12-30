//! What a command publishes, and how it becomes a part of the document that a domain names.
//!
//! One document has everything that a publisher says. So whoever publishes begins with the present one and changes only
//! what the command is about. What withholds a verdict never gets lost on the way: a replacement stays until somebody
//! withdraws it by name.
use crate::{
    catalog::Catalog,
    composition,
    content::{Codec, cid},
    document::{self, Document, Model, Others, Page, Place, Proof, Replaced, Row, Rule},
    error::Result,
    limits, need,
    notices::utc,
    property_dag::{self, Get},
};
use std::collections::{BTreeMap, BTreeSet};

/// What one command publishes.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Part {
    /// Whether the rules and the places here are all that the publisher has. A project can be one of several, so its
    /// names stand beside those that are there.
    pub whole: bool,
    /// None says nothing about rules.
    pub rules: Option<Vec<Rule>>,
    pub replaced: Vec<Replaced>,
    /// What is no longer replaced, each by its ID.
    pub withdrawn: Vec<String>,
    pub places: Option<Vec<Place>>,
    /// None says nothing about what a model is called.
    pub models: Option<Vec<Model>>,
    /// They are added to those that are there.
    pub proofs: Vec<Proof>,
    pub indexers: Option<Vec<String>>,
}

/// A document that is ready to go out.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Whole {
    pub document: Document,
    /// Pages that have to be there before it.
    pub pages: Vec<Page>,
    /// What has changed, for the user.
    pub said: Vec<String>,
}

impl Whole {
    pub fn raw(&self) -> Result<Vec<u8>> {
        self.document.raw()
    }

    pub fn key(&self) -> Result<String> {
        Ok(cid(&self.raw()?, Codec::Dag))
    }
}

/// The rows for the rules of a catalog. `model` gives the CID of the model of a rule by its name.
pub fn rules(catalog: &Catalog, model: &dyn Fn(&str) -> Result<String>) -> Result<Vec<Rule>> {
    let row = |(name, key): (&String, &String)| {
        let text = |field: &str| catalog.notes.get(name).and_then(|note| note.get(field)).cloned();
        Ok(Rule {
            name: name.clone(),
            rule: key.clone(),
            model: model(name)?,
            summary: text("summary"),
            fail: text("fail"),
            details: text("details"),
            names: catalog.names.get(name).cloned(),
            others: Others::new(),
        })
    };
    catalog.entries.iter().map(row).collect()
}

/// Put this part into the document that a publisher has. `get` reads the blocks of what the part names, so that a reader
/// finds them in the document.
pub fn make(old: Document, part: &Part, get: Get) -> Result<Whole> {
    let mut said = vec![];
    let blocks = old.blocks.clone();
    let before = old.clone();
    let mut new = old;
    replace(&mut new, part, &mut said)?;
    name(&mut new, &before, part, &mut said)?;
    place(&mut new, &before, part, &mut said)?;
    describe(&mut new, &before, part, &mut said);
    prove(&mut new, part, &mut said);
    said.extend(lacking(&new, part, get));
    if let Some(indexers) = &part.indexers
        && *indexers != new.indexers
    {
        said.push(format!("indexers: {}", if indexers.is_empty() { "none".into() } else { indexers.join(", ") }));
        new.indexers = indexers.clone();
    }
    new.sort();
    // Whoever follows a circle gets an error, so it must not go out.
    for row in &new.replaced {
        document::current(&new.replaced, &row.old)?;
    }
    let mine: BTreeSet<&str> = part
        .rules
        .iter()
        .flatten()
        .map(|rule| &*rule.rule)
        .chain(part.proofs.iter().map(|proof| &*proof.proof))
        .collect();
    new.blocks = beside(&new, &blocks, &|key| mine.contains(key), get);
    let (document, pages) = new.shrink(get)?;
    if !pages.is_empty() {
        said.push("The document is full, so its proofs move into a page of their own.".into());
    }
    Ok(Whole { document, pages, said })
}

/// A document for an indexer: proofs with what Lean needs to check them, as far as there is room. Returns the CIDs of
/// what has none too.
pub fn loose(proofs: &[Proof], get: Get) -> Result<(Document, Vec<String>)> {
    let mut document = Document { proofs: proofs.to_vec(), ..Document::default() };
    document.sort();
    document.proofs.dedup();
    let mut more: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for proof in &document.proofs {
        document.blocks.push(get(&proof.proof, limits::BLOCK)?);
        // Whoever has published the rule has its blocks, but not those of a library that this author has made.
        let mut keys = vec![];
        property_dag::blocks(get, &proof.rule, &mut keys)?;
        let known = keys.len();
        proof.library.iter().try_for_each(|library| property_dag::blocks(get, library, &mut keys))?;
        for key in keys.drain(known..).chain(proof.code.clone()) {
            more.insert(key.clone(), get(&key, limits::BLOCK)?);
        }
    }
    document.raw()?;
    let (mut more, mut left): (Vec<_>, _) = (more.into_iter().collect(), vec![]);
    more.sort_by_key(|(key, block)| (block.len(), key.clone()));
    for (key, block) in more {
        document.blocks.push(block);
        if document.raw().is_err() {
            document.blocks.pop();
            left.push(key);
        }
    }
    Ok((document, left))
}

/// Keep what a later version has added to a row, if this version writes the row again.
fn inherit(others: &mut Others, old: Option<&Others>) {
    for (name, value) in old.into_iter().flatten() {
        others.entry(name.clone()).or_insert_with(|| value.clone());
    }
}

fn replace(new: &mut Document, part: &Part, said: &mut Vec<String>) -> Result {
    for old in &part.withdrawn {
        need!(!part.replaced.iter().any(|row| row.old == *old), "{old} is both withdrawn and replaced");
        if new.replaced.iter().any(|row| row.old == *old) {
            new.replaced.retain(|row| row.old != *old);
            said.push(format!("{old} is no longer replaced"));
        }
    }
    for row in &part.replaced {
        let (mut row, known) = (row.clone(), new.replaced.iter().find(|known| known.old == row.old));
        inherit(&mut row.others, known.map(|known| &known.others));
        if known != Some(&row) {
            said.push(format!("{} is {}. {}", row.old, row.kind, row.reason));
        }
        new.replaced.retain(|known| known.old != row.old);
        new.replaced.push(row);
    }
    Ok(())
}

/// The names and their rules. A rule that loses its name to another one leaves a row that leads from one to the other.
fn name(new: &mut Document, before: &Document, part: &Part, said: &mut Vec<String>) -> Result {
    let Some(rules) = &part.rules else { return Ok(()) };
    let same = |rule: &Rule| before.rules.iter().find(|known| (&known.name, &known.rule) == (&rule.name, &rule.rule));
    let mut rules = rules.clone();
    for rule in &mut rules {
        let known = same(rule);
        inherit(&mut rule.others, known.map(|known| &known.others));
    }
    let named = |rule: &Rule| rules.iter().any(|known| known.name == rule.name);
    let gone: Vec<_> = new.rules.iter().filter(|rule| !named(rule)).map(|rule| rule.name.clone()).collect();
    new.rules.retain(|rule| !part.whole && !named(rule));
    new.rules.extend(rules.iter().cloned());
    // Whoever publishes a rule under a name wants it to be used, so what has replaced it once is not newer any more.
    let published: BTreeSet<_> = new.rules.iter().map(|rule| rule.rule.clone()).collect();
    let mine = |row: &Replaced| part.replaced.iter().any(|known| known.old == row.old);
    new.replaced.retain(|row| row.is_wrong() || mine(row) || !published.contains(&row.old));
    for rule in &rules {
        let line = match before.rules.iter().find(|known| known.name == rule.name) {
            None => "new".into(),
            Some(known) if known == rule => continue,
            Some(known) if known.rule == rule.rule => "described in another way".into(),
            Some(known) => {
                if !published.contains(&known.rule) && !new.replaced.iter().any(|row| row.old == known.rule) {
                    new.replaced.push(Replaced {
                        old: known.rule.clone(),
                        by: Some(rule.rule.clone()),
                        kind: document::OUTDATED.into(),
                        reason: format!("There is a newer version of {}.", rule.name),
                        ..Replaced::default()
                    });
                }
                format!("{} -> {}", known.rule, rule.rule)
            }
        };
        said.push(format!("rule {}: {line}", rule.name));
    }
    if !gone.is_empty() {
        said.push(format!("{}: {}", if part.whole { "gone" } else { "kept" }, gone.join(", ")));
    }
    for rule in &new.rules {
        let wrong = new.replaced.iter().any(|row| row.old == rule.rule && row.is_wrong());
        need!(
            !wrong,
            "This would publish {} under the name {}, and call it wrong at the same time",
            rule.rule,
            rule.name
        );
    }
    Ok(())
}

/// Which chain a model describes. The whole list of a publisher takes the place of the one before. A project speaks about
/// its own models.
fn place(new: &mut Document, before: &Document, part: &Part, said: &mut Vec<String>) -> Result {
    let Some(places) = &part.places else { return Ok(()) };
    // A row without a model speaks against the models of others too, so it goes only if this one says the same.
    let same = |row: &Place, known: &Place| row.model.is_some() || row.from == known.from;
    let about = |known: &Place| {
        places.iter().any(|row| (&row.chain, &row.model) == (&known.chain, &known.model) && same(row, known))
    };
    new.places.retain(|known| !part.whole && !about(known));
    for row in places {
        let (mut row, order) = (row.clone(), row.order());
        inherit(&mut row.others, before.places.iter().find(|known| known.order() == order).map(|known| &known.others));
        new.places.push(row);
    }
    new.places.sort_by_cached_key(Row::order);
    new.places.dedup_by(|second, first| second.order() == first.order());
    if new.places == before.places {
        return Ok(());
    }
    for row in new.places.iter().filter(|row| !before.places.contains(row)) {
        let model = row.model.as_deref().unwrap_or("nobody has described it");
        said.push(format!("{} from {} on: {model}", row.chain, utc(row.from)));
    }
    for row in before.places.iter().filter(|row| !new.places.contains(row)) {
        said.push(format!("{} from {} on: no longer said", row.chain, utc(row.from)));
    }
    // A row can end the model of somebody who does not expect that.
    let known = document::ended(&before.places);
    for ended in document::ended(&new.places).into_iter().filter(|ended| !known.contains(ended)) {
        said.push(format!("From {} on, the list does not name {} for {}.", utc(ended.from), ended.model, ended.chain));
    }
    said.extend(gaps(&new.places));
    Ok(())
}

/// What the models are called. The whole list of a publisher takes the place of the one before. A project speaks about the
/// models that it names, and the words about the others stay.
fn describe(new: &mut Document, before: &Document, part: &Part, said: &mut Vec<String>) {
    let Some(models) = &part.models else { return };
    new.models.retain(|known| !part.whole && !models.iter().any(|row| row.model == known.model));
    for row in models {
        let (mut row, known) = (row.clone(), before.models.iter().find(|known| known.model == row.model));
        inherit(&mut row.others, known.map(|known| &known.others));
        match known {
            None => said.push(format!("model {}: {}", row.name, row.model)),
            Some(known) if *known == row => {}
            Some(known) if known.name == row.name => said.push(format!("model {}: described in another way", row.name)),
            Some(known) => said.push(format!("model {}: it was {}", row.name, known.name)),
        }
        new.models.push(row);
    }
    let kept = |known: &&Model| !new.models.iter().any(|row| row.model == known.model);
    said.extend(before.models.iter().filter(kept).map(|gone| format!("model {}: no longer described", gone.name)));
}

/// Forks of Ethereum chains that do not follow from the one before. Then a row lacks, or a time is wrong.
fn gaps(places: &[Place]) -> Vec<String> {
    let mut forks: BTreeMap<(&str, u64), &str> = BTreeMap::new();
    for row in places.iter().filter(|row| row.chain.starts_with(document::ETHEREUM)) {
        forks.extend(row.fork.as_deref().map(|fork| ((&*row.chain, row.from), fork)));
    }
    let rows: Vec<_> = forks.into_iter().collect();
    let pairs = rows.windows(2).filter(|pair| pair[0].0.0 == pair[1].0.0);
    let wrong = pairs.filter_map(|pair| {
        let ((chain, from), fork) = pair[1];
        let expected = document::next_fork(pair[0].1, from).ok()?;
        (expected != fork).then(|| {
            format!(
                "WARNING {chain} has the fork {fork} from {} on, and after {} it would be {expected}. A fork between \
                 the two is missing, or a time or an ID is wrong.",
                utc(from),
                pair[0].1
            )
        })
    });
    wrong.collect()
}

/// Add the proofs. The new ones come first if there is no room for all that answer the same question.
fn prove(new: &mut Document, part: &Part, said: &mut Vec<String>) {
    let known: BTreeMap<_, _> = new.proofs.iter().map(|proof| (proof.order(), proof.clone())).collect();
    let fresh = part.proofs.iter().filter(|proof| !known.contains_key(&proof.order())).count();
    let mut count: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let (mut kept, mut left, mut codes) = (vec![], 0, BTreeSet::new());
    for proof in part.proofs.iter().chain(&new.proofs) {
        if !seen.insert(proof.order()) {
            continue;
        }
        let same = count.entry((proof.rule.clone(), proof.contract.clone())).or_default();
        *same += 1;
        if *same > document::TRIES {
            left += 1;
            continue;
        }
        // The code that is there already stays, also if this command does not send it.
        let (mut proof, before) = (proof.clone(), known.get(&proof.order()));
        if before.is_some_and(|before| before.code.is_none()) {
            codes.extend(proof.code.clone());
        }
        proof.code = proof.code.or_else(|| before.and_then(|before| before.code.clone()));
        inherit(&mut proof.others, before.map(|before| &before.others));
        kept.push(proof);
    }
    new.proofs = kept;
    match fresh {
        0 => {}
        1 => said.push("1 new proof".into()),
        _ => said.push(format!("{fresh} new proofs")),
    }
    match codes.len() {
        0 => {}
        1 => said.push("the code of 1 contract is there now".into()),
        count => said.push(format!("the code of {count} contracts is there now")),
    }
    if left > 0 {
        let most = document::TRIES;
        let proofs = if left == 1 { "proof" } else { "proofs" };
        said.push(format!(
            "{left} {proofs} left out, because there are {most} others about the same rule and contract"
        ));
    }
}

/// Rules that a new proof takes for granted and that no proof here shows. A reader has to find such a proof elsewhere.
fn lacking(new: &Document, part: &Part, get: Get) -> Vec<String> {
    let premises = |proof: &Proof| {
        let block = get(&proof.proof, limits::BLOCK).ok()?;
        Some(composition::about(&composition::unpack(&block).ok()?)?.premises)
    };
    let mut lines = vec![];
    for proof in &part.proofs {
        for rule in premises(proof).unwrap_or_default() {
            if new.older.is_empty() && !new.proofs.iter().any(|proof| proof.rule == rule) {
                lines.push(format!("{} needs a proof of {rule}, and none is listed here", proof.proof));
            }
        }
    }
    lines
}

/// The small blocks that a reader asks for next: the rules with what they link, and the proofs with their libraries. What
/// was in the document stays if something still links it. Everything else is only read for the rows that are new.
fn beside(document: &Document, old: &[Vec<u8>], mine: &dyn Fn(&str) -> bool, get: Get) -> Vec<Vec<u8>> {
    let before = Document { blocks: old.to_vec(), ..Document::default() };
    let mut found: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut add = |key: &str, new: bool| -> Option<Vec<u8>> {
        if let Some(block) = found.get(key) {
            return Some(block.clone());
        }
        let read = || if new { get(key, limits::BLOCK).ok() } else { None };
        let block = before.block(key).map(<[u8]>::to_vec).or_else(read)?;
        found.insert(key.into(), block.clone());
        Some(block)
    };
    for rule in &document.rules {
        let new = mine(&rule.rule);
        let block = add(&rule.rule, new);
        if let Some((_, expression)) = block.and_then(|block| property_dag::links(&block).ok()) {
            add(&expression, new);
        }
        for key in [Some(&rule.model), rule.names.as_ref()].into_iter().flatten() {
            add(key, new);
        }
    }
    for proof in &document.proofs {
        let new = mine(&proof.proof);
        add(&proof.proof, new);
        proof.library.iter().for_each(|library| drop(add(library, new)));
    }
    found.into_values().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        composition::{Claim, Header},
        content::{hex, sha256},
        identity, models,
        world::{World, fake::Fake},
    };

    fn key(text: &str) -> String {
        cid(text.as_bytes(), Codec::Dag)
    }

    fn rule(name: &str, rule: &str) -> Rule {
        Rule { name: name.into(), rule: key(rule), model: key("model"), ..Rule::default() }
    }

    fn proof(text: &str) -> Proof {
        Proof {
            rule: key("rule"),
            contract: "07".repeat(32),
            proof: cid(text.as_bytes(), Codec::Raw),
            library: None,
            code: None,
            others: Others::new(),
        }
    }

    fn replaced(old: &str, kind: &str) -> Replaced {
        let by = (kind == document::OUTDATED).then(|| key("by"));
        Replaced { old: key(old), by, kind: kind.into(), reason: "Because.".into(), ..Replaced::default() }
    }

    fn place(from: u64, fork: Option<&str>, model: Option<&str>) -> Place {
        Place {
            chain: "eip155:1".into(),
            from,
            fork: fork.map(String::from),
            model: model.map(key),
            ..Place::default()
        }
    }

    fn model(of: &str, name: &str) -> Model {
        Model { model: key(of), name: name.into(), ..Model::default() }
    }

    fn nothing(_: &str, _: usize) -> Result<Vec<u8>> {
        Err(crate::invalid!("offline"))
    }

    fn put(old: &Document, part: &Part) -> Whole {
        make(old.clone(), part, &nothing).unwrap()
    }

    /// The last rule that somebody with this one is led to.
    fn current(rows: &[Replaced], old: &str) -> String {
        document::current(rows, &key(old)).unwrap().last().map_or(key(old), |last| last.to_string())
    }

    fn named(rules: &[Rule]) -> Part {
        Part { rules: Some(rules.to_vec()), ..Part::default() }
    }

    #[test]
    fn a_new_rule_under_an_old_name() {
        let one = put(&Document::default(), &named(&[rule("a", "1"), rule("b", "2")]));
        assert_eq!(one.said, ["rule a: new", "rule b: new"]);
        let two = put(&one.document, &named(&[rule("a", "3")]));
        assert_eq!(two.said, [format!("rule a: {} -> {}", key("1"), key("3")), "kept: b".into()]);
        assert_eq!(current(&two.document.replaced, "1"), key("3"));
        // The same thing again changes nothing.
        let again = put(&two.document, &named(&[rule("a", "3")]));
        assert_eq!((&again.document, &again.said[..]), (&two.document, &["kept: b".to_string()][..]));
        // Another one follows, and whoever has the first one is led to the last one.
        let three = put(&two.document, &named(&[rule("a", "4")])).document;
        assert_eq!(current(&three.replaced, "1"), key("4"));
        // Back to the first one. Nothing leads away from what is published.
        let back = put(&three, &named(&[rule("a", "1")])).document;
        assert_eq!(current(&back.replaced, "4"), key("1"));
        assert_eq!(current(&back.replaced, "1"), key("1"));
        // Two rules that change their names stay both, and so does one that gets another name.
        let turned = put(&one.document, &named(&[rule("a", "2"), rule("b", "1")])).document;
        let moved = put(&one.document, &named(&[rule("a", "5"), rule("c", "1")])).document;
        assert!(turned.replaced.is_empty() && moved.replaced.is_empty());
        // Another description is no other rule.
        let words = Rule { summary: Some("Can the owner leave?".into()), ..rule("a", "1") };
        let said = put(&one.document, &named(&[words]));
        assert!(said.document.replaced.is_empty() && said.said[0] == "rule a: described in another way");
        // Only a whole list takes names away.
        let whole = put(&one.document, &Part { whole: true, ..named(&[rule("b", "2")]) });
        assert_eq!((whole.document.rules.len(), &whole.said[..]), (1, &["gone: a".to_string()][..]));
    }

    #[test]
    fn a_warning_stays_until_somebody_withdraws_it() {
        let say = |rows: &[Replaced]| Part { replaced: rows.to_vec(), ..Part::default() };
        let old =
            put(&Document::default(), &say(&[replaced("1", "wrong"), replaced("2", document::OUTDATED)])).document;
        assert_eq!(old.replaced.len(), 2);
        // Neither an empty list nor another command does.
        for part in [Part { whole: true, ..named(&[]) }, say(&[]), named(&[rule("a", "3")])] {
            assert_eq!(put(&old, &part).document.replaced, old.replaced);
        }
        let took = put(&old, &Part { withdrawn: vec![key("1"), key("other")], ..Part::default() });
        assert_eq!(took.document.replaced, [replaced("2", document::OUTDATED)]);
        assert_eq!(took.said, [format!("{} is no longer replaced", key("1"))]);
        // One row for each, and the last word counts.
        let other = put(&old, &say(&[replaced("2", "wrong")])).document;
        assert_eq!(other.replaced.iter().filter(|row| row.is_wrong()).count(), 2);
        let both = Part { withdrawn: vec![key("1")], ..say(&[replaced("1", "wrong")]) };
        assert!(make(old.clone(), &both, &nothing).unwrap_err().text.contains("both withdrawn and replaced"));
        // Nobody can recommend a rule and call it wrong.
        let err = make(old, &named(&[rule("a", "1")]), &nothing).unwrap_err().text;
        assert!(err.contains("call it wrong at the same time"), "{err}");
        // Whoever follows the rows has to arrive somewhere.
        let lead = |old: &str, by: &str| Replaced { by: Some(key(by)), ..replaced(old, document::OUTDATED) };
        assert!(make(Document::default(), &say(&[lead("1", "2"), lead("2", "1")]), &nothing).is_err());
    }

    #[test]
    fn places_of_a_project_and_of_a_whole_list() {
        let say = |whole: bool, rows: &[Place]| Part { whole, places: Some(rows.to_vec()), ..Part::default() };
        let old =
            put(&Document::default(), &say(true, &[place(10, None, Some("m")), place(10, None, Some("n"))])).document;
        // A project says something about its own model alone.
        let own = put(&old, &say(false, &[place(20, None, Some("n"))]));
        assert_eq!(own.document.places, [place(10, None, Some("m")), place(20, None, Some("n"))].map(|row| row));
        assert!(own.said.iter().any(|line| line.contains("no longer said")), "{:?}", own.said);
        assert_eq!(put(&old, &say(true, &[place(10, None, Some("m"))])).document.places.len(), 1);
        assert_eq!(put(&old, &Part { whole: true, ..Part::default() }).document.places, old.places);
        // A fork that nobody has described ends every model before it, and the user reads that.
        let ends = put(&old, &say(false, &[place(30, None, None)]));
        assert_eq!(ends.document.places.len(), 3);
        assert_eq!(ends.said.iter().filter(|line| line.ends_with(" for eip155:1.")).count(), 2);
        assert!(put(&ends.document, &say(false, &[place(30, None, None)])).said.is_empty());
        // Without that row, the models before it would count again. Only the whole list can take it away.
        let later = put(&ends.document, &say(false, &[place(40, None, None)])).document;
        assert_eq!(later.places.len(), 4);
        assert_eq!(put(&later, &say(true, &[place(10, None, Some("m"))])).document.places.len(), 1);
    }

    #[test]
    fn names_of_models_of_a_project_and_of_a_whole_list() {
        let say = |whole: bool, rows: &[Model]| Part { whole, models: Some(rows.to_vec()), ..Part::default() };
        let first = put(&Document::default(), &say(true, &[model("m", "evm"), model("n", "tiny")]));
        assert_eq!(first.said, [format!("model evm: {}", key("m")), format!("model tiny: {}", key("n"))]);
        let old = first.document;
        // A project speaks about the models that it names. The words about the others stay.
        let gaps = Model { gaps: Some("It has no gas.".into()), ..model("n", "tiny") };
        let own = put(&old, &say(false, std::slice::from_ref(&gaps)));
        assert_eq!(own.said, ["model tiny: described in another way"]);
        assert!(own.document.models.contains(&gaps) && own.document.models.contains(&model("m", "evm")));
        assert_eq!(put(&old, &say(false, &[model("n", "small")])).said, ["model small: it was tiny"]);
        // The same again changes nothing, and neither does a command that says nothing about models.
        assert!(put(&own.document, &say(false, &[gaps])).said.is_empty());
        for part in [Part { whole: true, ..Part::default() }, named(&[rule("a", "1")])] {
            assert_eq!(put(&old, &part).document.models, old.models);
        }
        // Only a whole list takes words away.
        let whole = put(&old, &say(true, &[model("m", "evm")]));
        assert_eq!(
            (whole.document.models.len(), &whole.said[..]),
            (1, &["model tiny: no longer described".to_string()][..])
        );
        assert!(put(&old, &say(true, &[])).document.models.is_empty());
        // The rows are in the order of a document, whatever the order here.
        let turned = put(&Document::default(), &say(false, &[model("n", "tiny"), model("m", "evm")])).document;
        assert_eq!(turned.models, old.models);
    }

    /// A later version can add keys to a row. Whoever publishes the row again with this version keeps them.
    #[test]
    fn keys_of_a_later_version_stay() {
        let later = || Others::from([("later".to_string(), crate::cbor::Value::Text("x".into()))]);
        let part = Part {
            rules: Some(vec![rule("a", "1")]),
            replaced: vec![replaced("2", "wrong")],
            places: Some(vec![place(10, None, Some("m"))]),
            models: Some(vec![model("m", "evm")]),
            proofs: vec![proof("3")],
            ..Part::default()
        };
        let mut old = put(&Document::default(), &part).document;
        old.models[0].others = later();
        old.rules[0].others = later();
        old.replaced[0].others = later();
        old.places[0].others = later();
        old.proofs[0].others = later();
        for whole in [false, true] {
            let new = put(&old, &Part { whole, ..part.clone() });
            assert_eq!((new.document, new.said), (old.clone(), vec![]));
        }
        // What is new has none of them.
        let new = put(&old, &named(&[rule("a", "4")])).document;
        assert!(new.rules[0].others.is_empty() && new.replaced.iter().any(|row| row.others.is_empty()));
    }

    /// The ID of a fork follows from the one before it and its time, so a mistake shows.
    #[test]
    fn a_fork_that_does_not_follow() {
        let next = document::next_fork("0x07c9462e", 1_800_974_423).unwrap();
        let rows = |fork: &str| {
            [place(1_767_747_671, Some("0x07c9462e"), Some("m")), place(1_800_974_423, Some(fork), Some("n"))]
        };
        let said = |fork: &str| {
            let part = Part { places: Some(rows(fork).to_vec()), ..Part::default() };
            put(&Document::default(), &part).said.iter().filter(|line| line.starts_with("WARNING")).count()
        };
        assert_eq!((said(&next), said("0x00000001")), (0, 1));
    }

    #[test]
    fn new_proofs_come_before_old_ones() {
        let add = |old: &Document, names: &[&str]| {
            put(old, &Part { proofs: names.iter().map(|name| proof(name)).collect(), ..Part::default() })
        };
        let old = add(&Document::default(), &["1", "2", "3"]);
        assert_eq!((old.document.proofs.len(), &old.said[..]), (3, &["3 new proofs".to_string()][..]));
        assert!(add(&old.document, &["2"]).said.is_empty());
        // Whoever lists a proof again does not take away the code that its author has shared.
        let code = crate::content::cid_of(&proof("9").contract);
        let shared = Part { proofs: vec![Proof { code: code.clone(), ..proof("9") }], ..Part::default() };
        let again = add(&put(&Document::default(), &shared).document, &["9"]);
        assert_eq!((&again.document.proofs[0].code, again.said.len()), (&code, 0));
        // But it can add that code, and the publisher reads it.
        let later = put(&add(&Document::default(), &["9"]).document, &shared);
        assert_eq!(
            (&later.document, &later.said[..]),
            (&again.document, &["the code of 1 contract is there now".into()][..])
        );
        let full = add(&old.document, &["4", "5"]);
        assert_eq!(full.document.proofs.len(), document::TRIES);
        for name in ["4", "5"] {
            assert!(full.document.proofs.contains(&proof(name)));
        }
        assert_eq!(full.said[0], "2 new proofs");
        assert!(full.said[1].starts_with("1 proof left out, because there are 4 others"), "{:?}", full.said);
    }

    /// Whoever cannot find the proof of a premise gets no verdict, so the publisher should know.
    #[test]
    fn a_proof_that_rests_on_another_rule() {
        let block = |rule: &str, premises: &[&str]| {
            let premises = premises.iter().map(|rule| (vec![0], key(rule))).collect();
            let header = Header { premises, ..Header::new(Claim::Pass) };
            models::deflate(format!("{}\n", header.line(&key(rule), b"\x07")).as_bytes(), 6)
        };
        let blocks = [block("upper", &["lower", "other"]), block("lower", &[])];
        let rows = blocks.each_ref().map(|block| Proof::of(block).unwrap());
        let get = |key: &str, _: usize| {
            let found = blocks.iter().find(|block| cid(block, Codec::Raw) == key);
            found.cloned().ok_or_else(|| crate::invalid!("offline"))
        };
        let said = |rows: &[Proof]| {
            let part = Part { proofs: rows.to_vec(), ..Part::default() };
            make(Document::default(), &part, &get).unwrap().said
        };
        let line = |rule: &str| format!("{} needs a proof of {}, and none is listed here", rows[0].proof, key(rule));
        assert_eq!(said(&rows[..1])[1..], [line("lower"), line("other")]);
        assert_eq!(said(&rows)[1..], [line("other")]);
        assert_eq!(said(&rows[1..]).len(), 1);
    }

    #[test]
    fn proofs_for_an_indexer() {
        let world = Fake::new();
        let rule = world.publish(&models::Rule::plain("ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n"));
        let library = models::Text::cut(b"own\n").unwrap();
        let library = models::Library::new(&identity::model_cid(&models::Text::default()), library).unwrap();
        library.text.blocks().iter().for_each(|block| drop(world.block(block, Codec::Raw)));
        let own = world.block(&identity::library(&library), Codec::Dag);
        let get = |key: &str, limit: usize| world.get(key, limit);
        let row = |text: &str, code: &[u8]| Proof {
            rule: rule.clone(),
            contract: hex(&sha256(code)),
            proof: world.block(text.as_bytes(), Codec::Raw),
            library: Some(own.clone()),
            code: Some(world.block(code, Codec::Raw)),
            ..proof(text)
        };
        let (small, large) = (row("1", b"\x07"), row("2", &vec![7; limits::BLOCK - 100]));
        let (document, left) = loose(&[small.clone(), small.clone()], &get).unwrap();
        // The proof, the library with its part, and the code. Nothing of the rule, because its publisher has that.
        assert_eq!((document.proofs.len(), document.blocks.len(), left.len()), (1, 4, 0));
        for key in [&own, &small.proof, small.code.as_ref().unwrap()] {
            assert!(document.block(key).is_some(), "{key}");
        }
        assert!(document.block(&rule).is_none());
        // What has no room is named, and the rest goes.
        let (document, left) = loose(&[small, large.clone()], &get).unwrap();
        assert_eq!((document.proofs.len(), document.blocks.len(), left), (2, 5, vec![large.code.unwrap()]));
        assert!(loose(&[Proof { proof: cid(b"gone", Codec::Raw), ..row("3", b"") }], &get).is_err());
    }

    #[test]
    fn the_blocks_beside_the_rows() {
        let (one, two) = (b"one".to_vec(), b"two".to_vec());
        let part = |names: &[&Vec<u8>]| {
            let row =
                |raw: &&Vec<u8>| Proof { contract: hex(&sha256(raw)), ..proof(std::str::from_utf8(raw).unwrap()) };
            Part { proofs: names.iter().map(row).collect(), ..Part::default() }
        };
        let get = |known: &[&Vec<u8>]| {
            let known: Vec<_> = known.iter().map(|raw| raw.to_vec()).collect();
            move |key: &str, _: usize| {
                let found = known.iter().find(|raw| cid(raw, Codec::Raw) == key).cloned();
                found.ok_or_else(|| crate::invalid!("offline"))
            }
        };
        let old = make(Document::default(), &part(&[&one]), &get(&[&one])).unwrap().document;
        assert_eq!(old.blocks, std::slice::from_ref(&one));
        // The old block stays without a request, and the new one comes along.
        let both = make(old.clone(), &part(&[&two]), &get(&[&two])).unwrap().document;
        assert_eq!(both.blocks.len(), 2);
        // A block that nobody can get is no error, because the row leads to it. One that nothing links goes.
        assert_eq!(make(old, &part(&[&two]), &nothing).unwrap().document.blocks, std::slice::from_ref(&one));
        let stray = Document { blocks: vec![one], ..Document::default() };
        assert!(make(stray, &part(&[&two]), &get(&[&two])).unwrap().document.blocks == [two]);
    }
}
