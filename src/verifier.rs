//! Offline Lean replay. The caller chooses the property and supplies trusted observations.
use crate::{
    composition::{self, Claim, Header},
    error::Result,
    identity, inputs, invalid,
    lean::{
        Limit, Log,
        check::{self, Folder, Question},
        modules,
    },
    limits,
    models::{Library, Rule},
    need,
    uint::U256,
};
use std::{collections::BTreeMap, sync::Arc};

/// One rule and a compressed proof block for it, about contracts by their places in the question.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evidence {
    pub positions: Vec<usize>,
    pub rule: Rule,
    pub proof: Vec<u8>,
    /// The libraries that the proof names, from the model of the rule upwards.
    pub libraries: Vec<Arc<Library>>,
}

#[cfg(test)]
impl Evidence {
    /// With a proof that names no library.
    pub fn new(positions: Vec<usize>, rule: Rule, proof: Vec<u8>) -> Self {
        Self { positions, rule, proof, libraries: vec![] }
    }
}

/// What a proof says for one row of values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verdict {
    Pass,
    Fail,
    /// Lean accepted a proof with the claim IF, and it does not cover these values. For a user this is UNKNOWN, and it
    /// only says why.
    Uncovered,
    Unknown,
}

/// The end of the sentence about a proof that Lean accepted and that does not cover the values.
pub const UNCOVERED: &str = "covers only some inputs, and not these. So nothing is known about the rule here.";

/// Only an exact answer is a verdict.
pub fn verdict(line: &str) -> Verdict {
    match line {
        "PASS" => Verdict::Pass,
        "FAIL" => Verdict::Fail,
        check::UNCOVERED => Verdict::Uncovered,
        _ => Verdict::Unknown,
    }
}

/// The exit status for these verdicts. FAIL takes precedence over UNKNOWN, then PASS.
pub fn status(verdicts: impl IntoIterator<Item = Verdict>) -> i32 {
    let found: Vec<_> = verdicts.into_iter().collect();
    if found.contains(&Verdict::Fail) {
        1
    } else if found.is_empty() || found.iter().any(|verdict| *verdict != Verdict::Pass) {
        2
    } else {
        0
    }
}

/// The unmodified checker. Tests use another one.
pub type Ask<'a> = &'a mut dyn FnMut(Question) -> Result<String>;

pub fn lean(question: Question) -> Result<String> {
    check::ask(question, &mut Log::quiet(), Limit::seconds(limits::WAIT))
}

/// One verdict per observation row. The expected property CID is independent of the untrusted evidence, in dependency
/// order with the root last. Codes and rows follow the property's input order.
pub fn verify(prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], evidence: &[Evidence]) -> Result<Vec<Verdict>> {
    need!((1..=limits::ROWS).contains(&rows.len()), "Expected 1–{} observation rows", limits::ROWS);
    let found = replay(prop, codes, rows, evidence, &mut |question| {
        modules::private_cache(); // Tells the user if it is refused. The output of the checker stays hidden.
        lean(question)
    });
    Ok(found.unwrap_or_else(|_| vec![Verdict::Unknown; rows.len()]))
}

/// The libraries that one check loads for all of this evidence, from the model upwards. One environment of the kernel
/// holds them, so they are one chain, and each proof names a library of it or none.
pub fn libraries(evidence: &[Evidence]) -> Result<Vec<Arc<Library>>> {
    let mut chains = vec![];
    for part in evidence {
        let layers = identity::stack(part.rule.model(), &part.libraries)?;
        chains.push((layers.into_iter().map(|layer| layer.cid).collect::<Vec<_>>(), &part.libraries));
    }
    let Some((longest, found)) = chains.iter().max_by_key(|(cids, _)| cids.len()) else { return Ok(vec![]) };
    for (cids, _) in &chains {
        if let Some((other, own)) = cids.iter().zip(longest).find(|(other, own)| other != own) {
            return Err(invalid!(
                "These proofs use the libraries {own} and {other}, and neither rests on the other. One check can only \
                 load libraries that rest on each other"
            ));
        }
    }
    Ok((*found).clone())
}

/// Reconstruct the graph from the supplied blocks. Never trust how a resolver came to it. An error means UNKNOWN for
/// all rows.
fn replay(prop: &str, codes: &[Vec<u8>], rows: &[Vec<U256>], evidence: &[Evidence], ask: Ask) -> Result<Vec<Verdict>> {
    let wrong = || invalid!("The evidence does not fit the question");
    let root = evidence.last().filter(|_| evidence.len() <= limits::NODES).ok_or_else(wrong)?;
    let (paths, scalars) = inputs::split(&inputs::names(&root.rule)?);
    if identity::property_id(&root.rule)? != prop
        || codes.len() != paths.len() + 1
        || !root.positions.iter().copied().eq(0..codes.len())
        || codes.iter().any(|code| !(1..=limits::CONTRACT).contains(&code.len()))
        || rows.iter().any(|row| row.len() != scalars.len())
    {
        return Err(wrong());
    }
    let (model, libraries) = (root.rule.model(), libraries(evidence)?);
    let rows: Vec<Vec<String>> = rows.iter().map(|row| row.iter().map(U256::to_string).collect()).collect();
    let mut folder = Folder::new(codes, &rows)?;
    let (mut rules, mut known, mut claim) = (BTreeMap::new(), BTreeMap::new(), Claim::Pass);
    for (at, Evidence { positions, rule, proof, libraries }) in evidence.iter().enumerate() {
        let (paths, scalars) = inputs::split(&inputs::names(rule)?);
        let last = at + 1 == evidence.len();
        if rule.model() != model
            || positions.len() != 1 + paths.len()
            || positions.iter().enumerate().any(|(at, j)| *j >= codes.len() || positions[..at].contains(j))
            || !scalars.is_empty() && !last
        {
            return Err(wrong());
        }
        let prop = identity::property_id(rule)?;
        need!(!known.contains_key(&(prop.clone(), positions.clone())), "Two proofs of the same");
        need!(proof.len() <= limits::BLOCK, "Oversized proof");
        let raw = composition::unpack(proof)?;
        let header = Header::read(&raw, &prop, &codes[positions[0]])?;
        need!(last || header.claim == Claim::Pass, "A premise needs a proof with the claim PASS");
        identity::chain(model, libraries, header.library.as_deref())?;
        let mut premises: Vec<usize> = vec![];
        for (local, child) in header.premises {
            let term: &Rule = rules.get(&child).copied().ok_or_else(wrong)?;
            let selected = composition::subjects(&paths, positions, &local, term)?;
            premises.push(*known.get(&(child, selected)).ok_or_else(wrong)?);
        }
        rules.insert(prop.clone(), rule);
        known.insert((prop, positions.clone()), at);
        folder.add(rule, &raw, positions, &premises)?;
        claim = header.claim;
    }
    let answer = ask(folder.question("check", model, &libraries)?)?;
    let found: Vec<Verdict> = answer.split('\n').map(verdict).collect();
    // The checker knows itself what a claim can say. A proof with the claim IF refutes nothing, whatever becomes of that.
    let possible = |verdict: &Verdict| match verdict {
        Verdict::Pass => claim != Claim::Fail,
        Verdict::Fail => matches!(claim, Claim::Fail | Claim::Iff),
        Verdict::Uncovered => claim == Claim::If,
        Verdict::Unknown => true,
    };
    need!(found.len() == rows.len() && found.iter().all(possible), "Lean gave an unexpected answer");
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        content::{hex, sha256},
        error::{Error, Kind},
        models::{Text, deflate},
    };
    use std::fs;

    const CODE: &[u8] = &[0, 1];
    const CHILD: &[u8] = &[0, 2];
    const RULE: &str = "ethotype-rule-v1 code:1 storage:0 wallet:owner\n";
    const LEAF: &str = "ethotype-rule-v1\n";

    fn id(rule: &str) -> String {
        identity::property_id(&Rule::plain(rule)).unwrap()
    }

    fn evidence(positions: &[usize], rule: &str, header: &Header) -> Evidence {
        let line = header.line(&id(rule), if positions[0] == 0 { CODE } else { CHILD }) + "\n";
        Evidence::new(positions.into(), Rule::plain(rule), deflate(line.as_bytes(), 6))
    }

    fn fact() -> Evidence {
        evidence(&[1], LEAF, &Header::new(Claim::Pass))
    }

    fn with(claim: Claim, premises: &[(&[usize], &str)]) -> Header {
        let premises = premises.iter().map(|(contracts, rule)| (contracts.to_vec(), id(rule))).collect();
        Header { premises, ..Header::new(claim) }
    }

    fn link() -> Evidence {
        evidence(&[0, 1], RULE, &with(Claim::Iff, &[(&[1], LEAF)]))
    }

    fn codes() -> Vec<Vec<u8>> {
        vec![CODE.into(), CHILD.into()]
    }

    fn row(values: &[u64]) -> Vec<U256> {
        values.iter().map(|&value| U256::from(value)).collect()
    }

    fn never(question: Question) -> Result<String> {
        panic!("Lean ran for {question:?}")
    }

    fn shelve(base: &str, text: &[u8]) -> (String, Arc<Library>) {
        let library = Arc::new(Library::new(base, Text::cut(text).unwrap()).unwrap());
        (identity::library_cid(&library), library)
    }

    #[test]
    fn reconstruct_graph_and_preserve_rows() {
        let mut ask = |question: Question| {
            let Question::Folder { action: "check", folder, model, libraries: [] } = question else {
                panic!("{question:?}")
            };
            let read = |name: &str| fs::read_to_string(folder.join(name)).unwrap();
            assert!(model.parts().is_empty());
            assert_eq!(read("graph"), "1 -\n0,1 0\n");
            assert_eq!(read("values"), "42 42\n77 42\n");
            assert_eq!(read("c1.hex"), "0002");
            assert_eq!(read("c1.digest"), hex(&sha256(CHILD)));
            assert_eq!(read("n1.expr"), RULE);
            assert_eq!(read("n1.proof"), with(Claim::Iff, &[(&[1], LEAF)]).line(&id(RULE), CODE) + "\n");
            Ok("PASS\nFAIL".into())
        };
        let rows = [row(&[42, 42]), row(&[77, 42])];
        let found = replay(&id(RULE), &codes(), &rows, &[fact(), link()], &mut ask).unwrap();
        assert_eq!(found, [Verdict::Pass, Verdict::Fail]);
    }

    #[test]
    fn reject_substitution_before_lean() {
        let edited = |mut part: Evidence, edit: fn(&mut Evidence)| {
            edit(&mut part);
            part
        };
        let mut many = vec![fact(); limits::NODES];
        many.push(link());
        for parts in [
            vec![],
            vec![link()],
            vec![fact(), fact(), link()],
            vec![link(), fact()],
            vec![edited(fact(), |c| c.rule = Rule::plain("ethotype-rule-v1\nc False\n")), link()],
            vec![edited(fact(), |c| c.positions = vec![0]), link()],
            vec![edited(fact(), |c| c.positions = vec![2]), link()],
            vec![edited(fact(), |c| c.proof = b"bad".into()), link()],
            vec![fact(), edited(link(), |c| c.rule = Rule::plain(RULE.replace("storage:0", "storage:3")))],
            vec![fact(), edited(link(), |c| c.positions = vec![1, 0])],
            many,
        ] {
            assert!(replay(&id(RULE), &codes(), &[row(&[42, 42])], &parts, &mut never).is_err(), "{parts:?}");
        }
    }

    #[test]
    fn a_premise_is_a_rule_that_holds() {
        // Only the claim PASS makes it a fact, and a rule with a value is none.
        for claim in [Claim::Fail, Claim::Iff, Claim::If] {
            let parts = [evidence(&[1], LEAF, &Header::new(claim)), link()];
            let error = replay(&id(RULE), &codes(), &[row(&[1, 2])], &parts, &mut never).unwrap_err().text;
            assert_eq!(error, "A premise needs a proof with the claim PASS");
        }
        let leaf = "ethotype-rule-v1 storage:0\n";
        let parts = [
            evidence(&[1], leaf, &Header::new(Claim::Pass)),
            evidence(&[0, 1], RULE, &with(Claim::If, &[(&[1], leaf)])),
        ];
        assert!(replay(&id(RULE), &codes(), &[row(&[1, 2])], &parts, &mut never).is_err());
        // The proof that uses it can have every claim. FAIL and PASS are for rules without values.
        for (claim, said) in [(Claim::Pass, "PASS"), (Claim::Fail, "FAIL")] {
            let rule = "ethotype-rule-v1 code:1\n";
            let parts = [fact(), evidence(&[0, 1], rule, &with(claim, &[(&[1], LEAF)]))];
            let found = replay(&id(rule), &codes(), &[vec![]], &parts, &mut |_| Ok(said.into())).unwrap();
            assert_eq!(found, [verdict(said)]);
        }
    }

    #[test]
    fn reject_undeclared_relative_paths_even_for_identical_code() {
        let parent = "ethotype-rule-v1 code:1 code:2 code:1/2\n";
        let child = "ethotype-rule-v1 code:2\n";
        let linked = |positions: &[usize], rule, premise: (&[usize], &str)| {
            let line = with(Claim::Pass, &[premise]).line(&id(rule), CODE) + "\n";
            Evidence::new(positions.into(), Rule::plain(rule), deflate(line.as_bytes(), 6))
        };
        // The intermediate subject's slot 2 must map to position 3. Position 2
        // refers to the original target's slot 2 and is not interchangeable.
        let root = linked(&[0, 1, 2, 3], parent, (&[1, 2], child));
        let mid = linked(&[1, 2], child, (&[1], LEAF));
        let line = Header::new(Claim::Pass).line(&id(LEAF), CODE) + "\n";
        let leaf = Evidence::new(vec![2], Rule::plain(LEAF), deflate(line.as_bytes(), 6));
        let codes = vec![CODE.to_vec(); 4];
        assert!(replay(&id(parent), &codes, &[vec![]], &[leaf.clone(), mid, root], &mut never).is_err());
        // The same graph with the right positions reaches Lean.
        let root = linked(&[0, 1, 2, 3], parent, (&[1, 3], child));
        let mid = linked(&[1, 3], child, (&[1], LEAF));
        let leaf = Evidence { positions: vec![3], ..leaf };
        assert!(replay(&id(parent), &codes, &[vec![]], &[leaf, mid, root], &mut |_| Ok("PASS".into())).is_ok());
    }

    #[test]
    fn reject_bad_observations_and_unexpected_property() {
        let parts = [fact(), link()];
        let good = [row(&[1, 2])];
        for codes in [
            vec![],
            vec![CODE.to_vec()],
            vec![CODE.to_vec(), vec![]],
            vec![CHILD.to_vec(), CODE.to_vec()],
            vec![CODE.to_vec(), CHILD.to_vec(), CODE.to_vec()],
            vec![CODE.to_vec(), vec![0; limits::CONTRACT + 1]],
        ] {
            assert!(replay(&id(RULE), &codes, &good, &parts, &mut never).is_err());
        }
        for bad in [row(&[]), row(&[0]), row(&[1, 2, 3])] {
            assert!(replay(&id(RULE), &codes(), &[good[0].clone(), bad], &parts, &mut never).is_err());
        }
        assert!(replay(&id(LEAF), &codes(), &good, &parts, &mut never).is_err());
        assert!(verify(&id(RULE), &codes(), &[], &parts).is_err());
        assert!(verify(&id(RULE), &codes(), &vec![good[0].clone(); 101], &parts).is_err());
        assert_eq!(verify(&id(LEAF), &codes(), &good, &parts), Ok(vec![Verdict::Unknown]));
    }

    #[test]
    fn every_row_has_its_own_answer() {
        let rows = [row(&[1, 2]), row(&[3, 4])];
        let found = |claim, said: Result<&str>| {
            let parts = [fact(), evidence(&[0, 1], RULE, &with(claim, &[(&[1], LEAF)]))];
            replay(&id(RULE), &codes(), &rows, &parts, &mut |_| said.clone().map(String::from))
        };
        let (pass, fail, open, unknown) = (Verdict::Pass, Verdict::Fail, Verdict::Uncovered, Verdict::Unknown);
        assert_eq!(found(Claim::Iff, Ok("PASS\nUNKNOWN")), Ok(vec![pass, unknown]));
        assert_eq!(found(Claim::Iff, Ok("UNKNOWN\nFAIL")), Ok(vec![unknown, fail]));
        assert_eq!(found(Claim::If, Ok("UNCOVERED\nPASS")), Ok(vec![open, pass]));
        // An answer for more or fewer rows is none.
        for bad in ["PASS", "", "PASS\nFAIL\nPASS"] {
            assert!(found(Claim::Iff, Ok(bad)).is_err(), "{bad:?}");
        }
        // Nor is one that the claim cannot give. Whatever the checker says, there is no FAIL from the claim IF.
        for bad in ["FAIL\nPASS", "PASS\nFAIL"] {
            assert!(found(Claim::If, Ok(bad)).is_err() && found(Claim::Iff, Ok(bad)).is_ok(), "{bad:?}");
        }
        assert!(found(Claim::Iff, Ok("PASS\nUNCOVERED")).is_err());
        assert!(found(Claim::Iff, Err(Error::new(Kind::Timeout, ""))).is_err());
        let single = |claim, said: &str| {
            let parts = [evidence(&[0], LEAF, &Header::new(claim))];
            replay(&id(LEAF), &[CODE.to_vec()], &[vec![]], &parts, &mut |_| Ok(said.into()))
        };
        assert_eq!((single(Claim::Pass, "PASS"), single(Claim::Fail, "FAIL")), (Ok(vec![pass]), Ok(vec![fail])));
        assert!(single(Claim::Pass, "FAIL").is_err() && single(Claim::Fail, "PASS").is_err());
    }

    #[test]
    fn one_proof() {
        let rule = "ethotype-rule-v1 storage:0\n";
        let single = evidence(&[0], rule, &Header::new(Claim::Iff));
        let codes = [CODE.to_vec()];
        let mut ask = |question: Question| {
            let Question::Folder { action: "check", folder, libraries: [], .. } = question else {
                panic!("{question:?}")
            };
            let read = |name: &str| fs::read_to_string(folder.join(name)).unwrap();
            assert_eq!(
                (read("graph"), read("values"), read("n0.expr")),
                ("0 -\n".into(), "7\n8\n".into(), rule.into())
            );
            Ok("PASS\nFAIL".into())
        };
        // One proof answers many rows of values, like a graph.
        let rows = [row(&[7]), row(&[8])];
        let found = replay(&id(rule), &codes, &rows, std::slice::from_ref(&single), &mut ask);
        assert_eq!(found, Ok(vec![Verdict::Pass, Verdict::Fail]));
        // A rule with its own model is another rule than its table alone.
        let own = Rule::new(rule, Arc::new(Text::cut(b"{}\n").unwrap()));
        let key = identity::property_id(&own).unwrap();
        assert!(replay(&key, &codes, &[row(&[7])], std::slice::from_ref(&single), &mut never).is_err());
        let proof = deflate((Header::new(Claim::Iff).line(&key, CODE) + "\n").as_bytes(), 6);
        let own = Evidence { rule: own, proof, ..single };
        let mut ask = |question: Question| {
            assert!(matches!(question, Question::Folder { model, .. } if model.parts().len() == 1));
            Ok("PASS".into())
        };
        assert!(replay(&key, &codes, &[row(&[7])], &[own], &mut ask).is_ok());
    }

    #[test]
    fn a_proof_of_another_rule_never_reaches_lean() {
        let about = |rule: &str| {
            let line = Header::new(Claim::Pass).line(&id(rule), CHILD) + "\n";
            Evidence { proof: deflate(line.as_bytes(), 6), ..fact() }
        };
        let codes = [CHILD.to_vec()];
        let ask = |part: Evidence, ask: Ask| {
            let part = Evidence { positions: vec![0], ..part };
            replay(&id(LEAF), &codes, &[vec![]], &[part], ask)
        };
        assert_eq!(ask(about(LEAF), &mut |_| Ok("PASS".into())), Ok(vec![Verdict::Pass]));
        let text = format!("This proof is about the rule {} and not about {}", id(RULE), id(LEAF));
        assert_eq!(ask(about(RULE), &mut never).unwrap_err().text, text);
        // The same for a premise.
        let parts = [about(RULE), link()];
        assert_eq!(replay(&id(RULE), &self::codes(), &[row(&[1, 2])], &parts, &mut never).unwrap_err().text, text);
    }

    #[test]
    fn one_model_for_a_graph() {
        let model = Arc::new(Text::cut(b"model\n").unwrap());
        let on = |part: Evidence| Evidence { rule: Rule::new(&part.rule[..], model.clone()), ..part };
        let leaf = identity::property_id(&on(fact()).rule).unwrap();
        let header = Header { premises: vec![(vec![1], leaf)], ..Header::new(Claim::Iff) };
        let about = |part: Evidence, header: &Header, code: &[u8]| {
            let line = header.line(&identity::property_id(&part.rule).unwrap(), code) + "\n";
            Evidence { proof: deflate(line.as_bytes(), 6), ..part }
        };
        let fact = about(on(fact()), &Header::new(Claim::Pass), CHILD);
        let root = |part: Evidence| about(part, &header, CODE);
        let ask = |parts: &[Evidence], ask: Ask| {
            replay(&identity::property_id(&parts[1].rule).unwrap(), &codes(), &[row(&[1, 2])], parts, ask)
        };
        assert!(ask(&[fact.clone(), root(link())], &mut never).is_err());
        assert!(ask(&[fact, root(on(link()))], &mut |_| Ok("PASS".into())).is_ok());
    }

    #[test]
    fn a_proof_with_libraries() {
        let rule = Rule::new("ethotype-rule-v1 wallet:owner\n", Arc::new(Text::cut(b"model\n").unwrap()));
        let (prop, base) = (identity::property_id(&rule).unwrap(), identity::model_cid(rule.model()));
        let (low, lower) = shelve(&base, b"lower\n");
        let (high, upper) = shelve(&low, b"upper\n");
        let named =
            |claim, key: &str| Header { library: Some(key.into()), ..Header::new(claim) }.line(&prop, CODE) + "\n";
        let with = |proof: &str, libraries: &[&Arc<Library>]| Evidence {
            positions: vec![0],
            rule: rule.clone(),
            proof: deflate(proof.as_bytes(), 6),
            libraries: libraries.iter().map(|&library| library.clone()).collect(),
        };
        let (codes, rows) = ([CODE.to_vec()], [row(&[7])]);
        // The checker gets the libraries that the proof names, from the model upwards.
        for claim in [Claim::Iff, Claim::If] {
            let good = with(&named(claim, &high), &[&lower, &upper]);
            let mut ask = |question: Question| {
                let Question::Folder { libraries: [first, second], .. } = question else { panic!("{question:?}") };
                assert_eq!((first, second), (&lower, &upper));
                Ok("PASS".into())
            };
            assert_eq!(replay(&prop, &codes, &rows, &[good], &mut ask), Ok(vec![Verdict::Pass]));
        }
        // Lean is not asked about a proof that names something else than it comes with.
        let dag = id(LEAF);
        for (proof, libraries) in [
            (named(Claim::Iff, &high), &[&lower][..]),
            (named(Claim::Iff, &high), &[&upper]),
            (named(Claim::Iff, &high), &[&upper, &lower]),
            (named(Claim::Iff, &high), &[]),
            (named(Claim::Iff, &low), &[&lower, &upper]),
            (named(Claim::Iff, &base), &[&lower]),
            (named(Claim::Iff, &dag), &[&lower, &upper]),
            (Header::new(Claim::Iff).line(&prop, CODE) + "\n", &[&lower]),
            (named(Claim::Iff, "none"), &[&lower, &upper]),
            (named(Claim::Iff, &high[..58]), &[&lower, &upper]),
        ] {
            let part = with(&proof, libraries);
            assert!(replay(&prop, &codes, &rows, &[part], &mut never).is_err(), "{proof}");
        }
        // More than four libraries, or a library on another model.
        let mut many = vec![lower.clone()];
        for _ in 0..limits::LIBRARIES {
            many.push(shelve(&identity::library_cid(many.last().unwrap()), b"more\n").1);
        }
        let all: Vec<_> = many.iter().collect();
        let top = identity::library_cid(many.last().unwrap());
        assert!(replay(&prop, &codes, &rows, &[with(&named(Claim::Iff, &top), &all)], &mut never).is_err());
        let plain = id("ethotype-rule-v1 wallet:owner\n");
        let line = named(Claim::Iff, &low).replace(&prop, &plain);
        let other = Evidence { rule: Rule::plain(&rule[..]), ..with(&line, &[&lower]) };
        assert!(replay(&plain, &codes, &rows, &[other], &mut never).is_err());
    }

    #[test]
    fn the_libraries_of_a_graph_are_one_chain() {
        let base = identity::model_cid(&Text::default());
        let (low, lower) = shelve(&base, b"lower\n");
        let (high, upper) = shelve(&low, b"upper\n");
        let (side, beside) = shelve(&low, b"beside\n");
        let on = |part: Evidence, header: Header, key: Option<&str>, libraries: &[&Arc<Library>]| {
            let code = if part.positions[0] == 0 { CODE } else { CHILD };
            let rule = identity::property_id(&part.rule).unwrap();
            let line = Header { library: key.map(String::from), ..header }.line(&rule, code) + "\n";
            let libraries = libraries.iter().map(|&library| library.clone()).collect();
            Evidence { proof: deflate(line.as_bytes(), 6), libraries, ..part }
        };
        let leaf = |key, libraries: &[_]| on(fact(), Header::new(Claim::Pass), key, libraries);
        let root = |key, libraries: &[_]| on(link(), with(Claim::Iff, &[(&[1], LEAF)]), key, libraries);
        let both = [lower.clone(), upper.clone()];
        // Each proof names a library of the chain or none, and the check loads the whole chain once.
        for parts in [
            [leaf(None, &[]), root(Some(&high), &[&lower, &upper])],
            [leaf(Some(&low), &[&lower]), root(Some(&high), &[&lower, &upper])],
            [leaf(Some(&high), &[&lower, &upper]), root(None, &[])],
            [leaf(Some(&high), &[&lower, &upper]), root(Some(&high), &[&lower, &upper])],
        ] {
            assert_eq!(libraries(&parts), Ok(both.to_vec()));
            let mut ask = |question: Question| {
                assert!(matches!(question, Question::Folder { libraries, .. } if *libraries == both));
                Ok("PASS".into())
            };
            assert!(replay(&id(RULE), &codes(), &[row(&[1, 2])], &parts, &mut ask).is_ok());
        }
        let apart = [leaf(Some(&side), &[&lower, &beside]), root(Some(&high), &[&lower, &upper])];
        let error = replay(&id(RULE), &codes(), &[row(&[1, 2])], &apart, &mut never).unwrap_err().text;
        assert!(error.contains(&side) && error.contains(&high) && error.contains("neither rests on the other"));
        // No proof uses what only another one names.
        let hidden = [leaf(None, &[&lower]), root(Some(&high), &[&lower, &upper])];
        assert!(replay(&id(RULE), &codes(), &[row(&[1, 2])], &hidden, &mut never).is_err());
    }
}
