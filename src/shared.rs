//! The library that the published proofs about a rule share. A proof names its library by CID, and the document
//! of a publisher lists the proofs. So nobody has to say where it is.
use crate::{
    composition,
    error::Result,
    identity,
    index::Listed,
    ipfs, limits,
    models::{Library, Rule},
    property_dag::{self, MAX_INDEX},
    world::World,
};
use std::sync::Arc;

/// So many proofs are read at most. Usually the first one about the rule has the answer.
const PROOFS: usize = 32;

/// The CID of that library with its text, from the model of the rule upwards, or None. It is a suggestion: nothing that
/// anybody proves with it counts without a check.
pub fn library(world: &dyn World, rule: &Rule) -> Result<Option<(String, Vec<Arc<Library>>)>> {
    let property = identity::property_id(rule)?;
    let model = identity::model_cid(rule.model());
    let mut seen = vec![];
    // A list or a proof that cannot be read has no suggestion.
    let mut suggested = |listed: Listed| {
        if seen.len() == PROOFS || seen.contains(&listed.proof) {
            return None;
        }
        seen.push(listed.proof.clone());
        let raw = world.get(&listed.proof, limits::BLOCK).and_then(|block| composition::unpack(&block)).ok()?;
        below(world, &composition::about(&raw)?.library?, &model)
    };
    let (mut found, mut others) = (None, vec![]);
    let read = |source: &str| Ok(world.index(source).unwrap_or_default());
    ipfs::each(&world.sources()?, &read, &mut |listing| {
        let (own, rest): (Vec<_>, Vec<_>) = listing.proofs.into_iter().partition(|listed| listed.property == property);
        found = own.into_iter().find_map(&mut suggested);
        others.extend(rest);
        Ok(found.is_none())
    })?;
    // Rules on one model often have one author, who has one library for all of them.
    let Some(key) = found.or_else(|| others.into_iter().find_map(suggested)) else { return Ok(None) };
    let libraries = property_dag::libraries(&|key, limit| world.get(key, limit), &key, rule)?;
    Ok(Some((key, libraries)))
}

/// The lowest library under this one, which rests on the model. The uppermost one has what a proof needs for its own
/// contract. So a library alone has nothing to share.
fn below(world: &dyn World, named: &str, model: &str) -> Option<String> {
    let mut chain = vec![named.to_string()];
    while chain.len() <= limits::LIBRARIES {
        let (base, _) = property_dag::library(&world.get(chain.last()?, MAX_INDEX).ok()?)?;
        if base == model {
            return if chain.len() > 1 { chain.pop() } else { None };
        }
        chain.push(base);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        composition::{Claim, Header},
        content::{Codec, hex, sha256},
        document::{Document, Proof},
        library as seen,
        models::{Text, deflate},
        world::fake::Fake,
    };

    const TERM: &[u8] = b"ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";

    /// A published library on this one or on a model.
    fn publish(world: &Fake, base: &str, line: &str) -> String {
        let library = Library::new(base, Text::cut(line.as_bytes()).unwrap()).unwrap();
        library.text.blocks().iter().for_each(|block| drop(world.block(block, Codec::Raw)));
        world.block(&identity::library(&library), Codec::Dag)
    }

    /// A published proof about this contract that names this library.
    fn prove(world: &Fake, property: &str, code: &[u8], library: Option<&str>) -> Listed {
        let header = Header { library: library.map(String::from), ..Header::new(Claim::Pass) };
        let proof = world.block(&deflate(format!("{}\n", header.line(property, code)).as_bytes(), 6), Codec::Raw);
        Listed { property: property.into(), digest: hex(&sha256(code)), proof }
    }

    /// This command has read documents that list these proofs.
    fn name(world: &Fake, lists: &[&[Listed]]) {
        let publish = |listed: &&[Listed]| {
            let row = |Listed { property, digest, proof }: &Listed| Proof {
                rule: property.clone(),
                contract: digest.clone(),
                proof: proof.clone(),
                library: None,
                code: None,
                others: Default::default(),
            };
            let mut document = Document { proofs: listed.iter().map(row).collect(), ..Document::default() };
            document.sort();
            world.block(&document.raw().unwrap(), Codec::Dag)
        };
        seen::start(None);
        seen::saw("example.org", None, &lists.iter().map(publish).collect::<Vec<_>>());
    }

    #[test]
    fn the_library_under_the_proofs_of_a_rule() {
        let world = Fake::new();
        let rule = Rule::plain(TERM);
        let (property, model) = (world.publish(&rule), identity::model_cid(rule.model()));
        let found = || library(&world, &rule).unwrap().map(|(key, libraries)| (key, libraries.len()));
        assert_eq!(found(), None);
        let shared = publish(&world, &model, "shared\n");
        let (one, two) = (publish(&world, &shared, "one\n"), publish(&world, &shared, "two\n"));
        // A proof about any contract leads to it, also after some that do not.
        let bad = Listed { proof: crate::content::cid(b"gone", Codec::Raw), ..prove(&world, &property, b"0", None) };
        let proofs = [bad, prove(&world, &property, b"1", None), prove(&world, &property, b"2", Some(&one))];
        name(&world, &[&proofs]);
        assert_eq!(found(), Some((shared.clone(), 1)));
        // What a proof needs for its own contract alone is nothing to share.
        name(&world, &[&[prove(&world, &property, b"3", Some(&shared))]]);
        assert_eq!(found(), None);
        // The proofs of the rule itself come before those of another rule, and each of those before none.
        let own = publish(&world, &model, "own\n");
        let upper = publish(&world, &own, "upper\n");
        let neighbour =
            prove(&world, &identity::property_id(&Rule::plain([TERM, b"p 1 1\n"].concat())).unwrap(), b"4", Some(&two));
        name(&world, &[std::slice::from_ref(&neighbour)]);
        assert_eq!(found(), Some((shared, 1)));
        name(&world, &[&[neighbour], &[prove(&world, &property, b"5", Some(&upper))]]);
        assert_eq!(found(), Some((own, 1)));
        // A library on another model is of no use.
        let elsewhere = publish(&world, &world.block(&identity::model(&Text::cut(b"x\n").unwrap()), Codec::Dag), "a\n");
        let elsewhere = publish(&world, &elsewhere, "b\n");
        name(&world, &[&[prove(&world, &property, b"6", Some(&elsewhere))]]);
        assert_eq!(found(), None);
    }

    #[test]
    fn the_search_ends() {
        let world = Fake::new();
        let rule = Rule::plain(TERM);
        let property = world.publish(&rule);
        let many: Vec<Listed> = (0..100u8).map(|n| prove(&world, &property, &[n], None)).collect();
        name(&world, &[&many]);
        world.calls.take();
        assert_eq!(library(&world, &rule).unwrap(), None);
        assert_eq!(world.called("get"), 1 + PROOFS);
    }
}
