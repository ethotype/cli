//! The note about the last build, `.ethotype/build.json`.
use crate::{composition::Claim, index::Listed, json};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

/// A proof that has passed the check of a wallet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proved {
    pub contract: String,
    /// The file with the theorem.
    pub file: String,
    pub label: String,
    pub property: String,
    pub claim: Claim,
    /// The CID of the block.
    pub proof: String,
    /// The SHA-256 of the contract.
    pub digest: String,
    pub theorem: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Note {
    /// The CID of the catalog with these rules and this index.
    pub catalog: String,
    /// The index of these proofs.
    pub index: Option<String>,
    /// The CIDs of the model and the library that ethotype.toml names.
    pub model: Option<String>,
    pub library: Option<String>,
    /// The CIDs of the names for the definitions of these rules, for ethotype show.
    pub names: BTreeMap<String, String>,
    /// Digests of what has passed, see `Step`.
    pub passed: BTreeSet<String>,
    pub proofs: Vec<Proved>,
    /// The rules by their names.
    pub rules: BTreeMap<String, String>,
    /// A digest of everything that the rules come from.
    pub sources: String,
    /// A digest of the contracts and of what ethotype.toml says about their proofs.
    pub contracts: String,
    /// More folders with modules that Lake builds for the project, see `Lean::roots`.
    pub roots: Vec<PathBuf>,
}

fn word(value: &Value) -> Option<String> {
    value.as_str().map(String::from)
}

/// null, or a word.
fn maybe(value: &Value) -> Option<Option<String>> {
    if value.is_null() { Some(None) } else { word(value).map(Some) }
}

impl Proved {
    fn json(&self) -> Value {
        let Self { contract, file, label, property, claim, proof, digest, theorem } = self;
        json!({"contract": contract, "file": file, "rule": label, "property": property, "claim": claim.name(), "proof": proof,
            "sha256": digest, "theorem": theorem})
    }

    fn parse(value: &Value) -> Option<Self> {
        let claim = value["claim"].as_str()?;
        Some(Self {
            contract: word(&value["contract"])?,
            file: word(&value["file"])?,
            label: word(&value["rule"])?,
            property: word(&value["property"])?,
            claim: Claim::ALL.into_iter().find(|known| known.name() == claim)?,
            proof: word(&value["proof"])?,
            digest: word(&value["sha256"])?,
            theorem: word(&value["theorem"])?,
        })
    }
}

impl Note {
    pub fn json(&self) -> String {
        let Self { catalog, index, model, library, names, passed, proofs, rules, sources, contracts, roots } = self;
        let proofs: Vec<Value> = proofs.iter().map(Proved::json).collect();
        json::canonical(&json!({"catalog": catalog, "index": index, "model": model, "library": library,
            "names": names, "passed": passed, "proofs": proofs, "properties": rules, "sources": sources,
            "contracts": contracts, "roots": roots}))
    }

    pub fn parse(text: &str) -> Option<Self> {
        let value = json::parse(text.as_bytes()).ok()?;
        let words = |name: &str| -> Option<BTreeMap<String, String>> {
            value[name].as_object()?.iter().map(|(label, key)| Some((label.clone(), word(key)?))).collect()
        };
        Some(Self {
            catalog: word(&value["catalog"])?,
            index: maybe(&value["index"])?,
            model: maybe(&value["model"])?,
            library: maybe(&value["library"])?,
            names: words("names")?,
            passed: value["passed"].as_array()?.iter().map(word).collect::<Option<_>>()?,
            proofs: value["proofs"].as_array()?.iter().map(Proved::parse).collect::<Option<_>>()?,
            rules: words("properties")?,
            sources: word(&value["sources"])?,
            contracts: word(&value["contracts"])?,
            roots: value["roots"]
                .as_array()?
                .iter()
                .map(|root| root.as_str().map(PathBuf::from))
                .collect::<Option<_>>()?,
        })
    }
}

/// What an index says about these proofs. It has one for each rule and contract.
pub fn listed(proofs: &[Proved]) -> Vec<Listed> {
    let mut found: BTreeMap<(&str, &str), &Proved> = BTreeMap::new();
    for proof in proofs {
        let chosen = found.entry((&proof.property, &proof.digest)).or_insert(proof);
        // One that helps with some values only is the last choice.
        if chosen.claim == Claim::If && proof.claim != Claim::If {
            *chosen = proof;
        }
    }
    let listed = |proof: &Proved| Listed {
        property: proof.property.clone(),
        digest: proof.digest.clone(),
        proof: proof.proof.clone(),
    };
    found.into_values().map(listed).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proved(label: &str, claim: Claim, proof: &str) -> Proved {
        let word = |text: &str| text.to_string();
        Proved {
            contract: word("token"),
            file: word("Token.lean"),
            label: word(label),
            property: word("rule"),
            claim,
            proof: word(proof),
            digest: word("00"),
            theorem: word("Token.rule"),
        }
    }

    #[test]
    fn a_note_is_read_as_it_was_written() {
        let note = Note {
            catalog: "c".into(),
            library: Some("l".into()),
            names: [("x".into(), "names".into())].into(),
            passed: ["a".into(), "b".into()].into(),
            proofs: vec![proved("x", Claim::Iff, "p")],
            rules: [("x".into(), "rule".into())].into(),
            sources: "s".into(),
            contracts: "t".into(),
            roots: vec!["/kit".into()],
            ..Note::default()
        };
        assert_eq!(Note::parse(&note.json()), Some(note.clone()));
        for (old, new) in [("\"p\"", "1"), ("IFF", "MAYBE"), ("null", "[]"), ("passed", "past")] {
            assert_eq!(Note::parse(&note.json().replacen(old, new, 1)), None, "{old}");
        }
    }

    #[test]
    fn one_proof_for_each_rule_and_contract() {
        let some = proved("a", Claim::If, "some");
        let (all, other) = (proved("b", Claim::Iff, "all"), proved("c", Claim::Pass, "other"));
        let keys = |proofs: &[&Proved]| -> Vec<String> {
            let proofs: Vec<Proved> = proofs.iter().map(|proof| (*proof).clone()).collect();
            listed(&proofs).into_iter().map(|proof| proof.proof).collect()
        };
        assert_eq!(keys(&[&some]), ["some"]);
        assert_eq!(keys(&[&some, &all, &other]), ["all"]);
        assert_eq!(keys(&[&other, &some]), ["other"]);
        let elsewhere = Proved { digest: "01".into(), ..some.clone() };
        assert_eq!(keys(&[&elsewhere, &all]), ["all", "some"]);
    }
}
