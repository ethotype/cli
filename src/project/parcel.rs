//! What `ethotype publish` sends: every block behind the root of the last build. Nothing here compiles or checks.
use super::{
    code_in,
    form::{Entry, Form, Source},
    note::{Note, listed},
};
use crate::{
    composition::{self, Header},
    content::{Codec, valid},
    error::Result,
    index::Listed,
    limits,
    property_dag::{self, Get, MAX_INDEX},
    root::Part,
};
use std::{collections::BTreeSet, path::Path};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Parcel {
    /// The CIDs of all blocks but the root, each one after those that it links. So nobody can read a catalog before its
    /// rules.
    pub blocks: Vec<String>,
    /// What the project says in a root.
    pub part: Part,
    pub index: Option<String>,
    pub proofs: Vec<Listed>,
    /// What all of this is, in a few words.
    pub summary: String,
    /// What the project names by its CID, because somebody else has made it.
    pub foreign: Vec<String>,
}

fn counted(count: usize, one: &str, many: &str) -> Option<String> {
    match count {
        0 => None,
        1 => Some(format!("1 {one}")),
        _ => Some(format!("{count} {many}")),
    }
}

impl Parcel {
    /// Everything that the note of a build names, and what that links.
    pub fn new(here: &Path, form: &Form, note: &Note, part: Part, get: Get) -> Result<Self> {
        let (mut blocks, mut proofs) = (vec![], vec![]);
        for key in note.rules.values().chain(&note.model).chain(&note.library) {
            property_dag::blocks(get, key, &mut blocks)?;
        }
        for proof in &note.proofs {
            let raw = composition::unpack(&get(&proof.proof, limits::BLOCK)?)?;
            let header = Header::read(&raw, &proof.property, &code_in(here, form, &proof.contract)?)?;
            for key in header.premises.iter().map(|(_, rule)| rule).chain(&header.library) {
                property_dag::blocks(get, key, &mut blocks)?;
            }
            if !proofs.contains(&proof.proof) {
                proofs.push(proof.proof.clone());
            }
        }
        let mut libraries = 0;
        for key in blocks.iter().filter(|key| valid(key, Codec::Dag)) {
            libraries += usize::from(property_dag::library(&get(key, MAX_INDEX)?).is_some());
        }
        // Two rules can have the same names.
        let names: BTreeSet<_> = note.names.values().cloned().collect();
        let parts = [
            note.model.as_ref().map(|_| "the model".to_string()),
            counted(note.rules.len(), "rule", "rules"),
            counted(names.len(), "file of names for show", "files of names for show"),
            counted(libraries, "library", "libraries"),
            counted(proofs.len(), "proof", "proofs"),
            note.index.as_ref().map(|_| "the index".to_string()),
        ];
        blocks.extend(names.into_iter().chain(proofs).chain(note.index.clone()).chain(part.rules.clone()));
        Ok(Self {
            blocks,
            part,
            index: note.index.clone(),
            proofs: listed(&note.proofs),
            summary: format!("{} and the catalog", parts.into_iter().flatten().collect::<Vec<_>>().join(", ")),
            foreign: foreign(form),
        })
    }
}

fn foreign(form: &Form) -> Vec<String> {
    let layer = |source: &Source, what: &str| match source {
        Source::Cid(key) => Some(format!("the {what} {key}")),
        _ => None,
    };
    let rule = |(label, entry): (&String, &Entry)| match entry {
        Entry::Cid(key) => Some(format!("the rule {label} {key}")),
        Entry::Lean { .. } => None,
    };
    let layers = [layer(&form.model, "model"), layer(&form.library, "library")];
    layers.into_iter().flatten().chain(form.rules.iter().filter_map(rule)).collect()
}
