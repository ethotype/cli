//! A publisher: whoever has a domain whose record names a document. The CID of a document stands for its publisher at one
//! time, so it can take the place of the domain.
use crate::{
    content::{Codec, valid},
    document::{self, Document},
    error::Result,
    gateway, invalid, limits, need, notices,
    property_dag::Get,
    world::World,
};

/// Whether this is a CID and no domain.
pub fn is_key(text: &str) -> bool {
    valid(text, Codec::Raw) || valid(text, Codec::Dag)
}

/// Whether this can only name a publisher and all of its rules: a domain, or a CID that no rule has.
pub fn is_reference(text: &str) -> bool {
    valid(text, Codec::Raw) || text.contains('.') && !text.contains('/')
}

/// The same, also for the CID of a document. A rule has a CID of the same kind, so its block is read.
pub fn is_publisher(world: &dyn World, text: &str) -> bool {
    let document = || world.get(text, limits::BLOCK).is_ok_and(|raw| document::is_one(&raw));
    is_reference(text) || valid(text, Codec::Dag) && document()
}

/// The block that a record names, or None if that is no document. One that is broken or from a later version is a
/// document, so that nobody takes it for nothing.
pub fn named(get: Get, key: &str) -> Result<Option<Vec<u8>>> {
    if !valid(key, Codec::Dag) {
        return Ok(None);
    }
    Ok(Some(get(key, limits::BLOCK)?).filter(|raw| document::format(raw).is_some()))
}

/// Read the document with this CID, and return its block too. `source` is the domain whose record names it, or the CID
/// itself.
pub fn read(get: Get, source: &str, key: &str) -> Result<(Vec<u8>, Document)> {
    let raw = if source == key {
        need!(valid(key, Codec::Dag), "{key} is not the CID of a document");
        get(key, limits::BLOCK)?
    } else {
        named(get, key)?.ok_or_else(|| invalid!("The record of {source} names no document"))?
    };
    let document = Document::decode(&raw)?;
    Ok((raw, document))
}

/// What a publisher says, with the block that says it.
#[derive(Debug, Clone, PartialEq)]
pub struct Found {
    pub key: String,
    pub raw: Vec<u8>,
    pub document: Document,
}

impl Found {
    /// Where the proofs of this publisher are. The document lists them, so that is the document itself.
    pub fn proofs(&self) -> Vec<String> {
        let none = self.document.proofs.is_empty() && self.document.older.is_empty();
        if none { vec![] } else { vec![self.key.clone()] }
    }
}

/// What a domain says now, or what the document with this CID says.
pub fn load(world: &dyn World, source: &str, browse: bool) -> Result<Found> {
    let (key, proved) = if is_key(source) { (source.into(), true) } else { world.domain(source, browse)? };
    let at = world.now();
    let (raw, document) = read(&|key, limit| world.get(key, limit), source, &key)?;
    gateway::bring(&document.blocks);
    notices::heard(source, at, world.now(), &document, proved);
    Ok(Found { key, raw, document })
}
