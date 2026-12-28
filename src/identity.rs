//! The blocks that name a rule, a model and a library, and their CIDs. Entirely offline.
use crate::{
    content::{Codec, binary, cid},
    error::Result,
    inputs, limits,
    models::{LEAN, Layer, Library, Rule, Text},
    need,
};
use std::sync::Arc;

/// DAG-CBOR tag 42, byte string of length 37, identity prefix and binary CID.
pub fn link(key: &str) -> Vec<u8> {
    [&b"\xd8\x2a\x58\x25\x00"[..], &binary(key).expect("a CID computed or validated here")].concat()
}

/// The end of a list of links: the parts in their order, and the encoding of their text.
fn listed(parts: &[&str]) -> Vec<u8> {
    let mut out = b"\x65parts".to_vec();
    out.push(0x80 + parts.len() as u8);
    out.extend(parts.iter().flat_map(|key| link(key)));
    out.extend(b"\x68encoding\x77ethotype-ndjson-zlib-v1");
    out
}

/// The block of a model on Init and Std of this Lean. Canonical DAG-CBOR key order is lean, parts, encoding.
pub fn model_index(lean: &str, parts: &[&str]) -> Vec<u8> {
    [&b"\xa3\x64lean"[..], &[0x60 + lean.len() as u8], lean.as_bytes(), &listed(parts)].concat()
}

/// The block of a library. Canonical DAG-CBOR key order is base, parts, encoding. base links what it rests on: a model
/// or another library.
pub fn library_index(base: &str, parts: &[&str]) -> Vec<u8> {
    [&b"\xa3\x64base"[..], &link(base), &listed(parts)].concat()
}

/// The block of a rule links exactly two things.
pub fn root(model: &str, expression: &str) -> Vec<u8> {
    [&b"\xa2\x65model"[..], &link(model), b"\x69predicate", &link(expression)].concat()
}

fn parts(text: &Text) -> Vec<&str> {
    text.parts().iter().map(|part| part.cid.as_str()).collect()
}

pub fn model(model: &Text) -> Vec<u8> {
    model_index(LEAN, &parts(model))
}

pub fn model_cid(text: &Text) -> String {
    cid(&model(text), Codec::Dag)
}

pub fn library(library: &Library) -> Vec<u8> {
    library_index(&library.base, &parts(&library.text))
}

pub fn library_cid(text: &Library) -> String {
    cid(&library(text), Codec::Dag)
}

pub fn predicate(rule: &Rule) -> Result<Vec<u8>> {
    need!(rule.len() <= limits::RULE, "Invalid portable Lean predicate");
    inputs::names(rule)?;
    Ok(root(&model_cid(rule.model()), &cid(rule, Codec::Raw)))
}

pub fn property_id(rule: &Rule) -> Result<String> {
    Ok(cid(&predicate(rule)?, Codec::Dag))
}

/// The libraries of a proof with their CIDs, from the model upwards. They must be what the proof names and
/// nothing else: the lowest one rests on the model, each further one on the one before, and the proof names the
/// last. A proof that names none has none. All CIDs follow from the blocks.
pub fn chain(model: &Text, libraries: &[Arc<Library>], named: Option<&str>) -> Result<Vec<Layer>> {
    let count = libraries.len();
    let Some(named) = named else {
        need!(count == 0, "This proof names no library, and {count} came with it");
        return Ok(vec![]);
    };
    need!(count > 0, "This proof names the library {named}, which is missing");
    need!(count <= limits::LIBRARIES, "This proof needs {count} libraries. {} is the most", limits::LIBRARIES);
    let layers = stack(model, libraries)?;
    let last = &layers[count - 1].cid;
    need!(last == named, "This proof names the library {named}, and the library {last} came with it");
    Ok(layers)
}

/// The CIDs of libraries that rest on this model and on each other. Only the lowest one can have a long text.
pub fn stack(model: &Text, libraries: &[Arc<Library>]) -> Result<Vec<Layer>> {
    let (mut below, mut layers) = (model_cid(model), vec![]);
    for library in libraries {
        let base = &library.base;
        if layers.is_empty() {
            need!(
                *base == below,
                "The lowest library of this proof rests on {base}. The model of this rule is {below}"
            );
        }
        need!(*base == below, "A library of this proof rests on {base}. The library below it is {below}");
        below = library_cid(library);
        let (size, most) = (library.text.size(), limits::UPPER_TEXT);
        need!(
            layers.is_empty() || size <= most,
            "The library {below} has {size} bytes of text. One that rests on another library has at most {most}"
        );
        layers.push(Layer { cid: below.clone(), library: library.clone() });
    }
    Ok(layers)
}
