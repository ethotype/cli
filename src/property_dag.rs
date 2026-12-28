//! Transfer a property and its model as bounded, explicit IPFS links.
use crate::{
    content::{Codec, cid, text, valid},
    error::Result,
    identity::{self, library_cid, library_index, model_cid, model_index, predicate, root},
    invalid, limits,
    models::{LEAN, Library, Rule, Text},
    need,
};
use std::{collections::BTreeSet, sync::Arc};

/// Reads one verified block of limited size.
pub type Get<'a> = &'a dyn Fn(&str, usize) -> Result<Vec<u8>>;

/// The largest list of links: sixteen parts and the name of a Lean.
pub const MAX_INDEX: usize = 1024;

/// The model and the predicate that the block behind a property CID links.
pub(crate) fn links(raw: &[u8]) -> Result<(String, String)> {
    let model = raw.get(12..48).map(text).unwrap_or_default();
    let expression = raw.last_chunk::<36>().map(|link| text(link)).unwrap_or_default();
    need!(
        valid(&expression, Codec::Raw) && valid(&model, Codec::Dag) && raw == root(&model, &expression),
        "Invalid property. Expected links to a predicate and its model"
    );
    Ok((model, expression))
}

/// The parts that a list of links has from this byte on, or something that is no CID.
fn parts(raw: &[u8], start: usize) -> Option<Vec<String>> {
    let count = usize::from(raw.get(start)?.wrapping_sub(0x80));
    let links = raw[start + 1..].chunks(41).take(count);
    let parts: Vec<_> = links.map(|link| link.get(5..).map(text).unwrap_or_default()).collect();
    (count <= limits::PARTS && parts.iter().all(|key| valid(key, Codec::Raw))).then_some(parts)
}

fn borrowed(parts: &[String]) -> Vec<&str> {
    parts.iter().map(String::as_str).collect()
}

/// The parts that the block of a model lists, in order. None if the bytes are no canonical block of that kind. A
/// model means something only on the Lean that it names, so another Lean than ours is refused here, before
/// anything is fetched or checked.
pub fn model(raw: &[u8]) -> Result<Option<Vec<String>>> {
    let lean = raw.get(6).and_then(|head| raw.get(7..7 + usize::from(head.wrapping_sub(0x60)))).unwrap_or_default();
    let plain = |c: &u8| c.is_ascii_digit() || c.is_ascii_lowercase() || b".-".contains(c);
    if !(1..24).contains(&lean.len()) || !lean.iter().all(plain) {
        return Ok(None);
    }
    let version = String::from_utf8_lossy(lean);
    let found = parts(raw, 13 + lean.len()).filter(|parts| model_index(&version, &borrowed(parts)) == raw);
    need!(
        found.is_none() || version == LEAN,
        "These Lean definitions need Lean {version}. This version of ethotype checks with Lean {LEAN}"
    );
    Ok(found)
}

/// What the block of a library links: what it rests on, and its parts in order. None if the bytes are no canonical
/// block of that kind.
pub fn library(raw: &[u8]) -> Option<(String, Vec<String>)> {
    let base = raw.get(11..47).map(text).filter(|base| valid(base, Codec::Dag))?;
    let parts = parts(raw, 53).filter(|parts| !parts.is_empty())?;
    (library_index(&base, &borrowed(&parts)) == raw).then_some((base, parts))
}

/// Fetch the text that a list of links has the parts of.
fn fetch_text(get: Get, parts: &[String]) -> Result<Text> {
    Text::new(parts.iter().map(|key| get(key, limits::BLOCK)).collect::<Result<_>>()?)
}

/// Fetch the libraries that a proof names, from the model of its rule upwards. Each list of links must be the
/// canonical one and each part the block that it links. The lowest library must rest on the model of this rule.
/// `identity::chain` checks all of that again for the checker.
pub fn libraries(get: Get, named: &str, rule: &Rule) -> Result<Vec<Arc<Library>>> {
    let base = model_cid(rule.model());
    need!(named != base, "This proof names the model of its rule where it should name a library");
    let (mut key, mut found) = (named.to_string(), vec![]);
    while key != base {
        let most = limits::LIBRARIES;
        need!(found.len() < most, "This proof needs more than {most} libraries, one on the other");
        let raw = get(&key, MAX_INDEX)?;
        let Some((below, parts)) = library(&raw) else {
            let subject = if found.is_empty() { "This proof names" } else { "A library of this proof rests on" };
            // A model for another Lean is not the model of this rule either.
            let reason = match model(&raw) {
                Ok(None) => "which is neither a library nor a model",
                _ => "a model that is not the model of this rule",
            };
            return Err(invalid!("{subject} {key}, {reason}"));
        };
        let library = Library::new(&below, fetch_text(get, &parts)?)?;
        // Whoever brought the blocks: they are the ones that the list links, and the list is the one that was named.
        need!(library_cid(&library) == key, "The blocks of the library {key} are not the ones that it lists");
        found.insert(0, Arc::new(library));
        key = below;
    }
    Ok(found)
}

/// Whether this is the CID of the model without parts. Every checker has that one, so nobody needs to fetch it.
fn plain(key: &str) -> bool {
    key == model_cid(&Text::default())
}

/// Whether this CID names a model for any Lean. An error if no such block can be read.
pub fn is_model(get: Get, key: &str) -> Result<bool> {
    Ok(plain(key) || !matches!(model(&get(key, MAX_INDEX)?), Ok(None)))
}

/// The rule behind a property CID, on the model that its block links. Nothing in the predicate chooses the model.
pub fn read(get: Get, key: &str) -> Result<Rule> {
    need!(valid(key, Codec::Dag), "Expected a DAG-CBOR property CID");
    let raw = get(key, 128)?;
    let (linked, expression) = links(&raw)?;
    let data = get(&expression, limits::RULE)?;
    let rule = if plain(&linked) {
        Rule::plain(data)
    } else {
        // Whoever has saved the ID of a rule reads this after the formats have changed.
        let parts = model(&get(&linked, MAX_INDEX)?)?.ok_or_else(|| {
            invalid!(
                "The rule {key} is in a format that this version does not read. If its publisher has published it again, \
                 it has a new ID, which ethotype list DOMAIN shows"
            )
        })?;
        Rule::new(data, Arc::new(fetch_text(get, &parts)?))
    };
    need!(predicate(&rule)? == raw, "Mismatched predicate or model");
    Ok(rule)
}

/// The model behind its own CID.
pub fn model_text(get: Get, key: &str) -> Result<Text> {
    if plain(key) {
        return Ok(Text::default());
    }
    let parts = model(&get(key, MAX_INDEX)?)?;
    fetch_text(get, &parts.ok_or_else(|| invalid!("{key} is not a model, which is a list of Lean definitions"))?)
}

/// The CIDs of every block that a rule, a model or a library consists of, each one after those that it links. What has
/// been found already is not read again.
pub fn blocks(get: Get, key: &str, found: &mut Vec<String>) -> Result {
    if found.iter().any(|known| known == key) {
        return Ok(());
    }
    let raw = get(key, MAX_INDEX)?;
    let (below, parts) = if let Ok((model, expression)) = links(&raw) {
        (Some(model), vec![expression])
    } else if let Some((base, parts)) = library(&raw) {
        (Some(base), parts)
    } else {
        (None, model(&raw)?.ok_or_else(|| invalid!("{key} is neither a rule nor a model or a library"))?)
    };
    if let Some(below) = below {
        blocks(get, &below, found)?;
    }
    for part in parts {
        if !found.contains(&part) {
            get(&part, limits::BLOCK)?;
            found.push(part);
        }
    }
    found.push(key.into());
    Ok(())
}

/// Pin every block of these models once, and then their lists of links.
pub fn publish_models(put: &dyn Fn(&[u8], Codec) -> Result<String>, models: &[&Text]) -> Result {
    let mut done = BTreeSet::new();
    let blocks = models.iter().flat_map(|model| model.blocks()).map(|block| (block.clone(), Codec::Raw));
    for (block, codec) in blocks.chain(models.iter().map(|text| (identity::model(text), Codec::Dag))) {
        if done.insert(cid(&block, codec)) {
            put(&block, codec)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{content::hex, models, world::World, world::fake::Fake};

    const TERM: &[u8] = b"ethotype-rule-v1\nc ByteArray\nc True\nl 0 1\n";

    fn get(world: &Fake) -> impl Fn(&str, usize) -> Result<Vec<u8>> {
        |key, limit| world.get(key, limit)
    }

    /// A published rule with all its definitions.
    fn publish(world: &Fake, rule: &Rule) -> String {
        publish_models(&|data, codec| world.put(data, codec), &[rule.model()]).unwrap();
        world.publish(rule)
    }

    /// A rule on a model with so many lines, and the text of that model.
    fn large(lines: usize) -> (Rule, Vec<u8>) {
        let text: Vec<u8> = (0..lines).flat_map(|i| format!("{i:011}\n").into_bytes()).collect();
        (Rule::new(TERM, Arc::new(Text::cut(&text).unwrap())), text)
    }

    fn listed(text: &Text) -> Vec<&str> {
        text.parts().iter().map(|part| part.cid.as_str()).collect()
    }

    #[test]
    fn property_identity() {
        let world = Fake::new();
        let raw = predicate(&Rule::plain(TERM)).unwrap();
        assert_eq!(raw.len(), 99);
        assert!(read(&get(&world), &world.block(&raw, Codec::Raw)).is_err());
        assert_eq!(world.called("get"), 0);
        let long = [&raw[..], b"x"].concat();
        assert!(read(&get(&world), &world.block(&long, Codec::Dag)).is_err());
        // A table that is no rule has no CID.
        for bad in [&b"other\n"[..], &[TERM, &vec![b' '; limits::RULE]].concat()] {
            assert!(identity::property_id(&Rule::plain(bad)).is_err());
        }
    }

    #[test]
    fn the_model_without_parts() {
        let (world, rule) = (Fake::new(), Rule::plain(TERM));
        let raw = identity::model(rule.model());
        assert_eq!(raw, b"\xa3\x64lean\x664.37.1\x65parts\x80\x68encoding\x77ethotype-ndjson-zlib-v1");
        // Its block has a CID like every other, and nobody needs to fetch it.
        let key = world.publish(&rule);
        world.called("get");
        assert_eq!(read(&get(&world), &key).unwrap(), rule);
        assert_eq!(world.called("get"), 2);
        assert!(is_model(&get(&world), &cid(&raw, Codec::Dag)).unwrap());
        assert!(!is_model(&get(&world), &key).unwrap());
    }

    #[test]
    fn the_link_chooses_the_model() {
        // The same table with another link is another rule. Nothing in the table says which model it has.
        let (world, (rule, _)) = (Fake::new(), large(1));
        let expression = world.block(TERM, Codec::Raw);
        publish(&world, &rule);
        for (linked, expected) in [(rule.model(), &rule), (Rule::plain(TERM).model(), &Rule::plain(TERM))] {
            let key = world.block(&root(&model_cid(linked), &expression), Codec::Dag);
            assert_eq!(&read(&get(&world), &key).unwrap(), expected);
            assert_eq!(identity::property_id(expected).unwrap(), key);
        }
        // Links to something that is no list of definitions.
        for bad in [&b"other"[..], &identity::model(rule.model())[..80], &[0xa2; 200]] {
            let forged = world.block(&root(&world.block(bad, Codec::Dag), &expression), Codec::Dag);
            let text = read(&get(&world), &forged).unwrap_err().text;
            assert!(
                text.starts_with(&format!("The rule {forged} is in a format that this version does not read")),
                "{text}"
            );
        }
    }

    #[test]
    fn a_model_in_several_parts() {
        for (lines, parts) in [(1, 1), (200_000, 3), (16 * 87381, 16)] {
            let (world, (rule, text)) = (Fake::new(), large(lines));
            let found = rule.model();
            // One list of links for these parts: the Lean, the parts in order, the encoding.
            let links: Vec<u8> = listed(found).into_iter().flat_map(identity::link).collect();
            let head = [&b"\xa3\x64lean\x664.37.1\x65parts"[..], &[0x80 + parts as u8]].concat();
            let raw = identity::model(found);
            assert_eq!(raw, [&head[..], &links, b"\x68encoding\x77ethotype-ndjson-zlib-v1"].concat());
            assert_eq!((found.parts().len(), raw.len()), (parts, 53 + 41 * parts));
            assert!(raw.len() <= MAX_INDEX);
            let key = publish(&world, &rule);
            world.called("get");
            let other = read(&get(&world), &key).unwrap();
            assert_eq!((&other, other.model().unpack().unwrap()), (&rule, text));
            assert_eq!(world.called("get"), 3 + parts);
            // A part that is cut off or changed is another block than the one that the list links.
            let part = listed(found)[parts - 1];
            let good = world.blocks.borrow()[part].clone();
            let flipped = [&good[..good.len() - 1], &[good[good.len() - 1] ^ 1]].concat();
            for bad in [&good[..good.len() - 1], &flipped, &models::deflate(b"other\n", 9), b"no zlib"] {
                world.blocks.borrow_mut().insert(part.into(), bad.to_vec());
                assert!(read(&get(&world), &key).is_err());
            }
        }
    }

    #[test]
    fn the_order_of_the_parts_is_part_of_the_cid() {
        let (world, (rule, text)) = (Fake::new(), large(200_000));
        publish(&world, &rule);
        let expression = world.block(TERM, Codec::Raw);
        let parts = listed(rule.model());
        let swapped = model_index(LEAN, &[parts[1], parts[0], parts[2]]);
        assert_ne!(cid(&swapped, Codec::Dag), model_cid(rule.model()));
        let key = world.block(&root(&world.block(&swapped, Codec::Dag), &expression), Codec::Dag);
        let other = read(&get(&world), &key).unwrap();
        assert_ne!(other, rule);
        let size = rule.model().parts()[0].size;
        let expected = [&text[size..2 * size], &text[..size], &text[2 * size..]].concat();
        assert_eq!(other.model().unpack().unwrap(), expected);
        // Parts of other sizes in another order are not cut like a model.
        let moved = model_index(LEAN, &[parts[0], parts[2], parts[1]]);
        let key = world.block(&root(&world.block(&moved, Codec::Dag), &expression), Codec::Dag);
        assert!(read(&get(&world), &key).unwrap_err().text.contains("not cut into their parts"));
    }

    #[test]
    fn only_the_canonical_list_of_parts() {
        let (rule, _) = large(200_000);
        let text = rule.model();
        let parts = listed(text);
        let good = identity::model(text);
        assert_eq!(model(&good).unwrap().unwrap(), parts);
        let links = &good[14 + LEAN.len()..good.len() - 33];
        let (lean, list, encoding) = (&good[1..13], &good[13..good.len() - 33], &good[good.len() - 33..]);
        // The one block without parts.
        let empty = [b"\xa3", lean, &b"\x65parts\x80"[..], encoding].concat();
        assert_eq!((model(&empty).unwrap(), &empty), (Some(vec![]), &identity::model(&Text::default())));
        let cases: Vec<Vec<u8>> = vec![
            // The keys in another order.
            [b"\xa3", encoding, lean, list].concat(),
            [b"\xa3", list, lean, encoding].concat(),
            // The length of the list in two bytes, and a list without an end.
            [b"\xa3", lean, &b"\x65parts\x98\x03"[..], links, encoding].concat(),
            [b"\xa3", lean, &b"\x65parts\x9f"[..], links, b"\xff", encoding].concat(),
            // More or less than it says.
            [&good[..], b"\0"].concat(),
            good[..good.len() - 1].to_vec(),
            [b"\xa4", lean, list, encoding, &b"\x61x\x61y"[..]].concat(),
            [b"\xa3", lean, &b"\x65parts\x83"[..], &links[..82], encoding].concat(),
            // No parts where it has some, too many parts, and a part that is no raw block.
            [b"\xa3", lean, &b"\x65parts\x80"[..], links, encoding].concat(),
            model_index(LEAN, &[parts[0]; 17]),
            model_index(LEAN, &[&model_cid(text)]),
            // Another encoding.
            [&good[..good.len() - 1], b"0"].concat(),
            [&good[..good.len() - 1], b"2"].concat(),
            // A Lean that is no version.
            model_index("", &parts),
            model_index("4.37.1 ", &parts),
            model_index("V4.37.1", &parts),
            model_index("4.37.1-rc1-and-much-more", &parts),
        ];
        for bad in cases {
            assert_eq!(model(&bad).unwrap(), None, "{}", hex(&bad));
            let world = Fake::new();
            publish(&world, &rule);
            let key = world.block(&root(&world.block(&bad, Codec::Dag), &world.block(TERM, Codec::Raw)), Codec::Dag);
            let text = read(&get(&world), &key).unwrap_err().text;
            assert!(
                text.starts_with(&format!("The rule {key} is in a format that this version does not read")),
                "{text}"
            );
        }
    }

    #[test]
    fn another_lean_is_refused_by_name() {
        let (rule, _) = large(1);
        let parts = listed(rule.model());
        for version in ["4.36.0", "4.37.0", "4.37.1-rc1", "4.38.0", "5"] {
            let world = Fake::new();
            publish(&world, &rule);
            let other = model_index(version, &parts);
            let key = world.block(&root(&world.block(&other, Codec::Dag), &world.block(TERM, Codec::Raw)), Codec::Dag);
            world.called("get");
            let error = read(&get(&world), &key).unwrap_err();
            let text =
                format!("These Lean definitions need Lean {version}. This version of ethotype checks with Lean 4.37.1");
            assert_eq!((error.kind, error.text), (crate::error::Kind::Invalid, text));
            // Nothing of such a model is fetched.
            assert_eq!(world.called("get"), 3);
        }
    }

    /// A published library with this text, on the model or library with this CID. Returns it with its own CID.
    fn shelve(world: &Fake, base: &str, text: &[u8]) -> (Arc<Library>, String) {
        let library = Library::new(base, Text::cut(text).unwrap()).unwrap();
        for block in library.text.blocks() {
            world.block(block, Codec::Raw);
        }
        let key = world.block(&identity::library(&library), Codec::Dag);
        (Arc::new(library), key)
    }

    fn lines(count: usize, word: &str) -> Vec<u8> {
        (0..count).flat_map(|i| format!("{word}{i:010}\n").into_bytes()).collect()
    }

    #[test]
    fn a_library_and_its_list() {
        // Also on the model without parts.
        for (rule, count, parts) in [(Rule::plain(TERM), 1, 1), (large(1).0, 200_000, 3), (large(1).0, 16 * 87381, 16)]
        {
            let (world, base) = (Fake::new(), model_cid(rule.model()));
            let (found, key) = shelve(&world, &base, &lines(count, "t"));
            // One list of links: what the library rests on, its parts in order, the encoding.
            let raw = identity::library(&found);
            let keys = listed(&found.text);
            let links: Vec<u8> = keys.iter().flat_map(|key| identity::link(key)).collect();
            let head = [&b"\xa3\x64base"[..], &identity::link(&base), b"\x65parts", &[0x80 + parts as u8]].concat();
            assert_eq!(raw, [&head[..], &links, b"\x68encoding\x77ethotype-ndjson-zlib-v1"].concat());
            assert_eq!((keys.len(), raw.len()), (parts, 87 + 41 * parts));
            assert!(raw.len() <= MAX_INDEX && model(&raw).unwrap().is_none());
            assert_eq!(library(&raw), Some((base, keys.iter().map(|key| key.to_string()).collect())));
            assert_eq!(found.text.unpack().unwrap(), lines(count, "t"));
            // A proof names the list. The list and the parts are fetched, and nothing of the model.
            world.called("get");
            assert_eq!(libraries(&get(&world), &key, &rule).unwrap(), std::slice::from_ref(&found));
            assert_eq!(world.called("get"), 1 + parts);
            let layers = identity::chain(rule.model(), std::slice::from_ref(&found), Some(&key)).unwrap();
            assert_eq!((layers.len(), &layers[0].cid, &layers[0].library), (1, &key, &found));
            // A part that is cut off or changed is another block than the one that the list links.
            let part = keys[parts - 1];
            let good = world.blocks.borrow()[part].clone();
            let flipped = [&good[..good.len() - 1], &[good[good.len() - 1] ^ 1]].concat();
            for bad in [&good[..good.len() - 1], &flipped, &models::deflate(b"other\n", 9)] {
                world.blocks.borrow_mut().insert(part.into(), bad.to_vec());
                assert!(libraries(&get(&world), &key, &rule).is_err());
            }
            world.blocks.borrow_mut().remove(part);
            assert_eq!(libraries(&get(&world), &key, &rule).unwrap_err().kind, crate::error::Kind::Ipfs);
        }
    }

    #[test]
    fn only_the_canonical_list_of_a_library() {
        let (rule, _) = large(1);
        let base_cid = model_cid(rule.model());
        let world = Fake::new();
        let (library, _) = shelve(&world, &base_cid, &lines(200_000, "t"));
        let parts: Vec<_> = library.text.parts().iter().map(|part| part.cid.as_str()).collect();
        let good = library_index(&base_cid, &parts);
        assert!(super::library(&good).is_some());
        let links = &good[54..good.len() - 33];
        let (base, list, encoding) = (&good[1..47], &good[47..good.len() - 33], &good[good.len() - 33..]);
        let cases: Vec<Vec<u8>> = vec![
            // The keys in another order.
            [b"\xa3", encoding, base, list].concat(),
            [b"\xa3", list, base, encoding].concat(),
            // The length of the list in two bytes, and a list without an end.
            [b"\xa3", base, &b"\x65parts\x98\x03"[..], links, encoding].concat(),
            [b"\xa3", base, &b"\x65parts\x9f"[..], links, b"\xff", encoding].concat(),
            // More or less than it says.
            [&good[..], b"\0"].concat(),
            good[..good.len() - 1].to_vec(),
            [b"\xa4", base, list, encoding, &b"\x61x\x61y"[..]].concat(),
            [b"\xa4", base, &b"\x64lean\x664.37.1"[..], list, encoding].concat(),
            [b"\xa3", base, &b"\x65parts\x83"[..], &links[..82], encoding].concat(),
            [b"\xa2", base, list].concat(),
            // No parts, too many parts, and a part that is no raw block.
            [b"\xa3", base, &b"\x65parts\x80"[..], encoding].concat(),
            library_index(&base_cid, &[parts[0]; 17]),
            library_index(&base_cid, &[&base_cid]),
            // It rests on something that no DAG-CBOR CID names.
            library_index(parts[0], &parts),
            // Another encoding.
            [&good[..good.len() - 1], b"0"].concat(),
            [&good[..good.len() - 1], b"2"].concat(),
            // The list of a model.
            identity::model(rule.model()),
            vec![],
        ];
        for bad in cases {
            assert_eq!(super::library(&bad), None, "{}", hex(&bad));
            let key = world.block(&bad, Codec::Dag);
            let error = libraries(&get(&world), &key, &rule).unwrap_err().text;
            let known = bad == identity::model(rule.model());
            assert_eq!(error.contains("which is neither a library nor a model"), !known, "{error}");
        }
    }

    #[test]
    fn libraries_lead_to_the_model_of_the_rule() {
        let (world, (rule, _), (other, _)) = (Fake::new(), large(1), large(2));
        let (model, foreign) = (model_cid(rule.model()), model_cid(other.model()));
        publish(&world, &rule);
        publish(&world, &other);
        // Four libraries, one on the other, are the most.
        let (mut below, mut all, mut keys) = (model.clone(), vec![], vec![]);
        for i in 0..=limits::LIBRARIES {
            let (library, key) = shelve(&world, &below, &lines(1, &format!("layer{i}")));
            (below, _) = (key.clone(), all.push(library));
            keys.push(key);
        }
        for count in 1..=limits::LIBRARIES {
            let found = libraries(&get(&world), &keys[count - 1], &rule).unwrap();
            assert_eq!(found, all[..count]);
            let layers = identity::chain(rule.model(), &found, Some(&keys[count - 1])).unwrap();
            assert_eq!(
                layers.iter().map(|layer| &layer.cid).collect::<Vec<_>>(),
                keys[..count].iter().collect::<Vec<_>>()
            );
        }
        let error = libraries(&get(&world), &keys[4], &rule).unwrap_err().text;
        assert_eq!(error, "This proof needs more than 4 libraries, one on the other");
        // The checker takes only the libraries that the proof names, in their order, on the model of its rule.
        let chain = |rule: &Rule, libraries: &[Arc<Library>], named: &str| {
            identity::chain(rule.model(), libraries, Some(named)).map(|layers| layers.len()).map_err(|err| err.text)
        };
        assert_eq!(chain(&rule, &all[..2], &keys[1]), Ok(2));
        assert_eq!(chain(&rule, &all, &keys[4]).unwrap_err(), "This proof needs 5 libraries. 4 is the most");
        assert!(chain(&rule, &[], &keys[0]).unwrap_err().ends_with("which is missing"));
        assert!(chain(&rule, &all[..2], &keys[0]).unwrap_err().contains("came with it"));
        assert!(chain(&rule, &all[..1], &keys[1]).unwrap_err().contains("came with it"));
        assert!(chain(&rule, &all[1..2], &keys[1]).unwrap_err().contains("The model of this rule is"));
        let swapped = [all[1].clone(), all[0].clone()];
        assert!(chain(&rule, &swapped, &keys[1]).unwrap_err().contains("The model of this rule is"));
        let twice = [all[0].clone(), all[0].clone()];
        assert!(chain(&rule, &twice, &keys[0]).unwrap_err().contains("The library below it is"));
        // Other parts under the same name are another library.
        let changed = Arc::new(Library::new(&model, Text::cut(b"other\n").unwrap()).unwrap());
        assert!(chain(&rule, &[changed], &keys[0]).unwrap_err().contains("came with it"));
        // A proof that names none has none.
        assert_eq!(identity::chain(rule.model(), &[], None).unwrap(), vec![]);
        let extra = identity::chain(rule.model(), &all[..1], None).unwrap_err().text;
        assert_eq!(extra, "This proof names no library, and 1 came with it");
        // A library of another model, and one that rests on such a library.
        let (low, first) = shelve(&world, &foreign, &lines(1, "low"));
        let (high, second) = shelve(&world, &first, &lines(1, "high"));
        for key in [&first, &second] {
            let error = libraries(&get(&world), key, &rule).unwrap_err().text;
            let expected =
                format!("A library of this proof rests on {foreign}, a model that is not the model of this rule");
            assert_eq!(error, expected);
            assert_eq!(libraries(&get(&world), key, &other).unwrap().len(), if key == &first { 1 } else { 2 });
        }
        assert!(chain(&rule, &[low.clone(), high.clone()], &second).unwrap_err().contains("The model of this rule is"));
        assert_eq!(chain(&other, &[low, high], &second), Ok(2));
        // A proof that names a model.
        let error = libraries(&get(&world), &model, &rule).unwrap_err().text;
        assert_eq!(error, "This proof names the model of its rule where it should name a library");
        let error = libraries(&get(&world), &foreign, &rule).unwrap_err().text;
        assert_eq!(error, format!("This proof names {foreign}, a model that is not the model of this rule"));
        // A model for another Lean is not the model of this rule either.
        let parts = listed(rule.model());
        let older = world.block(&model_index("4.35.0", &parts), Codec::Dag);
        let (_, key) = shelve(&world, &older, &lines(1, "old"));
        assert!(
            libraries(&get(&world), &key, &rule)
                .unwrap_err()
                .text
                .ends_with("a model that is not the model of this rule")
        );
    }

    #[test]
    fn a_library_rests_on_a_model_or_a_library() {
        let (world, (rule, _)) = (Fake::new(), large(1));
        for base in [publish(&world, &rule), world.block(b"other", Codec::Dag)] {
            let (_, key) = shelve(&world, &base, &lines(1, "t"));
            let error = libraries(&get(&world), &key, &rule).unwrap_err().text;
            let reason = "which is neither a library nor a model";
            assert_eq!(error, format!("A library of this proof rests on {base}, {reason}"));
        }
    }

    #[test]
    fn shared_blocks_are_pinned_once() {
        let (world, (rule, _)) = (Fake::new(), large(200_000));
        let put = |data: &[u8], codec| world.put(data, codec);
        publish_models(&put, &[rule.model(), rule.model(), &Text::default()]).unwrap();
        assert_eq!(world.called("put"), 3 + 2);
        publish_models(&put, &[]).unwrap();
        assert_eq!(world.called("put"), 0);
    }
}
