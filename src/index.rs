//! The index of proofs, `pcc-index-v1`: which proof is about which rule and which contract. Anybody can read such a list,
//! and nobody has to trust it, because Lean checks every proof.
use crate::{
    content::{Codec, link_target, valid},
    document::{self, Document, Page, Proof},
    error::Result,
    identity::link,
    invalid, limits, need, root,
};
use std::collections::BTreeMap;

pub const FORMAT: &str = "pcc-index-v1";

/// A proof as an index lists it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listed {
    pub property: String,
    /// The SHA-256 of the contract in lowercase hex.
    pub digest: String,
    pub proof: String,
}

/// What one source says about proofs, whichever format it has.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Listing {
    pub proofs: Vec<Listed>,
    /// More sources of the same publisher, in the order in which they are read: the pages of a document, or the indexes of
    /// a root.
    pub more: Vec<String>,
}

impl Listing {
    /// Read a DAG-CBOR block: a document, one of its pages, or an index of version 0.3.
    pub fn decode(raw: &[u8]) -> Result<Self> {
        match document::format(raw).as_deref() {
            Some(document::FORMAT) => Document::decode(raw).map(Self::from),
            Some(document::PAGE) => Ok(Self { proofs: listed(Page::decode(raw)?.proofs), more: vec![] }),
            _ => Ok(Self { proofs: Index::decode(raw)?.proofs().collect(), more: vec![] }),
        }
    }

    /// Read a raw block: a proof, which stands for itself, or a root of version 0.3.
    pub fn raw(raw: &[u8]) -> Result<Self> {
        if let Ok(proof) = Proof::of(raw) {
            return Ok(Self { proofs: listed(vec![proof]), more: vec![] });
        }
        Ok(Self { proofs: vec![], more: root::decode(raw)?.proofs })
    }

    /// The proofs about this rule and this contract.
    pub fn about(&self, property: &str, digest: &str) -> Vec<String> {
        let fits = |listed: &&Listed| listed.property == property && listed.digest == digest;
        self.proofs.iter().filter(fits).map(|listed| listed.proof.clone()).collect()
    }
}

impl From<Document> for Listing {
    fn from(document: Document) -> Self {
        Self { proofs: listed(document.proofs), more: document.older }
    }
}

fn listed(proofs: Vec<Proof>) -> Vec<Listed> {
    let row = |proof: Proof| Listed { property: proof.rule, digest: proof.contract, proof: proof.proof };
    proofs.into_iter().map(row).collect()
}

/// One proof for each rule and contract: the CID of the rule, then the SHA-256 of the contract, then the CID of the
/// proof.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Index(BTreeMap<String, BTreeMap<String, String>>);

pub(crate) fn is_digest(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

impl Index {
    pub fn proofs(&self) -> impl Iterator<Item = Listed> + '_ {
        self.0.iter().flat_map(|(property, proofs)| {
            proofs.iter().map(|(digest, proof)| Listed {
                property: property.clone(),
                digest: digest.clone(),
                proof: proof.clone(),
            })
        })
    }

    /// The canonical DAG-CBOR. Direct links let a mirror keep the index and its proofs with one pin.
    fn encoded(&self) -> Vec<u8> {
        let mut out = [&[0xa2], &b"\x66format\x6c"[..], FORMAT.as_bytes(), b"\x66proofs"].concat();
        head(self.0.len(), &mut out);
        for (property, proofs) in &self.0 {
            out.extend([b"\x78\x3b", property.as_bytes()].concat());
            head(proofs.len(), &mut out);
            for (digest, proof) in proofs {
                out.extend([b"\x78\x40", digest.as_bytes(), &link(proof)].concat());
            }
        }
        out
    }

    /// Read a block. It has the one encoding of what it says.
    pub fn decode(raw: &[u8]) -> Result<Self> {
        let index = Reader(raw).index().filter(|index| index.encoded() == raw);
        let index = index.ok_or_else(|| invalid!("Expected an index of proofs in the format {FORMAT}"))?;
        need!(index.proofs().count() <= limits::ENTRIES, "An index has at most {} proofs", limits::ENTRIES);
        Ok(index)
    }
}

/// The start of a map with this many entries.
fn head(count: usize, out: &mut Vec<u8>) {
    match count {
        ..24 => out.push(0xa0 + count as u8),
        24..256 => out.extend([0xb8, count as u8]),
        256..65536 => out.extend([0xb9, (count >> 8) as u8, count as u8]),
        // No block has room for so many.
        _ => out.extend([&[0xba][..], &(count as u32).to_be_bytes()].concat()),
    }
}

/// The rest of a block. What it accepts is compared with the one encoding afterwards.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        let (part, rest) = self.0.split_at_checked(count)?;
        self.0 = rest;
        Some(part)
    }

    /// A text of this many bytes, 24 to 255.
    fn text(&mut self, length: u8) -> Option<String> {
        let start = self.take(2)?;
        let text = self.take(length.into()).filter(|_| start == [0x78, length])?;
        String::from_utf8(text.to_vec()).ok()
    }

    /// How many entries a map has.
    fn map(&mut self) -> Option<usize> {
        match self.take(1)?[0] {
            small @ 0xa0..=0xb7 => Some((small - 0xa0).into()),
            0xb8 => Some(self.take(1)?[0].into()),
            0xb9 => Some(u16::from_be_bytes(self.take(2)?.try_into().ok()?).into()),
            _ => None,
        }
    }

    fn index(mut self) -> Option<Index> {
        self.0 = self.0.strip_prefix(b"\xa2\x66format\x6c")?.strip_prefix(FORMAT.as_bytes())?;
        self.0 = self.0.strip_prefix(b"\x66proofs")?;
        let mut index = Index::default();
        for _ in 0..self.map()? {
            let property = self.text(59).filter(|key| valid(key, Codec::Dag))?;
            let count = self.map().filter(|count| *count > 0)?;
            let proofs = index.0.entry(property).or_default();
            for _ in 0..count {
                let digest = self.text(64).filter(|digest| is_digest(digest))?;
                let target = self.take(41)?.strip_prefix(b"\xd8\x2a\x58\x25\x00")?;
                let proof = link_target(target).ok().filter(|proof| valid(proof, Codec::Raw))?;
                proofs.insert(digest, proof);
            }
        }
        self.0.is_empty().then_some(index)
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::content::{cid, hex, sha256};

    fn rule(name: u32) -> String {
        cid(&name.to_be_bytes(), Codec::Dag)
    }

    /// The proof of this rule about this contract.
    pub fn listed(name: u32, contract: u32) -> Listed {
        let digest = hex(&sha256(&contract.to_be_bytes()));
        Listed { property: rule(name), digest, proof: cid(format!("{name} {contract}").as_bytes(), Codec::Raw) }
    }

    /// The block that version 0.3 wrote for these proofs.
    pub fn raw(proofs: &[Listed]) -> Vec<u8> {
        index(proofs).encoded()
    }

    fn index(proofs: &[Listed]) -> Index {
        let mut index = Index::default();
        for Listed { property, digest, proof } in proofs {
            index.0.entry(property.clone()).or_default().insert(digest.clone(), proof.clone());
        }
        index
    }

    fn many(rules: u32, contracts: u32) -> Index {
        let pairs = (0..rules).flat_map(|name| (0..contracts).map(move |contract| listed(name, contract)));
        index(&pairs.collect::<Vec<_>>())
    }

    #[test]
    fn one_answer_for_every_format() {
        let whole = Document::decode(include_bytes!("../tests/data/documents/wallet.winterlock.app.cbor")).unwrap();
        let first = &whole.proofs[0];
        let expected =
            |more: &[String]| Listing { proofs: whole.proofs.iter().map(row).collect(), more: more.to_vec() };
        fn row(proof: &Proof) -> Listed {
            Listed { property: proof.rule.clone(), digest: proof.contract.clone(), proof: proof.proof.clone() }
        }
        let page = Page { proofs: whole.proofs.clone(), ..Page::default() };
        let older = vec![cid(b"page", Codec::Dag)];
        let document = Document { older: older.clone(), ..whole.clone() };
        let old = raw(&expected(&[]).proofs);
        assert_eq!(Listing::decode(&document.raw().unwrap()).unwrap(), expected(&older));
        assert_eq!(Listing::decode(&page.raw().unwrap()).unwrap(), expected(&[]));
        let old = Listing::decode(&old).unwrap();
        for listing in [&old, &expected(&[])] {
            let found = listing.about(&first.rule, &first.contract);
            assert!(found.contains(&first.proof), "{found:?}");
            assert!(listing.about(&first.rule, &"00".repeat(32)).is_empty());
            assert!(listing.about(&first.proof, &first.contract).is_empty());
        }
        // What only says that it is one of them is an error, and so is everything else.
        let half = document.raw().unwrap();
        assert!(Listing::decode(&Document::default().raw().unwrap()).is_ok());
        for bad in [&half[..half.len() - 1], b"", b"{}"] {
            assert!(Listing::decode(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn an_index_is_read_as_it_was_written() {
        for (rules, contracts) in
            [(0, 0), (1, 1), (1, 23), (1, 24), (1, 255), (1, 256), (23, 2), (24, 2), (255, 3), (256, 3), (1, 8192)]
        {
            let index = many(rules, contracts);
            let read = Index::decode(&index.encoded()).unwrap();
            assert_eq!(read, index, "{rules} {contracts}");
            assert_eq!(read.proofs().count() as u32, rules * contracts);
        }
        let over = many(1, limits::ENTRIES as u32 + 1).encoded();
        assert_eq!(Index::decode(&over).unwrap_err().text, "An index has at most 8192 proofs");
    }

    #[test]
    fn there_is_one_encoding() {
        let index = index(&[listed(0, 0), listed(1, 0), listed(1, 1)]);
        let good = index.encoded();
        assert_eq!(Index::decode(&good).unwrap(), index);
        for cut in 0..good.len() {
            assert!(Index::decode(&good[..cut]).is_err());
        }
        // Another byte is another index or none.
        for at in 0..good.len() {
            let mut changed = good.clone();
            changed[at] ^= 1;
            if let Ok(other) = Index::decode(&changed) {
                assert!(other != index && other.encoded() == changed);
            }
        }
        let replaced = |from: &[u8], to: &[u8]| {
            let at = good.windows(from.len()).position(|part| part == from).unwrap();
            [&good[..at], to, &good[at + from.len()..]].concat()
        };
        let mut rules: Vec<String> = index.0.keys().cloned().collect();
        let first = listed(0, 0);
        // The start of the block up to the rules, and one rule with one proof.
        let start = &many(0, 0).encoded()[..];
        let entry = |rule: &str, digest: &str| {
            [b"\x78\x3b", rule.as_bytes(), b"\xa1\x78\x40", digest.as_bytes(), &link(&first.proof)].concat()
        };
        let whole = |count: &[u8], entries: &[Vec<u8>]| [&start[..start.len() - 1], count, &entries.concat()].concat();
        let two: Vec<_> = rules.iter().map(|rule| entry(rule, &first.digest)).collect();
        assert!(Index::decode(&whole(b"\xa2", &two)).is_ok());
        rules.reverse();
        let turned: Vec<_> = rules.iter().map(|rule| entry(rule, &first.digest)).collect();
        for bad in [
            vec![],
            [&good[..], b"\0"].concat(),
            replaced(b"index-v1", b"index-v2"),
            replaced(b"proofs", b"proofz"),
            // Keys in another order, twice the same rule, and a longer spelling of a number.
            whole(b"\xa2", &turned),
            whole(b"\xa2", &[two[0].clone(), two[0].clone()]),
            whole(b"\xb8\x02", &two),
            whole(b"\xb9\0\x02", &two),
            // A rule without a proof, a rule that is no rule, and a digest that is none.
            whole(b"\xa1", &[[b"\x78\x3b", rules[0].as_bytes(), b"\xa0"].concat()]),
            whole(b"\xa1", &[entry(&first.proof, &first.digest)]),
            whole(b"\xa1", &[entry(&rules[0], &first.digest.to_uppercase())]),
            whole(b"\xa1", &[entry(&rules[0], &"g".repeat(64))]),
        ] {
            assert!(Index::decode(&bad).is_err());
        }
    }
}
