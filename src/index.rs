//! What a source lists about proofs: which proof is about which rule and which contract. Anybody can publish such a list,
//! and nobody has to trust it, because Lean checks every proof.
use crate::{
    document::{self, Document, Page, Proof},
    error::Result,
};

/// A proof as a source lists it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listed {
    pub property: String,
    /// The SHA-256 of the contract in lowercase hex.
    pub digest: String,
    pub proof: String,
}

/// What one source says about proofs: a document, one of its pages, or a proof itself.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Listing {
    pub proofs: Vec<Listed>,
    /// The pages of a document, in the order in which they are read.
    pub more: Vec<String>,
}

impl Listing {
    /// Read a DAG-CBOR block: a document or one of its pages.
    pub fn decode(raw: &[u8]) -> Result<Self> {
        if document::format(raw).as_deref() == Some(document::PAGE) {
            return Ok(Self { proofs: listed(Page::decode(raw)?.proofs), more: vec![] });
        }
        Document::decode(raw).map(Self::from)
    }

    /// Read a raw block: a proof, which stands for itself.
    pub fn raw(raw: &[u8]) -> Result<Self> {
        Ok(Self { proofs: listed(vec![Proof::of(raw)?]), more: vec![] })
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        composition::{Claim, Header},
        content::{Codec, cid, hex, sha256},
        models::deflate,
    };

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
        assert_eq!(Listing::decode(&document.raw().unwrap()).unwrap(), expected(&older));
        assert_eq!(Listing::decode(&page.raw().unwrap()).unwrap(), expected(&[]));
        let found = expected(&[]).about(&first.rule, &first.contract);
        assert!(found.contains(&first.proof), "{found:?}");
        assert!(expected(&[]).about(&first.rule, &"00".repeat(32)).is_empty());
        assert!(expected(&[]).about(&first.proof, &first.contract).is_empty());
        // What only says that it is one of them is an error, and so is everything else.
        let half = document.raw().unwrap();
        assert!(Listing::decode(&Document::default().raw().unwrap()).is_ok());
        for bad in [&half[..half.len() - 1], b"", b"{}"] {
            assert!(Listing::decode(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn a_proof_stands_for_itself() {
        let rule = cid(b"rule", Codec::Dag);
        let proof = deflate(format!("{}\n", Header::new(Claim::Pass).line(&rule, b"\x01")).as_bytes(), 9);
        let itself = Listed { property: rule, digest: hex(&sha256(b"\x01")), proof: cid(&proof, Codec::Raw) };
        assert_eq!(Listing::raw(&proof).unwrap(), Listing { proofs: vec![itself], more: vec![] });
        for bad in [&b"{}"[..], b""] {
            assert!(Listing::raw(bad).is_err(), "{bad:?}");
        }
    }
}
