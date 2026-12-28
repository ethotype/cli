//! The first line of a proof, and how a proof uses the rules of others. Shared by publishers, discovery and replay.
use crate::{
    content::{Codec, hex, sha256, valid},
    error::Result,
    inputs, invalid, limits,
    models::{self, Rule},
    need,
};

/// What a proof says about its rule and its contracts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Claim {
    /// The rule holds.
    Pass,
    /// It does not hold.
    Fail,
    /// It holds exactly for the values that the evaluator accepts.
    Iff,
    /// It holds for the values that the evaluator accepts. Nothing is said about the others.
    If,
}

impl Claim {
    pub const ALL: [Self; 4] = [Self::Pass, Self::Fail, Self::Iff, Self::If];

    pub fn name(self) -> &'static str {
        match self {
            Self::Pass => "PASS",
            Self::Fail => "FAIL",
            Self::Iff => "IFF",
            Self::If => "IF",
        }
    }

    /// The claim with this name.
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|claim| claim.name() == name)
    }

    /// Whether the claim is about an evaluator. Then the rule has values, and otherwise it has none.
    pub fn tests(self) -> bool {
        matches!(self, Self::Iff | Self::If)
    }
}

/// The first line of a proof: `ethotype-proof-v1 CLAIM RULE SIZE SHA256 LIBRARY EVALUATOR PREMISE…`. The rule and the contract
/// are those of the question, and a proof that names others is no answer to it. The line decides nothing else about them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    pub claim: Claim,
    /// The CID of the uppermost library that the proof uses.
    pub library: Option<String>,
    /// The row of the evaluator.
    pub evaluator: Option<usize>,
    /// For each premise its rule and the contracts that it is about, by their place among those of this proof.
    pub premises: Vec<(Vec<usize>, String)>,
}

impl Header {
    /// A claim that needs no library and no premise. An evaluator is in the first row.
    pub fn new(claim: Claim) -> Self {
        Self { claim, library: None, evaluator: claim.tests().then_some(0), premises: vec![] }
    }

    /// The line for a proof of this rule about this contract, without its end.
    pub fn line(&self, rule: &str, code: &[u8]) -> String {
        let library = self.library.as_deref().unwrap_or("-");
        let evaluator = self.evaluator.map_or("-".into(), |row| row.to_string());
        let (claim, size, digest) = (self.claim.name(), code.len(), hex(&sha256(code)));
        let mut line = format!("ethotype-proof-v1 {claim} {rule} {size} {digest} {library} {evaluator}");
        for (contracts, rule) in &self.premises {
            line += &format!(" {}", reference(contracts, rule));
        }
        line
    }

    /// Read the line of a proof of this rule about this contract. There is one way to write it. Lean reads it again.
    pub fn read(raw: &[u8], rule: &str, code: &[u8]) -> Result<Self> {
        let wrong = || invalid!("This is no proof about this contract");
        let line = first(raw).ok_or_else(wrong)?;
        if let Some(About { rule: named, .. }) = about(raw) {
            need!(named == rule, "This proof is about the rule {named} and not about {rule}");
        }
        let mut words = line.split(' ');
        let claim = words.nth(1).and_then(Claim::named);
        let mut field = words.skip(3).map(|word| Some(word).filter(|&word| word != "-"));
        let library = field.next().ok_or_else(wrong)?.map(String::from);
        let evaluator = field.next().ok_or_else(wrong)?.map(|row| row.parse().map_err(|_| wrong())).transpose()?;
        let premises = field.map(|word| word.and_then(premise).ok_or_else(|| invalid!("Invalid premise reference")));
        let (claim, premises) = (claim.ok_or_else(wrong)?, premises.collect::<Result<Vec<_>>>()?);
        let found = Self { claim, library, evaluator, premises };
        need!(found.line(rule, code) == line, "This is no proof about this contract");
        need!(found.library.iter().all(|key| valid(key, Codec::Dag)), "A proof names a library by its CID");
        need!(claim.tests() == found.evaluator.is_some(), "Only the claims IFF and IF have an evaluator");
        need!(found.premises.len() <= limits::PREMISES, "Expected at most {} premises", limits::PREMISES);
        Ok(found)
    }
}

/// What a proof says that it is about, for a reader who does not have the contract or asks about nothing yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct About {
    /// None for a word that is no claim of this version.
    pub claim: Option<Claim>,
    pub rule: String,
    /// The SHA-256 of the contract.
    pub digest: String,
    pub library: Option<String>,
    /// The rules that somebody else has to show for it.
    pub premises: Vec<String>,
}

/// Nothing here is checked but the form. None for a block that is no proof.
pub fn about(raw: &[u8]) -> Option<About> {
    let words: Vec<&str> = first(raw)?.split(' ').collect();
    let ["ethotype-proof-v1", claim, rule, _, digest, library, ref rest @ ..] = words[..] else { return None };
    let library = Some(library).filter(|key| valid(key, Codec::Dag)).map(String::from);
    valid(rule, Codec::Dag).then(|| About {
        claim: Claim::named(claim),
        rule: rule.into(),
        digest: digest.into(),
        library,
        premises: rest.iter().skip(1).filter_map(|word| Some(premise(word)?.1)).collect(),
    })
}

/// The first line without its end, if it is short enough.
fn first(raw: &[u8]) -> Option<&str> {
    let end = raw.iter().take(limits::HEADER + 1).position(|&c| c == b'\n')?;
    std::str::from_utf8(&raw[..end]).ok()
}

/// `CONTRACTS:RULE`
fn premise(word: &str) -> Option<(Vec<usize>, String)> {
    let (field, key) = word.split_once(':')?;
    let mut contracts = vec![];
    for item in field.split(',') {
        let place: usize = item.parse().ok()?;
        if place > limits::INPUTS || contracts.contains(&place) {
            return None;
        }
        contracts.push(place);
    }
    valid(key, Codec::Dag).then(|| (contracts, key.to_string()))
}

/// Exactly one complete zlib stream.
pub fn unpack(data: &[u8]) -> Result<Vec<u8>> {
    models::inflate(data, limits::PROOF).ok_or_else(|| invalid!("Invalid or oversized proof stream"))
}

/// The contracts that a premise is about if its rule starts from this contract of the parent. The paths of the premise
/// must be among those of the parent.
pub fn bind(paths: &[String], index: usize, rule: &Rule) -> Result<Vec<usize>> {
    let (child, scalars) = inputs::split(&inputs::names(rule)?);
    need!(scalars.is_empty(), "A premise is a rule without values. This one reads {}", scalars.join(" "));
    need!(index <= paths.len(), "Unknown premise subject");
    let prefix = if index == 0 { String::new() } else { format!("{}/", paths[index - 1]) };
    let mut binding = vec![index];
    for path in child {
        let full = format!("{prefix}{path}");
        let place = paths.iter().position(|known| *known == full);
        binding.push(place.ok_or_else(|| invalid!("Premise requires an undeclared code path"))? + 1);
    }
    Ok(binding)
}

pub fn csv(items: &[usize]) -> String {
    items.iter().map(usize::to_string).collect::<Vec<_>>().join(",")
}

pub fn reference(contracts: &[usize], key: &str) -> String {
    format!("{}:{key}", csv(contracts))
}

/// Map the contracts of one premise to those of the whole check. positions are the ones of the parent.
pub fn subjects(paths: &[String], positions: &[usize], local: &[usize], rule: &Rule) -> Result<Vec<usize>> {
    need!(bind(paths, local[0], rule)? == local, "Premise subject mismatch");
    local.iter().map(|&i| positions.get(i).copied().ok_or_else(|| invalid!("Premise subject mismatch"))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(name: &str) -> String {
        crate::content::cid(name.as_bytes(), Codec::Dag)
    }

    #[test]
    fn first_lines() {
        let code = b"\0\x01";
        let digest = hex(&sha256(code));
        let (rule, leaf, library) = (key("rule"), key("leaf"), key("library"));
        let good = [
            (Header::new(Claim::Pass), format!("PASS {rule} 2 {digest} - -")),
            (Header::new(Claim::Fail), format!("FAIL {rule} 2 {digest} - -")),
            (Header { evaluator: Some(65535), ..Header::new(Claim::If) }, format!("IF {rule} 2 {digest} - 65535")),
            (
                Header {
                    claim: Claim::Iff,
                    library: Some(library.clone()),
                    evaluator: Some(7),
                    premises: vec![(vec![0, 8], leaf.clone()), (vec![1], leaf.clone())],
                },
                format!("IFF {rule} 2 {digest} {library} 7 0,8:{leaf} 1:{leaf}"),
            ),
        ];
        for (header, line) in good {
            let line = format!("ethotype-proof-v1 {line}");
            assert_eq!(header.line(&rule, code), line);
            assert_eq!(Header::read(format!("{line}\nc True\n").as_bytes(), &rule, code).unwrap(), header);
            // The line has an end, and it is about one contract.
            assert!(Header::read(line.as_bytes(), &rule, code).is_err());
            assert!(Header::read(format!("{line}\n").as_bytes(), &rule, b"\0\x02").is_err());
            // It is about one rule too, and says which one.
            let other = Header::read(format!("{line}\n").as_bytes(), &leaf, code).unwrap_err().text;
            assert_eq!(other, format!("This proof is about the rule {rule} and not about {leaf}"));
            let about = about(format!("{line}\n").as_bytes()).unwrap();
            assert_eq!((about.claim, about.library), (Some(header.claim), header.library));
            assert_eq!((about.rule, about.digest), (rule.clone(), digest.clone()));
        }
        // The longest one has eight premises about all contracts.
        let long = Header {
            claim: Claim::Pass,
            library: Some(library.clone()),
            evaluator: None,
            premises: vec![((0..=8).collect(), leaf.clone()); 8],
        };
        let line = long.line(&rule, &vec![0; limits::CONTRACT]);
        assert_eq!(line.len() + "65535".len() - 1, limits::HEADER);
        assert!(Header::read((line + "\n").as_bytes(), &rule, &vec![0; limits::CONTRACT]).is_ok());
        let refs = format!(" 0:{leaf}").repeat(9);
        for bad in [
            String::new(),
            format!("PASS {rule} 2 {digest}"),
            format!("PASS {rule} 2 {digest} -"),
            format!("PASS {rule} 2 {digest} - - "),
            format!("PASS  {rule} 2 {digest} - -"),
            format!("PASS {rule} 02 {digest} - -"),
            format!("PASS {rule} 2 {} - -", digest.to_uppercase()),
            format!("pass {rule} 2 {digest} - -"),
            format!("LINK {rule} 2 {digest} - - 0:{leaf}"),
            format!("EVAL {rule} 2 {digest} - 0"),
            // Without a rule, as the format once was, or with something else in its place.
            format!("PASS 2 {digest} - -"),
            format!("PASS - 2 {digest} - -"),
            format!("PASS {} 2 {digest} - -", rule.to_uppercase()),
            format!("PASS {} 2 {digest} - -", crate::content::cid(b"rule", Codec::Raw)),
            // An evaluator where none belongs, or the other way round.
            format!("PASS {rule} 2 {digest} - 0"),
            format!("FAIL {rule} 2 {digest} - 0"),
            format!("IFF {rule} 2 {digest} - -"),
            format!("IF {rule} 2 {digest} - -"),
            format!("IFF {rule} 2 {digest} - 07"),
            format!("IFF {rule} 2 {digest} - +7"),
            format!("IFF {rule} 2 {digest} - x"),
            // A library is a list of links.
            format!("PASS {rule} 2 {digest} {} -", crate::content::cid(b"library", Codec::Raw)),
            format!("PASS {rule} 2 {digest} library -"),
            // Premises.
            format!("PASS {rule} 2 {digest} - - -"),
            format!("PASS {rule} 2 {digest} - - {leaf}"),
            format!("PASS {rule} 2 {digest} - - 0:"),
            format!("PASS {rule} 2 {digest} - - :{leaf}"),
            format!("PASS {rule} 2 {digest} - - 9:{leaf}"),
            format!("PASS {rule} 2 {digest} - - 00:{leaf}"),
            format!("PASS {rule} 2 {digest} - - 0,0:{leaf}"),
            format!("PASS {rule} 2 {digest} - - 0,:{leaf}"),
            format!("PASS {rule} 2 {digest} - - 0:{}", crate::content::cid(b"leaf", Codec::Raw)),
            format!("PASS {rule} 2 {digest} - -{refs}"),
        ] {
            assert!(Header::read(format!("ethotype-proof-v1 {bad}\n").as_bytes(), &rule, code).is_err(), "{bad}");
        }
        for word in ["proof-v2", "ethotype-proof-v2", "ethotype-rule-v1", ""] {
            assert!(Header::read(format!("{word} PASS {rule} 2 {digest} - -\n").as_bytes(), &rule, code).is_err());
        }
    }

    #[test]
    fn a_premise_starts_at_one_contract_of_its_parent() {
        let paths = ["0", "0/1", "7"].map(String::from);
        let rule = |line: &str| Rule::plain(format!("ethotype-rule-v1{line}\nc True\n"));
        assert_eq!(bind(&paths, 0, &rule("")).unwrap(), [0]);
        assert_eq!(bind(&paths, 0, &rule(" code:7 code:0")).unwrap(), [0, 3, 1]);
        assert_eq!(bind(&paths, 1, &rule(" code:1")).unwrap(), [1, 2]);
        assert!(bind(&paths, 2, &rule(" code:1")).is_err() && bind(&paths, 4, &rule("")).is_err());
        let error = bind(&paths, 0, &rule(" wallet:a address")).unwrap_err().text;
        assert_eq!(error, "A premise is a rule without values. This one reads wallet:a address");
        assert_eq!(subjects(&paths, &[0, 2, 1, 3], &[1, 2], &rule(" code:1")).unwrap(), [2, 1]);
        assert!(subjects(&paths, &[0, 2, 1, 3], &[1, 3], &rule(" code:1")).is_err());
        assert!(subjects(&paths, &[0], &[1, 2], &rule(" code:1")).is_err());
    }
}
