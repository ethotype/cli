//! Read the text record of an ENS name that names its document, through the Universal Resolver. Never follow offchain
//! redirects.
use crate::{content, error::Result, invalid, uint::U256};
use serde_json::{Value, json};

const UNIVERSAL: &str = "0xeEeEEEeE14D718C2B47D9923Deab1335E144EeEe";
const RESOLVE: [u8; 4] = [0x90, 0x61, 0xb9, 0x23]; // resolve(bytes,bytes)
const TEXT: [u8; 4] = [0x59, 0xd1, 0xd4, 0x3c]; // text(bytes32,string)
/// The key of the text record. Resolvers write the hash of a key into their logs as a search field, so an index can find
/// the records that have ever had this one.
pub const KEY: &str = "eth.ethotype";
/// The longest text that is read. The one form that counts has 66 characters.
const LIMIT: usize = 256;
const WORD: usize = 32;
const ROUNDS: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

/// Ethereum's hash. The later standard SHA3-256 pads differently.
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    const RATE: usize = 136;
    let mut padded = data.to_vec();
    padded.push(1);
    padded.resize(padded.len().next_multiple_of(RATE), 0);
    *padded.last_mut().expect("at least one block") |= 0x80;
    let mut a = [0u64; 25];
    for block in padded.chunks(RATE) {
        for (lane, bytes) in a.iter_mut().zip(block.chunks(8)) {
            *lane ^= u64::from_le_bytes(bytes.try_into().expect("the rate is a multiple of 8"));
        }
        ROUNDS.iter().for_each(|constant| round(&mut a, *constant));
    }
    let mut out = [0; 32];
    for (bytes, lane) in out.chunks_mut(8).zip(a) {
        bytes.copy_from_slice(&lane.to_le_bytes());
    }
    out
}

fn round(a: &mut [u64; 25], constant: u64) {
    let c: [u64; 5] = std::array::from_fn(|x| (0..5).fold(0, |sum, y| sum ^ a[x + 5 * y]));
    for (i, lane) in a.iter_mut().enumerate() {
        *lane ^= c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1);
    }
    let (mut b, mut x, mut y) = (*a, 1, 0);
    for t in 0..24 {
        let next = (2 * x + 3 * y) % 5;
        b[y + 5 * next] = a[x + 5 * y].rotate_left((t + 1) * (t + 2) / 2 % 64);
        (x, y) = (y, next);
    }
    *a = std::array::from_fn(|i| b[i] ^ (!b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5]));
    a[0] ^= constant;
}

fn namehash(name: &str) -> [u8; WORD] {
    name.rsplit('.').fold([0; WORD], |node, label| keccak256(&[node, keccak256(label.as_bytes())].concat()))
}

fn number(value: usize) -> [u8; WORD] {
    U256::from(value as u64).0
}

fn packed(data: &[u8]) -> Vec<u8> {
    let mut out = [&number(data.len()), data].concat();
    out.resize(out.len().next_multiple_of(WORD), 0);
    out
}

/// The dynamic bytes value whose offset is stored at this position.
fn bytes(data: &[u8], position: usize) -> Option<&[u8]> {
    let read = |position: usize| {
        let word = data.get(position..position.checked_add(WORD)?)?;
        let (high, low) = word.split_at(WORD - 8);
        let value = u64::from_be_bytes(low.try_into().ok()?);
        high.iter().all(|&byte| byte == 0).then_some(value)?.try_into().ok()
    };
    let offset: usize = read(position)?;
    data.get(offset.checked_add(WORD)?..)?.get(..read(offset)?)
}

/// name is a valid domain, so each label is short.
fn request(name: &str) -> Value {
    let mut wire: Vec<u8> =
        name.split('.').flat_map(|label| [&[label.len() as u8], label.as_bytes()].concat()).collect();
    wire.push(0);
    let first = packed(&wire);
    let second = packed(&[&TEXT[..], &namehash(name), &number(2 * WORD), &packed(KEY.as_bytes())].concat());
    let data = [&RESOLVE[..], &number(2 * WORD), &number(2 * WORD + first.len()), &first, &second].concat();
    json!({"to": UNIVERSAL, "data": format!("0x{}", content::hex(&data))})
}

/// What an Ethereum service says about the record of a name. Two services that say the same have equal values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Said {
    /// The text. It is empty if the record is not set, or if the name has no resolver that could have one.
    Text(String),
    /// Why the name has no text that can be read. The chain says so, and the service did its work.
    Unreadable(String),
}

/// Ask through call(params), an eth_call. An error means that the service did not say anything about the name.
pub fn text(name: &str, call: &dyn Fn(Value) -> Result<String>) -> Result<Said> {
    let raw = match call(json!([request(name), "latest"])) {
        // Every service words this in its own way.
        Err(err) if err.text.to_ascii_lowercase().contains("revert") => {
            let why = "The call reverted. The name can be unknown, or have no resolver on the chain";
            return Ok(Said::Unreadable(why.into()));
        }
        raw => raw?,
    };
    let bad = || invalid!("Invalid ENS response");
    let data = raw.strip_prefix("0x").and_then(|digits| content::unhex(digits.as_bytes())).ok_or_else(bad)?;
    let answer = bytes(&data, 0).ok_or_else(bad)?;
    let resolver = data.get(WORD..2 * WORD).ok_or_else(bad)?;
    if resolver.iter().all(|&byte| byte == 0) {
        return Ok(Said::Text(String::new()));
    }
    let text = bytes(answer, 0).ok_or_else(bad)?;
    if text.len() > LIMIT {
        return Ok(Said::Unreadable(format!("It has {} bytes, and at most {LIMIT} are read", text.len())));
    }
    Ok(match String::from_utf8(text.to_vec()) {
        Ok(text) => Said::Text(text),
        Err(_) => Said::Unreadable("It is no valid UTF-8".into()),
    })
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::cell::RefCell;

    #[test]
    fn known_hashes() {
        for (data, hash) in [
            (&b""[..], "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
            (b"abc", "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"),
            (b"testing", "5f16f4c7f149ac4f9510d9cf8cf384038ad348b3bcdc01915f95de12df9d1b02"),
            (b"Transfer(address,address,uint256)", "ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"),
        ] {
            assert_eq!(content::hex(&keccak256(data)), hash);
        }
        // Made with the Python version, which was compared with Foundry. Sizes around the block length.
        let all: Vec<u8> = (0..1000).map(|i| (i % 251) as u8).collect();
        let hashes: Vec<u8> = [0, 1, 31, 135, 136, 137, 272, 1000].iter().flat_map(|&n| keccak256(&all[..n])).collect();
        assert_eq!(
            content::hex(&keccak256(&hashes)),
            "a8ef571680431fce145287d85601547515fc96e733ab3e46ef75b42e43974a7d"
        );
        let eth = "93cdeb708b7545dc668eb9280176169d1c33cfd8ed6f04690a0bcc88a93fc4ae";
        assert_eq!(content::hex(&namehash("eth")), eth);
    }

    /// What the Universal Resolver returns for a record with these bytes.
    pub fn response(payload: &[u8]) -> String {
        let inner = [&number(WORD)[..], &packed(payload)].concat();
        format!("0x{}", content::hex(&[&number(2 * WORD)[..], &number(123), &packed(&inner)].concat()))
    }

    #[test]
    fn requests_and_responses() {
        let asked = RefCell::new(Value::Null);
        let read = |answer: String| {
            text("example.eth", &|params| {
                asked.replace(params);
                Ok(answer.clone())
            })
        };
        let set = |answer: String| match read(answer) {
            Ok(Said::Text(text)) => text,
            other => panic!("{other:?}"),
        };
        let payload = format!("ipfs://{}", "b".repeat(59));
        let whole = response(payload.as_bytes());
        assert_eq!(set(whole.clone()), payload);
        assert_eq!(set(response(b"")), "");
        // Made with Foundry: cast calldata "text(bytes32,string)" $(cast namehash example.eth) eth.ethotype gives the
        // inner call, and cast calldata "resolve(bytes,bytes)" 0x076578616d706c650365746800 $INNER all of it.
        let data = concat!(
            "0x9061b923",
            "0000000000000000000000000000000000000000000000000000000000000040",
            "0000000000000000000000000000000000000000000000000000000000000080",
            "000000000000000000000000000000000000000000000000000000000000000d",
            "076578616d706c65036574680000000000000000000000000000000000000000",
            "0000000000000000000000000000000000000000000000000000000000000084",
            "59d1d43c3d5d2e21162745e4df4f56471fd7f651f441adaaca25deb70e4738c6",
            "f63d122400000000000000000000000000000000000000000000000000000000",
            "0000004000000000000000000000000000000000000000000000000000000000",
            "0000000c6574682e6574686f7479706500000000000000000000000000000000",
            "0000000000000000000000000000000000000000000000000000000000000000"
        );
        assert_eq!(*asked.borrow(), json!([{"to": UNIVERSAL, "data": data}, "latest"]));
        // What is too long or no text is no record that somebody could take for an empty one.
        assert_eq!(set(response(&[b'b'; LIMIT])).len(), LIMIT);
        for (wrong, reason) in [(&[b'b'; LIMIT + 1][..], "at most 256 are read"), (b"ipfs://\xff", "no valid UTF-8")] {
            assert!(matches!(read(response(wrong)), Ok(Said::Unreadable(why)) if why.ends_with(reason)));
        }
        // Services have their own words for a call that reverts. Every other refusal is no answer about the name.
        let refused = |said: &str| text("example.eth", &|_| Err(invalid!("eth_call failed: {said}")));
        let reverted = refused("execution reverted").unwrap();
        assert!(matches!(&reverted, Said::Unreadable(why) if why.contains("have no resolver on the chain")));
        assert_eq!(refused("VM Exception: Reverted 0x77209fe8").unwrap(), reverted);
        assert_eq!(refused("rate limit").unwrap_err().text, "eth_call failed: rate limit");
        let mut unset = whole.clone();
        unset.replace_range(2 + 64..2 + 128, &"0".repeat(64));
        assert_eq!(set(unset), "");
        for bad in [
            "",
            "0x",
            "0",
            "0x0",
            &whole[2..],
            &whole[..200],
            &whole[..whole.len() - 64],
            &format!("0x{}", "ff".repeat(64)),
        ] {
            assert_eq!(read(bad.into()).unwrap_err().text, "Invalid ENS response", "{bad}");
        }
        // Offsets and sizes near the largest numbers must not overflow.
        for word in 0..5 {
            for digits in ["f".repeat(64), format!("{:0>64}", "f".repeat(16)), format!("{:0>64}", "f".repeat(15) + "0")]
            {
                let mut bad = whole.clone();
                bad.replace_range(2 + 64 * word..2 + 64 * (word + 1), &digits);
                assert_eq!(read(bad).is_ok(), word == 1);
            }
        }
    }
}
