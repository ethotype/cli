//! DAG-CBOR, the binary form of blocks that link others. A value has one encoding and only that one is read. So a block
//! that is read and written again has the same bytes, also where it says something that this version does not know.
use crate::{
    error::{Error, Result},
    invalid, need,
};
use std::collections::BTreeMap;

/// How deep a value can be. The whole block is at level 0, and what a list or a map holds is one level below it.
pub const DEPTH: usize = 16;

/// The kind of a value in the first three bits of its encoding.
const UNSIGNED: u8 = 0;
const NEGATIVE: u8 = 1;
const BYTES: u8 = 2;
const TEXT: u8 = 3;
const LIST: u8 = 4;
const MAP: u8 = 5;
const TAG: u8 = 6;
const SIMPLE: u8 = 7;
/// The only tag that DAG-CBOR knows.
const LINK: u64 = 42;
/// The first byte of a number with a fraction. It always takes eight more.
const FLOAT: u8 = SIMPLE << 5 | 27;

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    /// From -2^64 to 2^64-1.
    Integer(i128),
    /// Neither infinite nor NaN.
    Float(f64),
    Bytes(Vec<u8>),
    Text(String),
    List(Vec<Value>),
    Map(BTreeMap<String, Value>),
    /// The bytes of a CID with any codec and any hash.
    Link(Vec<u8>),
}

fn wrong(why: &str) -> Error {
    invalid!("Expected canonical DAG-CBOR. {why}")
}

fn too_deep() -> Error {
    wrong(&format!("Its values are more than {DEPTH} levels deep"))
}

/// The one encoding of this value.
pub fn encode(value: &Value) -> Result<Vec<u8>> {
    let mut out = vec![];
    write(value, 0, &mut out)?;
    Ok(out)
}

/// The start of a value: its kind and a number in as few bytes as possible.
fn head(kind: u8, number: u64, out: &mut Vec<u8>) {
    let bytes = number.to_be_bytes();
    let (code, used) = match number {
        ..24 => (number as u8, 0),
        24..0x100 => (24, 1),
        0x100..0x1_0000 => (25, 2),
        0x1_0000..0x1_0000_0000 => (26, 4),
        _ => (27, 8),
    };
    out.push(kind << 5 | code);
    out.extend(&bytes[8 - used..]);
}

fn string(kind: u8, data: &[u8], out: &mut Vec<u8>) {
    head(kind, data.len() as u64, out);
    out.extend(data);
}

fn write(value: &Value, level: usize, out: &mut Vec<u8>) -> Result {
    if level > DEPTH {
        return Err(too_deep());
    }
    match value {
        Value::Null => out.push(0xf6),
        Value::Bool(value) => out.push(0xf4 + u8::from(*value)),
        Value::Integer(value) => {
            // The number that is written for a negative one counts from -1 downwards.
            let (kind, number) = if *value < 0 { (NEGATIVE, -1 - value) } else { (UNSIGNED, *value) };
            let number = u64::try_from(number).map_err(|_| wrong("An integer needs more than 64 bits"))?;
            head(kind, number, out);
        }
        Value::Float(value) => {
            need!(value.is_finite(), "{}", wrong("A number is infinite or undefined"));
            out.push(FLOAT);
            out.extend(value.to_be_bytes());
        }
        Value::Bytes(data) => string(BYTES, data, out),
        Value::Text(text) => string(TEXT, text.as_bytes(), out),
        Value::List(values) => {
            head(LIST, values.len() as u64, out);
            values.iter().try_for_each(|value| write(value, level + 1, out))?;
        }
        Value::Map(entries) => {
            head(MAP, entries.len() as u64, out);
            // The map has its keys in the order of their bytes, and this keeps that order among those of one length.
            let mut entries: Vec<_> = entries.iter().collect();
            entries.sort_by_key(|(key, _)| key.len());
            for (key, value) in entries {
                string(TEXT, key.as_bytes(), out);
                write(value, level + 1, out)?;
            }
        }
        Value::Link(cid) => {
            need!(is_cid(cid), "{}", wrong("A link is no CID"));
            head(TAG, LINK, out);
            string(BYTES, &[&[0], &cid[..]].concat(), out);
        }
    }
    Ok(())
}

/// Read a block that is one value and nothing else.
pub fn decode(raw: &[u8]) -> Result<Value> {
    let mut reader = Reader(raw);
    let value = reader.value(0)?;
    need!(reader.0.is_empty(), "{}", wrong("Something follows after its end"));
    Ok(value)
}

/// The rest of a block. A length or a count in it is only what the block says, so no memory is set aside for one before
/// the bytes are there.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, count: u64) -> Result<&'a [u8]> {
        let parts = usize::try_from(count).ok().and_then(|count| self.0.split_at_checked(count));
        let (part, rest) = parts.ok_or_else(|| wrong("It ends too early"))?;
        self.0 = rest;
        Ok(part)
    }

    /// The kind of the next value and the number after it.
    fn head(&mut self) -> Result<(u8, u64)> {
        let first = self.take(1)?[0];
        let (kind, code) = (first >> 5, first & 31);
        let (size, least) = match code {
            ..24 => return Ok((kind, code.into())),
            24 => (1, 24),
            25 => (2, 1 << 8),
            26 => (4, 1 << 16),
            27 => (8, 1 << 32),
            _ => return Err(wrong("A value does not say how long it is")),
        };
        let number = self.take(size)?.iter().fold(0, |number, byte| number << 8 | u64::from(*byte));
        need!(number >= least, "{}", wrong("A number or a length takes more bytes than it needs"));
        Ok((kind, number))
    }

    fn text(&mut self, length: u64) -> Result<&'a str> {
        std::str::from_utf8(self.take(length)?).map_err(|_| wrong("A text is no UTF-8"))
    }

    fn value(&mut self, level: usize) -> Result<Value> {
        if level > DEPTH {
            return Err(too_deep());
        }
        if self.0.first() == Some(&FLOAT) {
            return self.float();
        }
        let (kind, number) = self.head()?;
        Ok(match kind {
            UNSIGNED => Value::Integer(number.into()),
            NEGATIVE => Value::Integer(-1 - i128::from(number)),
            BYTES => Value::Bytes(self.take(number)?.into()),
            TEXT => Value::Text(self.text(number)?.into()),
            LIST => {
                let mut values = vec![];
                for _ in 0..number {
                    values.push(self.value(level + 1)?);
                }
                Value::List(values)
            }
            MAP => Value::Map(self.entries(number, level)?),
            TAG => self.link(number)?,
            _ => match number {
                20 => Value::Bool(false),
                21 => Value::Bool(true),
                22 => Value::Null,
                _ => return Err(wrong("It has a kind of value that DAG-CBOR lacks")),
            },
        })
    }

    fn float(&mut self) -> Result<Value> {
        let bytes = self.take(9)?.last_chunk().expect("nine bytes have eight");
        let value = f64::from_be_bytes(*bytes);
        need!(value.is_finite(), "{}", wrong("A number is infinite or undefined"));
        Ok(Value::Float(value))
    }

    fn entries(&mut self, count: u64, level: usize) -> Result<BTreeMap<String, Value>> {
        let (mut entries, mut before) = (BTreeMap::new(), None);
        for _ in 0..count {
            let (kind, length) = self.head()?;
            need!(kind == TEXT, "{}", wrong("A key is no text"));
            let key = self.text(length)?;
            // This also refuses the same key twice.
            let place = Some((key.len(), key));
            need!(before < place, "{}", wrong("Its keys are not in order"));
            before = place;
            entries.insert(key.into(), self.value(level + 1)?);
        }
        Ok(entries)
    }

    fn link(&mut self, tag: u64) -> Result<Value> {
        need!(tag == LINK, "{}", wrong("It has a tag that is no link"));
        let (kind, length) = self.head()?;
        let data = if kind == BYTES { self.take(length)? } else { &[] };
        let cid = data.strip_prefix(&[0]).filter(|cid| is_cid(cid));
        Ok(Value::Link(cid.ok_or_else(|| wrong("A link is no CID"))?.into()))
    }
}

/// A CID of version 1 has the version, a codec, a hash function and the length of the hash before the hash. One of
/// version 0 is a SHA-256 with only the last two of these.
fn is_cid(data: &[u8]) -> bool {
    let mut rest = data;
    let mut number = || varint(&mut rest);
    match number() {
        Some(1) => {
            let length = number().and_then(|_| number()).and_then(|_| number());
            length == Some(rest.len() as u64)
        }
        _ => data.len() == 34 && data.starts_with(&[0x12, 0x20]),
    }
}

/// A number with seven bits in each byte, the lowest first. All bytes but the last one have the highest bit.
fn varint(rest: &mut &[u8]) -> Option<u64> {
    let mut number = 0;
    for place in 0..9 {
        let (byte, after) = rest.split_first()?;
        *rest = after;
        number |= u64::from(byte & 0x7f) << (7 * place);
        if *byte < 0x80 {
            // A zero at the end would be a longer spelling of the same number.
            return (*byte > 0 || place == 0).then_some(number);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::content::{Codec, binary, cid, hex, unhex};

    fn bytes(text: &str) -> Vec<u8> {
        unhex(text.replace(' ', "").as_bytes()).unwrap()
    }

    fn map(entries: &[(&str, Value)]) -> Value {
        Value::Map(entries.iter().map(|(key, value)| (key.to_string(), value.clone())).collect())
    }

    /// A value in so many lists.
    fn nested(lists: usize, value: Value) -> Value {
        (0..lists).fold(value, |value, _| Value::List(vec![value]))
    }

    #[test]
    fn every_kind_of_value_has_one_encoding() {
        let link = binary(&cid(b"x", Codec::Raw)).unwrap();
        let text = |text: &str| Value::Text(text.into());
        for (value, expected) in [
            (Value::Null, "f6".to_string()),
            (Value::Bool(false), "f4".into()),
            (Value::Bool(true), "f5".into()),
            (Value::Float(1.5), "fb3ff8000000000000".into()),
            // Also a whole number stays what it was, and so does the sign of zero.
            (Value::Float(1.0), "fb3ff0000000000000".into()),
            (Value::Float(-0.0), "fb8000000000000000".into()),
            (Value::Float(f64::MAX), "fb7fefffffffffffff".into()),
            (Value::Float(f64::from_bits(1)), "fb0000000000000001".into()),
            (Value::Bytes(vec![]), "40".into()),
            (Value::Bytes(vec![0, 255]), "4200ff".into()),
            (text(""), "60".into()),
            (text("ü水𐅑"), "69c3bce6b0b4f0908591".into()),
            (Value::List(vec![]), "80".into()),
            (Value::List(vec![Value::Null, Value::List(vec![text("a")])]), "82f6816161".into()),
            (map(&[]), "a0".into()),
            // A short key comes before a long one.
            (map(&[("aa", Value::Null), ("b", Value::Null), ("", Value::Null)]), "a360f66162f6626161f6".into()),
            (Value::Link(link.clone()), format!("d82a582500{}", hex(&link))),
        ] {
            let raw = encode(&value).unwrap();
            assert_eq!(hex(&raw), expected, "{value:?}");
            let read = decode(&raw).unwrap();
            assert_eq!(read, value);
            assert_eq!(encode(&read).unwrap(), raw);
        }
    }

    #[test]
    fn numbers_and_lengths_take_as_few_bytes_as_possible() {
        for (number, expected) in [
            (0, "00"),
            (23, "17"),
            (24, "1818"),
            (255, "18ff"),
            (256, "190100"),
            (65535, "19ffff"),
            (65536, "1a00010000"),
            ((1 << 32) - 1, "1affffffff"),
            (1 << 32, "1b0000000100000000"),
            ((1 << 64) - 1, "1bffffffffffffffff"),
            (-1, "20"),
            (-24, "37"),
            (-25, "3818"),
            (-256, "38ff"),
            (-257, "390100"),
            (-65536, "39ffff"),
            (-65537, "3a00010000"),
            (-(1 << 32), "3affffffff"),
            (-(1 << 32) - 1, "3b0000000100000000"),
            (-(1 << 64), "3bffffffffffffffff"),
        ] {
            assert_eq!(hex(&encode(&Value::Integer(number)).unwrap()), expected);
            assert_eq!(decode(&bytes(expected)).unwrap(), Value::Integer(number));
        }
        for number in [1 << 64, -(1 << 64) - 1, i128::MAX, i128::MIN] {
            assert!(encode(&Value::Integer(number)).unwrap_err().text.contains("more than 64 bits"));
        }
        for length in [0, 23, 24, 255, 256, 65535, 65536] {
            let keys = (0..length).map(|key| (format!("{key}"), Value::Null)).collect();
            for value in [
                Value::Bytes(vec![7; length]),
                Value::Text("x".repeat(length)),
                Value::List(vec![Value::Null; length]),
                Value::Map(keys),
            ] {
                assert!(decode(&encode(&value).unwrap()).unwrap() == value, "{length}");
            }
        }
    }

    #[test]
    fn nothing_else_is_read() {
        let link = hex(&binary(&cid(b"x", Codec::Raw)).unwrap());
        for (bad, why) in [
            ("", "ends too early"),
            ("18", "ends too early"),
            ("1901", "ends too early"),
            ("fb3ff80000000000", "ends too early"),
            ("41", "ends too early"),
            ("6261", "ends too early"),
            ("81", "ends too early"),
            ("a1", "ends too early"),
            ("a16161", "ends too early"),
            ("d82a", "ends too early"),
            ("0000", "follows after its end"),
            ("8000", "follows after its end"),
            // Longer than necessary, for each length of a number and each kind of value.
            ("1817", "more bytes than it needs"),
            ("1900ff", "more bytes than it needs"),
            ("1a0000ffff", "more bytes than it needs"),
            ("1b00000000ffffffff", "more bytes than it needs"),
            ("3800", "more bytes than it needs"),
            ("5800", "more bytes than it needs"),
            ("7800", "more bytes than it needs"),
            ("9800", "more bytes than it needs"),
            ("b800", "more bytes than it needs"),
            ("a1780161f6", "more bytes than it needs"),
            ("d9002a40", "more bytes than it needs"),
            ("f814", "more bytes than it needs"),
            // Without a length, and with the codes that nothing uses.
            ("5f4100ff", "how long it is"),
            ("7f6161ff", "how long it is"),
            ("9fff", "how long it is"),
            ("bfff", "how long it is"),
            ("ff", "how long it is"),
            ("1c", "how long it is"),
            ("1f", "how long it is"),
            // Simple values other than the three, and shorter fractions.
            ("f7", "that DAG-CBOR lacks"),
            ("e0", "that DAG-CBOR lacks"),
            ("f3", "that DAG-CBOR lacks"),
            ("f8ff", "that DAG-CBOR lacks"),
            ("f93e00", "that DAG-CBOR lacks"),
            ("fa3fc00000", "that DAG-CBOR lacks"),
            ("fb7ff0000000000000", "infinite or undefined"),
            ("fbfff0000000000000", "infinite or undefined"),
            ("fb7ff8000000000000", "infinite or undefined"),
            ("61ff", "no UTF-8"),
            ("63eda080", "no UTF-8"),
            ("62c080", "no UTF-8"),
            ("a161fff6", "no UTF-8"),
            ("a100f6", "key is no text"),
            ("a14161f6", "key is no text"),
            // The same key twice, and keys in the order of their bytes alone.
            ("a26161f66161f6", "not in order"),
            ("a26162f66161f6", "not in order"),
            ("a2626161f66162f6", "not in order"),
            ("c000", "a tag that is no link"),
            ("d82b40", "a tag that is no link"),
            ("d82a00", "link is no CID"),
            ("d82a40", "link is no CID"),
            ("d82a6100", "link is no CID"),
            (&*format!("d82a5824{link}"), "link is no CID"),
            (&*format!("d82a582501{link}"), "link is no CID"),
            (&*format!("d82a582400{}", &link[..70]), "link is no CID"),
            (&*format!("d82a58260000{link}"), "link is no CID"),
        ] {
            let text = decode(&bytes(bad)).unwrap_err().text;
            assert!(text.starts_with("Expected canonical DAG-CBOR. ") && text.contains(why), "{bad} {text}");
        }
        for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert!(encode(&Value::Float(value)).unwrap_err().text.contains("infinite or undefined"));
        }
        assert!(encode(&Value::Link(vec![0; 36])).unwrap_err().text.contains("link is no CID"));
    }

    #[test]
    fn a_link_can_have_any_codec_and_any_hash() {
        let sha512 = [&[1, 0x71, 0x13, 0x40][..], &[7; 64]].concat();
        for good in [
            [&[1, 0x70, 0x12, 0x20][..], &[7; 32]].concat(),
            sha512.clone(),
            // A codec and a hash function whose numbers take two bytes: dag-json and blake2b-256.
            [&[1, 0xa9, 0x02, 0xa0, 0xe4, 0x02, 0x20][..], &[7; 32]].concat(),
            // The content itself in place of a hash, also none.
            vec![1, 0x55, 0, 2, 7, 7],
            vec![1, 0x55, 0, 0],
            // Version 0.
            [&[0x12, 0x20][..], &[7; 32]].concat(),
        ] {
            let raw = encode(&Value::Link(good.clone())).unwrap();
            assert_eq!(decode(&raw).unwrap(), Value::Link(good));
        }
        for bad in [
            vec![],
            vec![1],
            vec![1, 0x55],
            vec![1, 0x55, 0],
            sha512[..67].to_vec(),
            [&sha512[..], &[7]].concat(),
            [&[2], &sha512[1..]].concat(),
            [&[0x12, 0x20][..], &[7; 31]].concat(),
            [&[0x12, 0x20][..], &[7; 33]].concat(),
            // The number of the codec is longer than necessary, or longer than any.
            vec![1, 0xd5, 0, 0, 0],
            [&[1][..], &[0xff; 9], &[1, 0, 0]].concat(),
        ] {
            assert!(encode(&Value::Link(bad.clone())).is_err(), "{}", hex(&bad));
            let raw = [&[0xd8, 0x2a, 0x58, bad.len() as u8 + 1, 0], &bad[..]].concat();
            assert!(decode(&raw).is_err(), "{}", hex(&bad));
        }
    }

    #[test]
    fn values_are_at_most_sixteen_levels_deep() {
        let link = Value::Link(binary(&cid(b"x", Codec::Dag)).unwrap());
        // A link and an empty list are one value each, wherever they are.
        for inner in [Value::Null, Value::List(vec![]), map(&[]), link] {
            let most = nested(DEPTH, inner.clone());
            let raw = encode(&most).unwrap();
            assert_eq!(decode(&raw).unwrap(), most);
            let over = [&[0x81], &raw[..]].concat();
            let text = "Expected canonical DAG-CBOR. Its values are more than 16 levels deep";
            assert_eq!(decode(&over).unwrap_err().text, text);
            assert_eq!(encode(&nested(DEPTH + 1, inner)).unwrap_err().text, text);
        }
        assert!(encode(&nested(DEPTH - 1, map(&[("a", Value::Null)]))).is_ok());
        assert!(encode(&nested(DEPTH, map(&[("a", Value::Null)]))).is_err());
        // The reader stops there, however much follows.
        assert!(decode(&[0x81; 1 << 20]).unwrap_err().text.contains("levels deep"));
        assert!(decode(&b"\xa1\x60".repeat(1 << 19)).unwrap_err().text.contains("levels deep"));
    }

    #[test]
    fn a_length_is_no_reason_to_set_memory_aside() {
        // Each of these says that almost 2^64 bytes or values follow.
        for kind in ["5b", "7b", "9b", "bb"] {
            for rest in ["", "00", "6161f6"] {
                assert!(decode(&bytes(&format!("{kind}ffffffffffffffff{rest}"))).is_err());
                assert!(decode(&bytes(&format!("{kind}0000000100000000{rest}"))).is_err());
            }
        }
    }

    #[test]
    fn what_is_read_is_written_with_the_same_bytes() {
        // Every string of one or two bytes, and those that three bytes begin with a head.
        let mut read = 0;
        for number in 0..1u32 << 24 {
            let [_, first, second, third] = number.to_be_bytes();
            let raw = match (first, second) {
                (0, 0) => &[third][..],
                (0, _) => &[second, third],
                (
                    0x18 | 0x38 | 0x41 | 0x42 | 0x58 | 0x61 | 0x62 | 0x78 | 0x81 | 0x82 | 0x98 | 0xa1 | 0xb8 | 0xd8,
                    _,
                ) => &[first, second, third],
                _ => continue,
            };
            if let Ok(value) = decode(raw) {
                assert_eq!(encode(&value).unwrap(), raw);
                read += 1;
            }
        }
        assert!(read > 60_000, "{read}");
    }
}
