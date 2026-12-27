//! Models and libraries: the Lean definitions behind a rule, and what a proof may use beside them.
//!
//! A model is part of what a rule means, because the CID of the rule covers it. It rests on the modules Init and Std of
//! one Lean and holds what they lack. The model without parts is these two modules and nothing else. A library
//! rests on a model or on another library. A proof names one, and a rule never does.
use crate::{
    content::{Codec, cid, valid},
    error::Result,
    invalid, limits, need, toolchain,
};
use flate2::{Compress, Compression, Decompress, FlushCompress, FlushDecompress, Status};
use std::{
    ops::Deref,
    sync::{Arc, LazyLock},
};

/// The Lean that a model names. Its modules Init and Std are what every model rests on.
pub const LEAN: &str = toolchain::VERSION;

/// The file of a part in a saved copy.
pub fn file(part: usize) -> String {
    format!("part-{part:02}.zlib")
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    pub cid: String,
    /// Exact uncompressed length.
    pub size: usize,
}

/// The text of a model or a library in its parts. The CIDs and sizes follow from the blocks.
#[derive(Debug, Clone, Default)]
pub struct Text {
    parts: Vec<Part>,
    blocks: Vec<Vec<u8>>,
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        self.parts == other.parts
    }
}

impl Eq for Text {}

impl Text {
    /// The text in these compressed blocks. They must end where `layout` ends them, so that nobody can list the same
    /// text in other pieces.
    pub fn new(blocks: Vec<Vec<u8>>) -> Result<Self> {
        need!((1..=limits::PARTS).contains(&blocks.len()), "Expected 1 to {} parts of Lean definitions", limits::PARTS);
        let (mut text, mut parts) = (vec![], vec![]);
        for block in &blocks {
            need!(block.len() <= limits::BLOCK, "Invalid or oversized Lean definitions");
            let part = unpack(block, limits::TEXT - text.len())?;
            parts.push(Part { cid: cid(block, Codec::Raw), size: part.len() });
            text.extend(part);
        }
        let ruled = layout(&text)?.iter().map(|part| part.len()).eq(parts.iter().map(|part| part.size));
        need!(ruled, "These Lean definitions are not cut into their parts where the encoding cuts them");
        Ok(Self { parts, blocks })
    }

    /// Cut a text into its parts and compress them.
    pub fn cut(text: &[u8]) -> Result<Self> {
        let blocks: Vec<_> = layout(text)?.iter().map(|part| deflate(part, 9)).collect();
        let fit = blocks.iter().all(|block| block.len() <= limits::BLOCK);
        need!(fit, "A part of these Lean definitions exceeds 1 MiB after compression");
        Self::new(blocks)
    }

    /// In the order of the text.
    pub fn parts(&self) -> &[Part] {
        &self.parts
    }

    /// The compressed blocks themselves.
    pub fn blocks(&self) -> &[Vec<u8>] {
        &self.blocks
    }

    /// Bytes before they are compressed.
    pub fn size(&self) -> usize {
        self.parts.iter().map(|part| part.size).sum()
    }

    /// What Lean loads.
    pub fn unpack(&self) -> Result<Vec<u8>> {
        self.blocks.iter().map(|block| unpack(block, limits::TEXT)).collect::<Result<Vec<_>>>().map(|all| all.concat())
    }
}

/// Whole lines of at most step bytes in each part. A longer line is a part of its own.
fn split(text: &[u8], step: usize) -> Vec<&[u8]> {
    let (mut parts, mut start, mut end) = (vec![], 0, 0);
    for line in text.split_inclusive(|&c| c == b'\n') {
        if end > start && end - start + line.len() > step {
            parts.push(&text[start..end]);
            start = end;
        }
        end += line.len();
    }
    parts.push(&text[start..end]);
    parts
}

/// The parts of a text before they are compressed. A text is cut with the first step that gives few enough parts. So
/// the text alone says where its parts end, and every reader can check that.
fn layout(text: &[u8]) -> Result<Vec<&[u8]>> {
    let whole = text.ends_with(b"\n") && text.len() <= limits::TEXT;
    need!(whole, "Expected at most {} bytes of Lean definitions in whole lines", limits::TEXT);
    let steps = (1..=limits::CUTS).map(|times| times * limits::CUT);
    let found = steps.map(|step| split(text, step)).find(|parts| parts.len() <= limits::PARTS);
    found.ok_or_else(|| invalid!("These Lean definitions need more than {} parts", limits::PARTS))
}

/// A library: what proofs need and rules do not, such as theorems.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Library {
    /// The CID of what it rests on: a model, or the library below.
    pub base: String,
    pub text: Text,
}

impl Library {
    pub fn new(base: &str, text: Text) -> Result<Self> {
        need!(valid(base, Codec::Dag), "A library rests on a model or a library, which a DAG-CBOR CID names");
        Ok(Self { base: base.into(), text })
    }
}

/// A library of a proof as the checker gets it: under the CID of its list of links.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layer {
    pub cid: String,
    pub library: Arc<Library>,
}

/// The table of a rule, together with the model that its block links.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    data: Vec<u8>,
    model: Arc<Text>,
}

impl Rule {
    pub fn new(data: impl Into<Vec<u8>>, model: Arc<Text>) -> Self {
        Self { data: data.into(), model }
    }

    /// A rule on the model without parts.
    pub fn plain(data: impl Into<Vec<u8>>) -> Self {
        static EMPTY: LazyLock<Arc<Text>> = LazyLock::new(Arc::default);
        Self::new(data, EMPTY.clone())
    }

    pub fn model(&self) -> &Arc<Text> {
        &self.model
    }

    /// Whether a row of the table declares types. A proof about them needs a library that has them too.
    pub fn brings_types(&self) -> bool {
        self.data.split(|&c| c == b'\n').skip(1).any(|row| row.starts_with(b"t "))
    }
}

impl Deref for Rule {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.data
    }
}

/// Exactly one complete zlib stream with 1 to limit bytes.
pub fn inflate(block: &[u8], limit: usize) -> Option<Vec<u8>> {
    let mut stream = Decompress::new(true);
    let mut out = Vec::new();
    let mut chunk = vec![0; 1 << 16];
    loop {
        let (read, written) = (stream.total_in() as usize, stream.total_out() as usize);
        let status = stream.decompress(&block[read..], &mut chunk, FlushDecompress::None).ok()?;
        out.extend(&chunk[..stream.total_out() as usize - written]);
        if out.len() > limit {
            return None;
        }
        match status {
            Status::StreamEnd => return (stream.total_in() as usize == block.len() && !out.is_empty()).then_some(out),
            // No progress means that the input is cut off.
            _ if stream.total_in() as usize == read && stream.total_out() as usize == written => return None,
            _ => {}
        }
    }
}

/// The same bytes as zlib.compress(data, level) in Python. CIDs depend on them.
pub fn deflate(data: &[u8], level: u32) -> Vec<u8> {
    let mut stream = Compress::new(Compression::new(level), true);
    let mut out = Vec::with_capacity(data.len() / 2 + 64);
    loop {
        let read = stream.total_in() as usize;
        let status =
            stream.compress_vec(&data[read..], &mut out, FlushCompress::Finish).expect("deflate accepts every input");
        if status == Status::StreamEnd {
            return out;
        }
        out.reserve(out.capacity().max(64));
    }
}

pub fn unpack(block: &[u8], limit: usize) -> Result<Vec<u8>> {
    inflate(block, limit).ok_or_else(|| invalid!("Invalid or oversized Lean definitions"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_decompression() {
        let data = b"definitions\n".repeat(100);
        let block = deflate(&data, 9);
        assert_eq!(inflate(&block, data.len()).as_deref(), Some(&data[..]));
        assert_eq!(inflate(&block, data.len() - 1), None);
        // 64 MiB of zeros in 64 KiB. Stop at the limit instead of unpacking everything.
        let bomb = deflate(&vec![0; 64 << 20], 9);
        assert!(bomb.len() < 1 << 17 && inflate(&bomb, 1 << 20).is_none());
        // One complete stream and nothing else.
        for bad in [&block[..block.len() - 1], &block[..2], b"", &data, &[&block[..], b"x"].concat(), &block.repeat(2)]
        {
            assert_eq!(inflate(bad, 1 << 20), None);
        }
        assert_eq!(inflate(&deflate(b"", 9), 10), None);
    }

    /// Lines of 1 KiB that zlib makes little smaller, so that a part holds no more than 1 MiB of them.
    fn noise(lines: usize) -> Vec<u8> {
        let mut text = Vec::with_capacity(lines << 10);
        for line in 0..lines {
            for word in 0..32u8 {
                let digest = crate::content::sha256(&[&line.to_le_bytes()[..], &[word]].concat());
                text.extend(digest.iter().map(|byte| b"abcdefghijklmnopqrstuvwxyz234567"[usize::from(byte & 31)]));
            }
            *text.last_mut().unwrap() = b'\n';
        }
        text
    }

    fn cut(text: &[u8]) -> Vec<Vec<u8>> {
        Text::cut(text).unwrap().blocks
    }

    fn error(blocks: &[Vec<u8>]) -> String {
        Text::new(blocks.to_vec()).unwrap_err().text
    }

    #[test]
    fn a_text_in_one_three_and_sixteen_parts() {
        for (lines, parts) in [(1, 1), (1024, 1), (1025, 2), (2500, 3), (16 << 10, 16)] {
            let text = noise(lines);
            let found = Text::cut(&text).unwrap();
            assert_eq!(found.parts().len(), parts, "{lines} lines");
            assert!(found.blocks().iter().all(|block| block.len() <= limits::BLOCK));
            assert_eq!(found.unpack().unwrap(), text);
            assert_eq!(Text::new(found.blocks().to_vec()).unwrap(), found);
        }
        // More text is cut into larger parts, which must still fit into a block each.
        let text = b"definitions\n".repeat((40 << 20) / 12);
        let found = Text::cut(&text).unwrap();
        let sizes: Vec<_> = found.parts().iter().map(|part| part.size).collect();
        assert_eq!((sizes.len(), sizes[0], sizes[13]), (14, 3 << 20, text.len() - 13 * (3 << 20)));
        assert_eq!(found.unpack().unwrap(), text);
        let dense = Text::cut(&noise((16 << 10) + 1)).unwrap_err().text;
        assert!(dense.contains("exceeds 1 MiB after compression"));
        // The model without parts has no text, and no text is cut into none.
        assert_eq!((Text::default().parts().len(), Text::default().unpack().unwrap()), (0, vec![]));
        assert_eq!(**Rule::plain(*b"rule").model(), Text::default());
        assert!(Text::cut(b"").is_err() && Text::new(vec![]).is_err());
    }

    #[test]
    fn too_many_or_too_large_parts() {
        let text = noise((16 << 10) + 1);
        let blocks: Vec<_> = text.chunks(1 << 20).map(|part| deflate(part, 9)).collect();
        assert_eq!(blocks.len(), 17);
        assert_eq!(error(&blocks), "Expected 1 to 16 parts of Lean definitions");
        assert!(Text::new(blocks[..16].to_vec()).is_ok());
        let lines = [&vec![b'x'; 3 << 20][..], b"\n"].concat().repeat(17);
        assert_eq!(Text::cut(&lines).unwrap_err().text, "These Lean definitions need more than 16 parts");
        assert_eq!(cut(&lines[..lines.len() - (3 << 20) - 1]).len(), 16);
        // A part is one block of at most 1 MiB.
        let big = deflate(&text[..2 << 20], 9);
        assert!(big.len() > limits::BLOCK && error(&[big]) == "Invalid or oversized Lean definitions");
        // All parts together unpack to at most 64 MiB.
        let mut line = vec![b'x'; limits::TEXT];
        *line.last_mut().unwrap() = b'\n';
        assert_eq!(cut(&line).len(), 1);
        line.insert(0, b'x');
        assert!(Text::cut(&line).is_err());
        assert_eq!(error(&[deflate(&line, 9)]), "Invalid or oversized Lean definitions");
        let half = deflate(&line[limits::TEXT / 2..], 9);
        assert!(Text::new(vec![half.clone()]).is_ok());
        assert_eq!(error(&[half.clone(), half]), "Invalid or oversized Lean definitions");
    }

    #[test]
    fn a_library_is_a_text_on_a_base() {
        let base = crate::identity::model_cid(&Text::default());
        let text = Text::cut(&noise(2500)).unwrap();
        let library = Library::new(&base, text.clone()).unwrap();
        // Other parts or another base are another library.
        let blocks = text.blocks();
        let swapped = Text::new(vec![blocks[1].clone(), blocks[0].clone(), blocks[2].clone()]).unwrap();
        let other = Library::new(&crate::identity::library_cid(&library), text.clone()).unwrap();
        let keys = [&library, &Library::new(&base, swapped).unwrap(), &other].map(crate::identity::library_cid);
        assert!(keys[0] != keys[1] && keys[0] != keys[2] && keys[1] != keys[2]);
        // It rests on a list of links, which a DAG-CBOR CID names.
        for bad in ["", "other", &text.parts()[0].cid] {
            assert!(Library::new(bad, text.clone()).is_err(), "{bad}");
        }
    }

    #[test]
    fn parts_are_cut_in_one_way() {
        let text = noise(2500);
        let blocks = cut(&text);
        let pieces = |sizes: &[usize]| -> Vec<Vec<u8>> {
            let mut rest = &text[..];
            let cut = sizes.iter().map(|lines| {
                let (part, after) = rest.split_at(lines << 10);
                rest = after;
                deflate(part, 9)
            });
            cut.collect()
        };
        assert_eq!(pieces(&[1024, 1024, 452]), blocks);
        let wrong = "These Lean definitions are not cut into their parts where the encoding cuts them";
        for other in [&[1024, 1023, 453][..], &[1000, 1024, 476], &[1024, 1024, 451, 1], &[1024, 452, 1024]] {
            assert_eq!(error(&pieces(other)), wrong);
        }
        // Text that fits into one part is one part, however small zlib makes two.
        let small = b"definitions\n".repeat(100);
        assert_eq!(error(&[deflate(&small[..600], 9), deflate(&small[600..], 9)]), wrong);
        // Whole parts in another order are cut like a text. It is another one, with another CID.
        let swapped = Text::new(vec![blocks[1].clone(), blocks[0].clone(), blocks[2].clone()]).unwrap();
        assert_ne!(swapped.unpack().unwrap(), text);
        assert_ne!(crate::identity::model_cid(&swapped), crate::identity::model_cid(&Text::new(blocks).unwrap()));
        // A part holds whole lines.
        assert!(error(&[deflate(b"a\nb", 9)]).contains("whole lines"));
        assert_eq!(error(&[deflate(b"a", 9), deflate(b"b\n", 9)]), wrong);
        assert!(Text::cut(b"a\nb").is_err() && Text::new(vec![deflate(b"", 9)]).is_err());
        // A line that no step can take is a part of its own.
        let wide = [&vec![b'x'; 7 << 20][..], b"\nshort\n", &vec![b'y'; 7 << 20], b"\n"].concat();
        let found = cut(&wide);
        assert_eq!(found.len(), 3);
        assert!(Text::new(vec![found[0].clone(), found[2].clone()]).is_ok());
    }
}
