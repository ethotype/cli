//! Read runtime bytecode as hex.
use crate::{content, error::Result, invalid, limits, sys};
use std::path::Path;

pub fn read_runtime(path: &Path) -> Result<Vec<u8>> {
    read(path, 1)
}

/// Lean can be asked about a contract without any bytes. A wallet never does that, because such an address is no
/// contract, so only lean-check and lean-export read such a file.
pub fn read_bytes(path: &Path) -> Result<Vec<u8>> {
    read(path, 0)
}

fn read(path: &Path, least: usize) -> Result<Vec<u8>> {
    // Optional 0x and CRLF.
    let raw = sys::read_limited(path, limits::CONTRACT * 2 + 4)?
        .ok_or_else(|| invalid!("{} too large", path.file_name().unwrap_or_default().to_string_lossy()))?;
    parse(raw.trim_ascii(), least)
}

fn parse(text: &[u8], least: usize) -> Result<Vec<u8>> {
    let digits = text.strip_prefix(b"0x").unwrap_or(text);
    content::unhex(digits)
        .filter(|code| (least..=limits::CONTRACT).contains(&code.len()))
        .ok_or_else(|| invalid!("expected {least}–{} bytes of runtime hex", limits::CONTRACT))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtimes() {
        assert_eq!(parse(b"0x00fF", 1).unwrap(), [0, 255]);
        for bad in [&b""[..], b"0x", b"0", b"0x0", b"0X00", b"zz", b"00 00", &[b'0'; 2 * limits::CONTRACT + 2]] {
            assert!(parse(bad, 1).is_err());
        }
        assert_eq!(parse(&[b'0'; 2 * limits::CONTRACT], 1).unwrap().len(), limits::CONTRACT);
        // Lean can be asked about no bytes at all.
        assert_eq!((parse(b"", 0).unwrap(), parse(b"0x", 0).unwrap()), (vec![], vec![]));
        for bad in [&b"0"[..], b"0X", b"zz", &[b'0'; 2 * limits::CONTRACT + 2]] {
            assert!(parse(bad, 0).is_err());
        }
    }
}
