//! Every limit of the formats and of a check. The numbers are in lean/EthotypeLimits.lean, which the checker imports and
//! which this file reads when the program is built. docs/format.md has them as a table.

/// The value of `def name := value` in that file. A name that it lacks is an error of the compiler.
const fn limit(name: &str) -> u64 {
    let (text, name) = (include_bytes!("../lean/EthotypeLimits.lean"), name.as_bytes());
    let (before, after) = (b"\ndef ", b" := ");
    let mut start = 0;
    while start + before.len() + name.len() + after.len() < text.len() {
        let mut at = start;
        if same(text, at, before) && same(text, at + before.len(), name) {
            at += before.len() + name.len();
            if same(text, at, after) {
                at += after.len();
                let mut value = 0;
                while text[at].is_ascii_digit() {
                    value = 10 * value + (text[at] - b'0') as u64;
                    at += 1;
                }
                assert!(text[at] == b'\n', "a limit is a number and nothing else");
                return value;
            }
        }
        start += 1;
    }
    panic!("no such limit")
}

const fn same(text: &[u8], at: usize, part: &[u8]) -> bool {
    let mut i = 0;
    while i < part.len() {
        if at + i >= text.len() || text[at + i] != part[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Bytes of a published block.
pub const BLOCK: usize = limit("block") as usize;
/// Parts of a model or a library, and its text, all parts together.
pub const PARTS: usize = limit("parts") as usize;
pub const TEXT: usize = limit("text") as usize;
/// The same for a library that rests on another one.
pub const UPPER_TEXT: usize = limit("upperText") as usize;
/// Text that a part takes before it is compressed, and how often a longer text can add that much.
pub const CUT: usize = limit("cut") as usize;
pub const CUTS: usize = limit("cuts") as usize;
/// Libraries of a proof.
pub const LIBRARIES: usize = limit("libraries") as usize;
/// Entries of an index.
pub const ENTRIES: usize = limit("entries") as usize;
/// Bytes of the table of a rule, of a proof, and of the first line of a proof.
pub const RULE: usize = limit("ruleBytes") as usize;
pub const PROOF: usize = limit("proofBytes") as usize;
pub const HEADER: usize = limit("proofHeader") as usize;
/// Bytes of the names for a rule.
pub const NAMES: usize = limit("namesBytes") as usize;
/// Inputs of a rule, and slots in one `code:` path.
pub const INPUTS: usize = limit("inputs") as usize;
pub const SLOTS: usize = limit("slots") as usize;
/// Bytes of a contract.
pub const CONTRACT: usize = limit("contract") as usize;
/// Premises of a proof, proofs of a check, and rows of values that it answers.
pub const PREMISES: usize = limit("premises") as usize;
pub const NODES: usize = limit("nodes") as usize;
pub const ROWS: usize = limit("rows") as usize;
/// The depth of a term.
pub const DEPTH: usize = limit("depth") as usize;
/// Steps of the kernel: for a rule, a statement and a proof, for a row of values, for a model, for the library on it
/// and for a library on another one.
pub const STEPS: u64 = limit("steps");
pub const ROW_STEPS: u64 = limit("rowSteps");
pub const MODEL_STEPS: u64 = limit("modelSteps");
pub const LIBRARY_STEPS: u64 = limit("librarySteps");
pub const UPPER_STEPS: u64 = limit("upperSteps");
/// What the process of a check may use, without and with libraries: seconds of processor time and megabytes.
pub const SECONDS: u64 = limit("seconds");
pub const MEMORY: u64 = limit("memory");
pub const LIBRARY_SECONDS: u64 = limit("librarySeconds");
pub const LIBRARY_MEMORY: u64 = limit("libraryMemory");
/// Seconds on the clock for a check.
pub const WAIT: u64 = limit("wait");

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_from_lean() {
        assert_eq!((limit("block"), limit("steps"), limit("wait")), (1 << 20, 5_000_000, 240));
        assert!(std::panic::catch_unwind(|| limit("bloc")).is_err());
        assert!(std::panic::catch_unwind(|| limit("absent")).is_err());
    }

    /// The table in the specification has every limit once, with its name and its number.
    #[test]
    fn the_specification_has_the_same_numbers() {
        let digits = |text: &str| text.chars().filter(char::is_ascii_digit).collect::<String>();
        let row = |line: &str| -> Option<(String, String)> {
            let mut cells = line.strip_prefix("| `")?.split(" | ");
            Some((cells.next()?.strip_suffix('`')?.into(), digits(cells.next()?)))
        };
        let table: Vec<_> = include_str!("../docs/format.md").lines().filter_map(row).collect();
        let source = include_str!("../lean/EthotypeLimits.lean");
        let defs = source.lines().filter_map(|line| line.strip_prefix("def ")?.split_once(" := "));
        let defs: Vec<_> = defs.map(|(name, value)| (name.to_string(), value.to_string())).collect();
        assert!(defs.len() > 30);
        for def in &defs {
            assert_eq!(table.iter().filter(|(name, _)| *name == def.0).collect::<Vec<_>>(), [def]);
        }
    }
}
