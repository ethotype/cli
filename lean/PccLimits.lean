/- Every limit of the formats and of a check, for the checker and for the program, which reads the numbers from
   this file when it is built. Nothing else in the source has one of them. docs/format.md has the same table. -/
namespace PCC.Limits

/- Blocks -/
/-- Bytes of a block as it is published. -/
def block := 1048576
/-- Parts of a model or a library. -/
def parts := 16
/-- Text that one part takes before it is compressed. If a text then has too many parts, a part takes twice as
    much, and so on up to `cuts` times. -/
def cut := 1048576
def cuts := 6
/-- Text of a model or a library, all parts together. -/
def text := 100663296
/-- Libraries of a proof, one resting on the other. -/
def libraries := 4
/-- Entries of an index. -/
def entries := 8192

/- Tables -/
def ruleBytes := 262144
def ruleRows := 16384
def proofBytes := 1048576
def proofRows := 65536
def rowBytes := 1300
/-- The first line of a proof with eight premises. -/
def proofHeader := 778
/-- Rows `t` of a rule. -/
def families := 64
/-- A universe level in a row. -/
def level := 8
/-- The number of a field and of the parameters of a type. -/
def field := 255
/-- The number of a bound variable. -/
def bound := 16384

/- Rules and proofs -/
/-- Inputs of a rule, contracts and values together. -/
def inputs := 8
/-- Slots in one `code:` path. -/
def slots := 8
/-- Bytes of a contract. -/
def contract := 24576
def premises := 8
/-- Proofs of one check, which use each other as premises. -/
def nodes := 32
/-- Rows of values that one check evaluates. -/
def rows := 100

/- What the kernel may spend: steps for each rule, statement and proof, for a model and for one library, and the depth
   of a term. A row of values has few, because all rows share the time of one check. -/
def steps := 5000000
def rowSteps := 50000
def modelSteps := 20000000
def librarySteps := 120000000
def depth := 8192

/- What the process of a check may use: seconds of processor time and megabytes, without and with libraries. The
   largest proof so far, about a wallet contract on a model of the EVM, needs 38,621,304 steps for its library,
   48 seconds and 2.7 GB. The seconds on the clock are the same for every check, because a busy machine would
   otherwise turn a proof into UNKNOWN. -/
def seconds := 120
def memory := 4096
def librarySeconds := 150
def libraryMemory := 8192
def wait := 240

end PCC.Limits
