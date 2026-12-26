/- Reads runtime bytecode the way an Ethereum client does, one instruction after another. -/
namespace Opcodes

/-- PUSH1 to PUSH32 carry 1 to 32 bytes of data. An Ethereum client never runs that data. -/
def length (opcode : Nat) : Nat :=
  if 0x60 ≤ opcode ∧ opcode ≤ 0x7f then opcode - 0x5e else 1

/-- The opcodes in these bytes. The first `skip` bytes are still data of the instruction before them. -/
def sweep : (bytes : List UInt8) → (skip : Nat) → List Nat
  | [], _ => []
  | byte :: rest, 0 => byte.toNat :: sweep rest (length byte.toNat - 1)
  | _ :: rest, skip + 1 => sweep rest skip

/-- The opcodes of all instructions of a contract. A jump can only lead to one of them. -/
def instructions (code : ByteArray) : List Nat := sweep code.data.toList 0

end Opcodes
