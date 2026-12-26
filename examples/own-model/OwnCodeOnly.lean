import Opcodes

-- DELEGATECALL (f4) and CALLCODE (f2) let another contract's code use this
-- contract's storage and balance. Code that starts with ef belongs to an
-- account that hands every call to another contract (EIP-7702).
def OwnCodeOnly (code : ByteArray) : Prop :=
  (Opcodes.instructions code).head? ≠ some 0xef ∧
  0xf4 ∉ Opcodes.instructions code ∧ 0xf2 ∉ Opcodes.instructions code
