import Exit

-- The owner can switch implementations within 48 hours.
def RightToExit (code : ByteArray) : Prop :=
  Exit.Policy code (BitVec.ofNat 256 172800)
