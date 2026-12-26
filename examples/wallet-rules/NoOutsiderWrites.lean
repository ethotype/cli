import Exit

-- An outsider's call must leave the entire modeled state unchanged.
def NoOutsiderWrites (code : ByteArray) : Prop :=
  ∀ s c, c.sender ≠ s.owner → Exit.run code s c = some s
