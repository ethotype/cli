import OwnerCheck
import Ethotype.ImmediateExit

def evaluate (owner expected : Nat) : Bool := owner == expected

-- The developer proves the size bound once for these exact runtime bytes.
-- The same proof covers every pair of values the wallet might later supply.
theorem ImmediateExit.owner_check (owner expected : Nat) :
    OwnerCheck ImmediateExit.code owner expected ↔ evaluate owner expected = true := by
  change ImmediateExit.code.size < 512 ∧ owner = expected ↔ (owner == expected) = true
  have small : ImmediateExit.code.size < 512 := by decide +kernel
  simp [small]
