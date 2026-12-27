import OutsiderSafe
import OwnerPaid
import Candidates
import Ethotype.Proxy

def evaluate (owner expected : Nat) : Bool := owner == expected

-- Both candidates need the outsider guarantee. Only the first needs to
-- attempt the full payment to its owner. No candidate bytes are fixed here.
theorem Proxy.candidates (first second : ByteArray)
    (p : OutsiderSafe first) (q : OwnerPaid first) (r : OutsiderSafe second)
    (owner expected : Nat) :
    Candidates Proxy.code first second owner expected ↔
      evaluate owner expected = true := by
  constructor
  · intro h
    exact beq_iff_eq.mpr h.1
  · intro h
    have same : owner = expected := beq_iff_eq.mp h
    subst expected
    exact ⟨rfl, p owner, q owner, r owner⟩
