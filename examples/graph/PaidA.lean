import Guarded
import OwnerPaid
import Ethotype.A

-- Reuse the same Guarded proof for the owner's payment.
theorem A.owner_paid (hp : Guarded A.code) : OwnerPaid A.code := by
  intro owner balance
  have result := hp owner owner balance
  rw [ite_eq_left (rfl : owner = owner)] at result
  exact result
