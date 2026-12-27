import Guarded
import OutsiderSafe
import Ethotype.B

-- Derive the outsider guarantee from the existing Guarded proof.
theorem B.outsider_safe (hp : Guarded B.code) : OutsiderSafe B.code := by
  intro owner caller balance outside
  have result := hp owner caller balance
  rw [ite_eq_right outside] at result
  exact result
