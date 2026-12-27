import Guarded
import OutsiderSafe
import Ethotype.A

-- Derive the outsider guarantee from the existing Guarded proof.
theorem A.outsider_safe (hp : Guarded A.code) : OutsiderSafe A.code := by
  intro owner caller balance outside
  have result := hp owner caller balance
  rw [ite_eq_right outside] at result
  exact result
