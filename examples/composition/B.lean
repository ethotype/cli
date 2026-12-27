import Guarded
import Ethotype.B

-- SLOAD then CALLER puts the caller on top.
theorem B.guarded : Guarded B.code := by
  intro owner caller balance
  change (if caller = owner then some balance else some 0) =
    some (if caller = owner then balance else 0)
  split <;> rfl
