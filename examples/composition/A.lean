import Guarded
import Ethotype.A

-- CALLER then SLOAD puts the owner on top.
theorem A.guarded : Guarded A.code := by
  intro owner caller balance
  change (if owner = caller then some balance else some 0) =
    some (if caller = owner then balance else 0)
  by_cases same : owner = caller
  · simp [same]
  · simp [same, Ne.symm same]
