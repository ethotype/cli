import RightToExit
import Ethotype.FarWrite

open Exit
set_option maxRecDepth 8192

/-- After the switch it writes to the last address of memory. No call can pay for that, so the switch never happens.
    The model says nothing about such an address, and the rule demands an answer. -/
theorem FarWrite.exit : ¬ RightToExit FarWrite.code := by
  intro ⟨can, _⟩
  have ⟨_, ran, _⟩ := can ⟨7, 0, 0, 0, 0⟩ 0 1 (by unfold Time; decide) (by unfold Address; decide) (by decide) (by decide)
  have none : run FarWrite.code ⟨7, 0, 0, 0, 0⟩ (request 7 1 0) = none := by rfl
  exact absurd (none.symm.trans ran) (by simp)
