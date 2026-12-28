import RightToExit
import Ethotype.LateStart

open Exit
set_option maxRecDepth 8192

/-- It refuses every call before the time in slot 3, which its deployer sets. -/
theorem LateStart.exit : ¬ RightToExit LateStart.code := by
  intro ⟨can, _⟩
  let start : State := ⟨7, 0, 0, BitVec.allOnes 256, 0⟩
  have stay : run LateStart.code start (request 7 1 0) = some start := by rfl
  have still : run LateStart.code start (request 7 1 172800) = some start := by rfl
  have ⟨mid, ran, ends⟩ := can start 0 1 (by unfold Time; decide) (by unfold Address; decide) (by decide) (by decide)
  cases Option.some.inj (stay.symm.trans ran)
  have never : ¬ finished start 7 1 := by unfold finished; decide
  rcases ends with done | later
  · exact never done
  have ⟨last, again, done⟩ := later [] 172800 (by unfold Time; decide) (by simp) (by decide)
  cases Option.some.inj (still.symm.trans again)
  exact never done
