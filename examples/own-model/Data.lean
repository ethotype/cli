import OwnCodeOnly
import Ethotype.Data

-- PUSH1 f4, STOP. Here f4 is data, and Lean computes the list of instructions.
theorem Data.own_code_only : OwnCodeOnly Data.code := by
  unfold OwnCodeOnly
  decide +kernel
