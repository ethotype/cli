import kit.Audit
import dai.ExactTransfer

/-!
What the theorems about DAI and exact-transfer rest on. See `kit/Audit.lean` for what the walk
reports and when it fails.
-/

-- The theorem. `Dai.from_start` names `lift_prefix_spine` only inside its proof.
#audit Dai.exact_transfer through Blanc.Lift.node_prefix_spine

-- The two theorems about DAI together.
#audit Dai.quiet_transfer Dai.exact_transfer through Blanc.Lift.node_prefix_spine

#imports dai.ExactTransfer
