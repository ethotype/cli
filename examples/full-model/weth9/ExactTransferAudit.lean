import lib.Audit
import weth9.ExactTransfer

/-!
What the theorem about WETH9 and exact-transfer rests on, and what its rule refers to. See
`lib/Audit.lean` for what the walk reports and when it fails.
-/

-- The theorem. `Weth9.from_start` names `lift_prefix_spine` only inside its proof.
#audit Weth9.exact_transfer through Blanc.Lift.node_prefix_spine

-- The rule: what its statement refers to.
#audit ExactTransfer
#imports rules.ExactTransfer

#imports weth9.ExactTransfer
