import lib.Audit
import weth9.Lifted
import weth9.QuietTransfer

/-!
What the theorems about WETH9 rest on. See `lib/Audit.lean` for what the walk reports and
when it fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_prefix_spine` names `node_prefix_spine` only inside its proof.
#audit Weth9.cert_check Weth9.lifted Weth9.lifted_prefix through Blanc.Lift.node_prefix_spine

-- The theorem. `Quiet.quiet_of_spine` names `lift_prefix_spine` only inside its proof.
#audit Weth9.quiet_transfer through Blanc.Lift.node_prefix_spine

-- The rule: what its statement refers to, and what its module imports.
#audit QuietTransfer
#imports rules.QuietTransfer

#imports weth9.QuietTransfer
