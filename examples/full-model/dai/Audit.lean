import lib.Audit
import dai.Lifted
import dai.QuietTransfer

/-!
What the theorems about DAI rest on. See `lib/Audit.lean` for what the walk reports and when
it fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_prefix_spine` names `node_prefix_spine` only inside its proof.
#audit Dai.cert_check Dai.lifted Dai.lifted_prefix through Blanc.Lift.node_prefix_spine

-- The theorem. `Quiet.quiet_of_spine` names `lift_prefix_spine` only inside its proof.
#audit Dai.quiet_transfer through Blanc.Lift.node_prefix_spine

#imports dai.QuietTransfer
