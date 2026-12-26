import irm.Check
import Blanc.Lift.Sound
import Blanc.Lift.SpinePrefixRun

/-!
# AdaptiveCurveIrm has a lifting certificate

`irm/irm.hex` holds the runtime code of Morpho's AdaptiveCurveIrm at
`0x870aC11D48B15DB9a138Cf899d20F13F79Ba00BC` on Ethereum mainnet: 2,717 bytes with SHA-256
`bf55155ac66f5485cbebe3a3739b3928aef70955256a22fed95802541e72d7ea`.

The instruction at `0x0636` is SAR, `0x1d`: the last shift of `wExp`, on the path for a
negative argument. Blanc of November 2026 had no stack transfer for SAR, so its checker
accepted no tree that holds it, and these bytes had no certificate. Blanc at the revision in
use has the case. Its lifter writes a certificate of 50 entries and 1,825 nodes, and Lean's
kernel accepts it in `Blanc.Lift.PccIrm.cert_check`.

No rule is proved for the contract here. The two theorems below are what Blanc's soundness
theorems give for the bytes.
-/

open Jaune Blanc.Lift

namespace Irm

/-- The lifted program: 50 entries, as the lifter wrote them. -/
abbrev cert : Cert := PccIrm.cert

/-- The kernel's verdict on the certificate, stated for the bytes of `irm/Code.lean`. -/
theorem cert_check : Cert.check code cert = true := PccIrm.cert_check

/-- Every execution from pc 0 that ends with STOP, RETURN, SELFDESTRUCT or REVERT is a run of
the lifted program. -/
theorem lifted {start : Frame.Running} {exit : Frame.Exit} (image : start.context.code = code)
    (pc : start.pc = 0) (stops : Stops exit) (run : Frame.Run start (.exit (.ok exit))) :
    SProg.RunSpine cert ⟨start, .ok exit, run⟩ :=
  lift_sound_spine cert_check ProgMessageLaw.of_all image pc stops run

/-- The form for an execution with any outcome, an exceptional halt included. -/
theorem lifted_prefix {start : Frame.Running} {out : Except Fault Frame.Exit}
    (image : start.context.code = code) (pc : start.pc = 0)
    (run : Frame.Run start (.exit out)) : SProg.RunPrefix cert ⟨start, out, run⟩ :=
  lift_prefix_spine cert_check image pc run

#print axioms cert_check
#print axioms lifted
#print axioms lifted_prefix

end Irm
