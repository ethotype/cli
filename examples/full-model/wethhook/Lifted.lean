import wethhook.Check
import Blanc.Lift.Sound
import Blanc.Lift.SpinePrefixRun

/-!
Lean's kernel accepted the certificate in `Blanc.Lift.PccWethhook.cert_check`. Blanc's soundness
theorems turn that into facts about every execution of the 6,257 bytes `Wethhook.code`. The
certificate is untrusted data: nothing below holds unless `Cert.check Wethhook.code cert = true`.
-/

open Jaune Blanc.Lift

namespace Wethhook

/-- The lifted program: 54 entries, as the lifter wrote them. -/
abbrev cert : Cert := PccWethhook.cert

/-- The kernel's verdict on the certificate, stated for the bytes of `wethhook/Code.lean`. -/
theorem cert_check : Cert.check code cert = true := PccWethhook.cert_check

/-- Every execution from pc 0 that ends with STOP, RETURN, SELFDESTRUCT or REVERT is a run of
the lifted program: each step of the frame's own chain is a step of a tree of the
certificate, from the first tree on. This holds on every fork. -/
theorem lifted {start : Frame.Running} {exit : Frame.Exit} (image : start.context.code = code)
    (pc : start.pc = 0) (stops : Stops exit) (run : Frame.Run start (.exit (.ok exit))) :
    SProg.RunSpine cert ⟨start, .ok exit, run⟩ :=
  lift_sound_spine cert_check ProgMessageLaw.of_all image pc stops run

/-- The form for an execution with any outcome, an exceptional halt included. The frame's own
chain is a walk through the trees of the certificate up to the step where the frame
stopped. -/
theorem lifted_prefix {start : Frame.Running} {out : Except Fault Frame.Exit}
    (image : start.context.code = code) (pc : start.pc = 0)
    (run : Frame.Run start (.exit out)) : SProg.RunPrefix cert ⟨start, out, run⟩ :=
  lift_prefix_spine cert_check image pc run

#print axioms cert_check
#print axioms lifted
#print axioms lifted_prefix

end Wethhook
