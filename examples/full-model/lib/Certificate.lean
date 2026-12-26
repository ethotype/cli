import lib.OwnChain
import Jaune.FrameRun.Entered
import Blanc.Lift.SpinePrefixStep
import Blanc.Lift.SpineAll
import Blanc.Lift.NodeKinds

/-!
# From a checked certificate to quiet-transfer

For bytes whose lifting certificate Lean's kernel has checked, Blanc gives every execution
from the first instruction as a walk through the trees of the certificate, whatever the
outcome: `lift_prefix_spine`. What is left to prove for a token is that this walk passes no
call instruction on the two selectors.

`Quiet.Spine` is the property that the walk carries: from this point to the end of the frame,
no step of the frame's own chain starts a message. Blanc's walking lemmas
(`Blanc/Lift/SpinePrefixStep.lean`) take it backwards over every instruction that is not of
the call family, and `Quiet.Spine.of_tree` gives it for a whole region of the certificate
that holds no call instruction.

Nothing here mentions a token.
-/

open Jaune Blanc.Lift

/-- Where the machine starts to run a frame: at the first instruction, with the context of
the message, an empty stack and no memory. -/
theorem Jaune.Frame.start_of_enter {frame : Frame} {start : Frame.Running}
    (entered : enter frame = .run start) :
    start.pc = 0 ∧ start.context = frame.message.context ∧ start.state.stack = [] ∧
      start.state.memory = .empty := by
  obtain ⟨pc, context, machine⟩ := Frame.enterWith_run (start := frame.startState) entered
  refine ⟨pc, context, ?_, ?_⟩
  · show start.state.machine.stack = []
    rw [machine]
    rfl
  · show start.state.machine.memory = .empty
    rw [machine]
    rfl

namespace Quiet

/-- From this point to the end of its frame, no step of the frame's own chain starts a
message. The second argument is where a walk through a tree comes out. It is not used. -/
def Spine (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  SpineAll (fun n => ¬ QuietTransfer.Calls n) nd

/-- The instructions that start no message: all but the six of the call family. -/
def noMessage : Option Op → Bool
  | some (.next (.message _)) => false
  | _ => true

/-- A step whose instruction is not of the call family starts no message. -/
theorem noCall_of_noMessage {n : Frame.Run.Node}
    (plain : noMessage (n.start.context.code.getOp n.start.pc) = true) :
    ¬ QuietTransfer.Calls n := by
  rintro ⟨child, pending, pc, spawned⟩
  obtain ⟨x, op⟩ := step_spawn_getOp spawned
  rw [op] at plain
  cases plain

theorem noMessage_of_quiet {op : Op} (quiet : OpQuiet (some op) = true) :
    noMessage (some op) = true := by
  unfold noMessage
  split
  · rename_i eq
    rw [eq] at quiet
    cases quiet
  · rfl

instance : SpineStep Spine where
  step hop quiet _ next rest :=
    SpineAll.cons next (noCall_of_noMessage ((congrArg noMessage hop).trans (noMessage_of_quiet quiet))) rest

instance : SpineCut Spine where
  cut hop quiet _ last :=
    SpineAll.last last (noCall_of_noMessage ((congrArg noMessage hop).trans (noMessage_of_quiet quiet)))

variable {c : Cert} {nd : Frame.Run.Node}

/-- A walk through a tree that holds no call instruction, and that refers only to entries
of `mask`, which hold none either and refer only to each other. -/
theorem Spine.of_tree {mask : List Bool} {f : SFunc}
    (closed : entriesOpsOk noMessage c.prog mask = true)
    (run : SFunc.RunPrefix c nd f none) (free : f.opsOk noMessage mask = true) :
    Spine nd none :=
  run.spineAll_of_tree (inv := fun _ => True) closed (fun _ _ ok => noCall_of_noMessage ok)
    (fun _ _ _ _ _ => trivial) free trivial fun _ eq => by cases eq

/-- A walk that has come to a halting instruction: it is the last step of the frame, and it
starts no message. -/
theorem Spine.halt {l : HaltOp} (run : SFunc.RunPrefix c nd (.last l) none) : Spine nd none :=
  SpineAll.halt run (noCall_of_noMessage (by rw [run.headOp_eq]; rfl))

/-- Take bytes with a checked certificate and a frame that the machine starts to run for
them, with any outcome. If the walk from the first tree of the certificate, with an empty
stack and no memory, passes no call instruction, then no point of the execution starts a
message. -/
theorem quiet_of_spine {code : ByteArray} {c : Cert} (check : Cert.check code c = true)
    {frame : Frame} {start : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run start (.exit out)) (entered : enter frame = .run start)
    (image : start.context.code = code)
    (walk : ∀ f, c.prog[0]? = some f → SFunc.RunPrefix c ⟨start, out, run⟩ f none →
      (⟨start, out, run⟩ : Frame.Run.Node).start.state.stack = [] →
      (⟨start, out, run⟩ : Frame.Run.Node).start.state.memory.ByteEq .empty →
      Spine ⟨start, out, run⟩ none) :
    ∀ n ∈ Frame.Run.rawNodes run, ¬ QuietTransfer.Calls n := by
  obtain ⟨pc, -, stack, memory⟩ := Frame.start_of_enter entered
  obtain ⟨f, first, tree⟩ := lift_prefix_spine check image pc run
  exact QuietTransfer.quiet_of_own_chain run
    (walk f first tree stack (by rw [memory]; exact fun _ => rfl))

#print axioms quiet_of_spine

end Quiet
