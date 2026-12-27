import kit.OwnChain
import kit.Region
import Jaune.FrameRun.Entered
import Blanc.Lift.SpinePrefixStep
import Blanc.Chain.StepRecords

/-!
# From a checked certificate to the steps of a frame

For bytes whose lifting certificate Lean's kernel has checked, Blanc gives every execution
from the first instruction as a walk through the trees of the certificate, whatever the
outcome: `lift_prefix_spine`. This file is about one property of such a walk, `Quiet.Chain`:
from this point to the end of the frame, no instruction of the frame's own chain is a call, a
creation or a SELFDESTRUCT. Blanc's walking lemmas (`Blanc/Lift/SpinePrefixStep.lean`) take it
backwards over every other instruction, and `Quiet.Chain.of_region` gives it for a region of the
certificate that holds none of the seven.

Two facts about the whole frame follow from it:

* `Quiet.no_calls`: no point of the execution starts a message. This is quiet-transfer.
* `Quiet.same_deletions`: the frame has marked no account for removal.

Nothing here mentions a contract.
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

/-- All instructions but the six that start a message and SELFDESTRUCT. -/
def plain : Option Op → Bool
  | some (.next (.message _)) | some (.halt .selfdestruct) => false
  | _ => true

/-- From this point to the end of its frame, every instruction of the frame's own chain is
plain. The second argument is where a walk through a tree comes out. It is not used. -/
def Chain (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine nd.run, plain (Region.op x) = true

theorem Chain.cons {nd nx : Frame.Run.Node} {out out' : Option Frame.Run.Node}
    (here : plain (Region.op nd) = true) (next : nd.parentNext = some nx) (rest : Chain nx out) :
    Chain nd out' := by
  intro x listed
  rw [spine_of_parentNext_some next] at listed
  rcases List.mem_cons.mp listed with rfl | listed
  · exact here
  · exact rest x listed

theorem Chain.last {nd : Frame.Run.Node} {out : Option Frame.Run.Node}
    (here : plain (Region.op nd) = true) (last : nd.parentNext = none) : Chain nd out := by
  intro x listed
  rw [spine_of_parentNext_none last] at listed
  cases List.mem_singleton.mp listed
  exact here

theorem plain_of_quiet {o : Option Op} (quiet : OpQuiet o = true) : plain o = true := by
  unfold OpQuiet at quiet
  unfold plain
  split <;> simp_all

instance : SpineStep Chain where
  step hop quiet _ next rest := 
    Chain.cons ((congrArg plain hop).trans (plain_of_quiet quiet)) next rest

instance : SpineCut Chain where
  cut hop quiet _ last := 
    Chain.last ((congrArg plain hop).trans (plain_of_quiet quiet)) last

/-- A walk through a tree of a region that holds plain instructions only. -/
theorem Chain.of_region {c : Cert} {entries : List Nat} {f : SFunc} {nd : Frame.Run.Node}
    (all : Region.closed plain c entries = true) (free : Region.admits plain entries f = true)
    (run : SFunc.RunPrefix c nd f none) : Chain nd none :=
  Region.walk (R := fun x => Chain x none) all (fun _ _ => Chain.cons) (fun _ => Chain.last)
    run free fun _ h => by cases h

/-- No point of an execution with a plain chain starts a message. -/
theorem no_calls {start : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run start (.exit out)) (chain : Chain ⟨start, out, run⟩ none) :
    ∀ n ∈ Frame.Run.rawNodes run, ¬ QuietTransfer.Calls n := by
  refine QuietTransfer.quiet_of_own_chain run fun x listed => ?_
  rintro ⟨child, pending, pc, spawned⟩
  obtain ⟨m, op⟩ := step_spawn_getOp spawned
  have here := chain x listed
  rw [show Region.op x = _ from op] at here
  cases here

/-- A frame with a plain chain that ends without an error has marked no account for removal. The
rules of the fork have no state gas: that is so on every fork before Amsterdam. -/
theorem same_deletions {start : Frame.Running} {output : Bytes} {post : Frame.State}
    (run : Frame.Run start (.exit (.ok (.finished output post))))
    (gas : start.context.block.rules.stateGas = none)
    (chain : Chain ⟨start, _, run⟩ none) :
    post.selfDestructs = start.state.selfDestructs := by
  have here := chain ⟨start, _, run⟩ (spine_self_mem _)
  have no_spawn {child pending pc} (spawned : step start = .ok (.spawn child pending pc)) :
      False := by
    obtain ⟨m, op⟩ := step_spawn_getOp spawned
    rw [show Region.op ⟨start, _, run⟩ = _ from op] at here
    cases here
  cases run with
  | halt ends =>
    rcases Blanc.Chain.step_records gas ends with same | ⟨-, ⟨-, _, _, h, -⟩ | ⟨op, -⟩⟩
    · exact Blanc.Chain.SameRecords.selfDestructs same
    · cases h
    · rw [show Region.op ⟨start, _, .halt ends⟩ = _ from op] at here
      cases here
  | next goes rest =>
    refine (same_deletions rest gas fun x listed => chain x ?_).trans ?_
    · rw [Frame.Run.spine]
      exact List.mem_cons_of_mem _ listed
    · rcases Blanc.Chain.step_records gas goes with same | ⟨-, ⟨-, _, _, h, same, -⟩ | ⟨-, _, -, -, h⟩⟩
      · exact Blanc.Chain.SameRecords.selfDestructs same
      · cases h
        exact same
      · cases h
  | callDone spawned | callRan spawned | callDoneEnd spawned | callRanEnd spawned =>
    exact (no_spawn spawned).elim

#print axioms no_calls
#print axioms same_deletions

end Quiet
