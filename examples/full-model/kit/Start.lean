import Jaune.FrameRun.Adequacy
import Jaune.FrameRun.Entered
import Jaune.FrameRun.Views

/-!
# Frames to test a rule with

A rule says something about every frame that the machine starts to run and about every execution
of it. These are the facts that show that there are such frames and such executions, for any
code, so that a rule is not true for lack of them:

* `Start.entered`: for any call context, any gas and any world there is a frame that the machine
  starts to run there. So the caller, the value, the calldata, the depth, the static flag, the
  account, the block and the world that a rule speaks about are arbitrary.
* `Start.runs`: from anywhere there is an execution.
* `Start.still_stops`, `Start.shut_fails`: the two shortest contracts, one that accepts
  every call and one that refuses every call.

Everything here is about the model. No proof library is used.
-/

open Jaune

namespace Start

/-- A frame in a given context, with a given gas and world. It is sent from a state with that
world, and it moves no ether: as after a DELEGATECALL, or after the ether has been moved. -/
def frame (context : CallContext) (gas : Nat) (world : World) : Frame :=
  let message : Message := { context, kind := .call, codeAddress := none, target := none, gas,
                             stateGasGrant := 0, transfersValue := false, disablePrecompiles := true }
  ⟨message, message.initialCheckpoint world .emptyWithCapacity .emptyWithCapacity
    .emptyWithCapacity .emptyWithCapacity⟩

/-- Where the machine starts to run it. -/
def start (context : CallContext) (gas : Nat) (world : World) : Frame.Running :=
  (frame context gas world).entered (frame context gas world).startState world

/-- The machine starts to run the frame, in the context, with the gas and in the world given. -/
theorem entered (context : CallContext) (gas : Nat) (world : World) :
    enter (frame context gas world) = .run (start context gas world) ∧
      (start context gas world).context = context ∧
      (start context gas world).state.gasLeft = gas ∧
      (start context gas world).state.world = world := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold enter enterWith
  rfl

/-- Every frame has an execution: the model is total. -/
theorem runs (from_ : Frame.Running) : ∃ out, Nonempty (Frame.Run from_ (.exit out)) :=
  ⟨_, ⟨Frame.Run.canonical from_⟩⟩

/-- A context for a rule about any call: Prague, and address 0 for the account and the caller. -/
def context (code : ByteArray) (calldata : Bytes) : CallContext :=
  { caller := 0, recipient := 0, value := 0, calldata, code, depthLeft := 1, isStatic := false
    tx := default, block := default }

/-- A world without accounts. -/
def nowhere : World := { state := ∅, transientStorage := ∅ }

/-! ## The two shortest contracts -/

/-- STOP: every call succeeds. -/
def still : ByteArray := ⟨#[0x00]⟩

/-- REVERT with an empty stack: no call succeeds. -/
def shut : ByteArray := ⟨#[0xfd]⟩

/-- What the first instruction does when it is a halt. -/
theorem first_op {from_ : Frame.Running} {code : ByteArray} {op : HaltOp}
    (pc : from_.pc = 0) (image : from_.context.code = code)
    (first : code.getOp 0 = some (.halt op)) :
    step from_ = (HaltOp.step from_.context from_.state op).map Step.exit := by
  unfold step Frame.Running.getOp
  rw [pc, image, first]

/-- A frame that runs `still` ends without an error in the state it has started in. -/
theorem still_stops {from_ : Frame.Running} (pc : from_.pc = 0)
    (image : from_.context.code = still) :
    Nonempty (Frame.Run from_ (.exit (.ok (.finished [] from_.state)))) :=
  ⟨.halt (first_op (op := .stop) pc image rfl)⟩

/-- No frame that runs `shut` ends without an error. -/
theorem shut_fails {frame : Frame} {from_ : Frame.Running} {output : Bytes} {post : Frame.State}
    (started : enter frame = .run from_) (image : from_.context.code = shut)
    (run : Frame.Run from_ (.exit (.ok (.finished output post)))) : False := by
  obtain ⟨pc, -, machine⟩ := Frame.enterWith_run (start := frame.startState) started
  rcases from_ with ⟨at_, context, ⟨_, world, substate, trail⟩⟩
  cases machine
  cases Frame.Run.exit_unique run (.halt (first_op (op := .revert) pc image rfl))

#print axioms entered
#print axioms runs
#print axioms still_stops
#print axioms shut_fails

end Start
