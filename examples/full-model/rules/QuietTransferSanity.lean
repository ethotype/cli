import kit.OwnChain
import kit.Start

/-!
# Sanity of the quiet-transfer statement

Nothing here proves the rule for a token. The lemmas show that the statement means what it is
meant to say:

* that for any code and any world a frame of the kind the rule speaks about exists and has an
  execution (`entry_exists`);
* that the rule holds for STOP (`still_quiet`) and fails for a contract that calls
  (`loud_not_quiet`), so it is neither always false nor always true.
-/

open Jaune

namespace QuietTransfer

/-- For any code and any world there is a frame that meets every hypothesis of the rule, and it
has an execution. The rule is never true for lack of executions. -/
theorem entry_exists (code : ByteArray) (world : World) :
    ∃ (frame : Frame) (start : Frame.Running) (out : Except Fault Frame.Exit),
      Nonempty (Frame.Run start (.exit out)) ∧ enter frame = .run start ∧
      start.context.code = code ∧ Covered start.context.block.fork ∧
      start.context.calldata.length < 2 ^ 256 ∧ Selected start.context.calldata ∧
      start.state.world = world := by
  obtain ⟨entered, -⟩ := Start.entered (Start.context code transfer) 100000 world
  obtain ⟨out, run⟩ := Start.runs (Start.start (Start.context code transfer) 100000 world)
  exact ⟨_, _, out, run, entered, rfl, .inl rfl, show (4 : Nat) < 2 ^ 256 by decide, .inl rfl, rfl⟩

/-! ## A contract that satisfies the rule and one that does not -/

/-- The rule holds for STOP. -/
theorem still_quiet : QuietTransfer Start.still := by
  intro frame start out run entered image _ _ _
  obtain ⟨pc, -⟩ := Frame.enterWith_run (start := frame.startState) entered
  have halts := Start.first_op (op := .stop) pc image rfl
  have quiet : ¬ Calls ⟨start, out, run⟩ := by
    rintro ⟨_, _, _, spawn⟩
    cases halts.symm.trans spawn
  refine quiet_of_own_chain run fun x member => ?_
  cases run with
  | halt h =>
    simp only [Frame.Run.spine, List.mem_singleton] at member
    exact member ▸ quiet
  | next h _ => cases halts.symm.trans h
  | callDone h _ _ _ => cases halts.symm.trans h
  | callRan h _ _ _ _ => cases halts.symm.trans h
  | callDoneEnd h _ _ => cases halts.symm.trans h
  | callRanEnd h _ _ _ => cases halts.symm.trans h

/-- A contract that calls whatever the calldata: seven times PUSH0, then CALL, then STOP. The call
goes to address zero with no gas, no value, no input and no output. -/
def loud : ByteArray := ⟨#[0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0xf1, 0x00]⟩

/-- Where the frame is after `n` of the seven PUSH0. -/
def after (n : Nat) : Frame.Running :=
  let from_ := Start.start (Start.context loud transfer) 100000 Start.nowhere
  ⟨n, from_.context, { from_.state with machine := { from_.state.machine with
    stack := List.replicate n 0, gasLeft := 100000 - 2 * n } }⟩

private def spawns : Except Fault Step → Bool
  | .ok (.spawn ..) => true
  | _ => false

/-- The CALL starts a message. Lean's kernel evaluates the model's step. -/
theorem loud_calls : ∃ child pending pc, step (after 7) = .ok (.spawn child pending pc) := by
  have evaluated : spawns (step (after 7)) = true := by decide +kernel
  generalize step (after 7) = answer at evaluated
  match answer, evaluated with
  | .ok (.spawn child pending pc), _ => exact ⟨child, pending, pc, rfl⟩

/-- Some point of the execution starts a message, however the points are labelled. -/
def SomeCall {from_ : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run from_ (.exit out)) : Prop :=
  ∀ path kept frameStart enclosing counter,
    ∃ v ∈ (Frame.Run.eventsFrom run path kept frameStart enclosing counter).filterMap
      Frame.Run.Event.visit?, Calls v.node

/-- A step that starts a message is such a point. -/
theorem call_here {from_ : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run from_ (.exit out))
    (spawn : ∃ child pending pc, step from_ = .ok (.spawn child pending pc)) : SomeCall run := by
  intro path kept frameStart enclosing counter
  refine ⟨⟨⟨from_, out, run⟩, path, kept, frameStart, enclosing⟩, ?_, spawn⟩
  cases run <;> rw [Frame.Run.eventsFrom] <;>
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons, true_or]

/-- What follows a step that starts none is part of the execution. -/
theorem call_behind {from_ : Frame.Running} {pc : Nat} {state : Frame.State}
    (steps : step from_ = .ok (.next pc state))
    (behind : ∀ {out} (rest : Frame.Run ⟨pc, from_.context, state⟩ (.exit out)), SomeCall rest)
    {out : Except Fault Frame.Exit} (run : Frame.Run from_ (.exit out)) : SomeCall run := by
  intro path kept frameStart enclosing counter
  cases run with
  | next h rest =>
    cases h.symm.trans steps
    obtain ⟨v, member, calls⟩ := behind rest path kept false enclosing counter
    refine ⟨v, ?_, calls⟩
    rw [Frame.Run.eventsFrom]
    simp only [List.filterMap_cons, Frame.Run.Event.visit?]
    exact .tail _ member
  | halt h =>
    rw [steps] at h
    rcases out with _ | _ <;> cases h
  | callDone h => cases h.symm.trans steps
  | callRan h => cases h.symm.trans steps
  | callDoneEnd h => cases h.symm.trans steps
  | callRanEnd h => cases h.symm.trans steps

/-- The rule fails for `loud`. A call of `transfer` under Prague with 100,000 gas reaches the CALL
after seven pushes, and the CALL starts a message. -/
theorem loud_not_quiet : ¬ QuietTransfer loud := by
  intro quiet
  obtain ⟨entered, -⟩ := Start.entered (Start.context loud transfer) 100000 Start.nowhere
  obtain ⟨out, ⟨run⟩⟩ := Start.runs (after 0)
  have found : SomeCall run :=
    call_behind (from_ := after 0) (state := (after 1).state) rfl
    (call_behind (from_ := after 1) (state := (after 2).state) rfl
    (call_behind (from_ := after 2) (state := (after 3).state) rfl
    (call_behind (from_ := after 3) (state := (after 4).state) rfl
    (call_behind (from_ := after 4) (state := (after 5).state) rfl
    (call_behind (from_ := after 5) (state := (after 6).state) rfl
    (call_behind (from_ := after 6) (state := (after 7).state) rfl
    fun rest => call_here (from_ := after 7) rest loud_calls)))))) run
  obtain ⟨v, member, calls⟩ := found [] true true [] 0
  exact quiet _ (after 0) out run entered rfl (.inl rfl) (show (4 : Nat) < 2 ^ 256 by decide)
    (.inl rfl) v.node (List.mem_map_of_mem member) calls

#print axioms entry_exists
#print axioms still_quiet
#print axioms loud_not_quiet

end QuietTransfer
