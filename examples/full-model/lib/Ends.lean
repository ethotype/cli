import lib.Region
import lib.Stored
import Blanc.Lift.SpinePrefixStep

/-!
# How a frame ends

A rule about every execution that ends without an error is proved on the lifted program as a
property of the walk. `Ends P` says of a point in the execution: if the frame ends without an
error, then `P` holds of the bytes it returns and of the machine state at that point. The
property goes from a point to the one before it over every instruction, because both belong to
the same execution of the same frame. So Blanc's walking lemmas
(`Blanc/Lift/SpinePrefixStep.lean`) apply, and a proof has something to show only where the
walk comes to a STOP or a RETURN.

* `Ends.dead`: a region without STOP, RETURN and SELFDESTRUCT cannot end the frame without an
  error, so the property holds there whatever `P` is.
* `Ends.cross`: a call of a helper in such a region, about which nothing else is known. If it
  returns, the walk goes on behind the call.
* `Ends.enter`: a call of a helper that the walk goes into.
* `Ends.sstore`, `Ends.log`: the two instructions that Blanc's walking lemmas leave out.
* `Ends.plain`, `Ends.message`: any one instruction, with its effect left open.
* `Ends.return_`, `Ends.stop`, `Ends.revert`: the end of a walk.

Nothing here mentions a contract.
-/

open Jaune Blanc.Lift

/-- If the frame ends without an error, `P` holds of its output and of its last state. The
last argument is where a walk through a tree comes out. It is not used. -/
def Ends (P : Bytes → Frame.State → Prop) (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) :
    Prop :=
  ∀ output post, nd.exit = .ok (.finished output post) → P output post

namespace Ends

variable {P : Bytes → Frame.State → Prop} {c : Cert} {nd nx : Frame.Run.Node} {f g : SFunc}
  {out out' : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}

/-- All instructions but the three that end a frame without an error. -/
def fails : Option Op → Bool
  | some (.halt .stop) | some (.halt .return_) | some (.halt .selfdestruct) => false
  | _ => true

theorem back (next : nd.parentNext = some nx) (rest : Ends P nx out) : Ends P nd out' :=
  fun output post ended => rest output post ((parentNext_context next).2.trans ended)

/-- Where a frame ends without an error, the machine runs STOP, RETURN or SELFDESTRUCT. -/
theorem of_fails (last : nd.parentNext = none) (op : fails (Region.op nd) = true) :
    Ends P nd out := by
  intro output post ended
  rcases nd with ⟨start, exit, run⟩
  cases ended
  cases run with
  | halt h =>
    obtain ⟨l, halts⟩ := isFinishNode_getOp (w := ⟨start, _, .halt h⟩) rfl
    rw [show Region.op ⟨start, _, .halt h⟩ = _ from halts] at op
    cases l with
    | revert =>
      refine absurd ?_ (haltRun_revert_ne_finished (ctx := start.context) (s := start.state)
        (s' := post) (o := output))
      refine (prefix_of_halt (.halt h) ?_).2.symm
      unfold step
      rw [show start.getOp = _ from halts]
    | _ => cases op
  | next | callDone | callRan => cases last
  | callDoneEnd _ _ failed | callRanEnd _ _ _ failed =>
    exact absurd trivial (resumeCaller_error_not_stops failed _ rfl)

instance : SpineStep (Ends P) where
  step _ _ _ next rest := back next rest

instance : SpineCut (Ends P) where
  cut hop quiet _ last := of_fails last (by
    rw [show Region.op _ = _ from hop]
    unfold fails
    split <;> first | rfl | (rename_i h; rw [h] at quiet; cases quiet))

/-- A region without STOP, RETURN and SELFDESTRUCT. -/
theorem dead {entries : List Nat} (all : Region.closed fails c entries = true)
    (free : Region.admits fails entries f = true) (run : SFunc.RunPrefix c nd f none) :
    Ends P nd none :=
  Region.walk (R := fun x => Ends P x none) all (fun _ _ _ => back)
    (fun _ op last => of_fails last op) run free fun _ h => by cases h

/-- REVERT, the end of the arm of a `require` that fails: nothing to show. -/
theorem revert (hs : SFunc.RunPrefix c nd (.last .revert) out) : Ends P nd out := by
  cases hs with
  | cut hop last | last hop _ last _ => exact of_fails last (by rw [Region.op, hop]; rfl)

/-- A call of a helper in a region without STOP, RETURN and SELFDESTRUCT. If the helper
returns, the walk goes on behind the call, with its results on the stack in place of its
arguments. -/
theorem cross {entries : List Nat} {e : Entry} {d : U256} {rest : List U256} (k : Nat)
    (all : Region.closed fails c entries = true) (member : entries.contains k = true)
    (shape : c.entries[k]? = some e) (hs : SFunc.RunPrefix c nd (.callNext k f) out)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: rest)
    (body : ∀ mid results, results.length = e.rets → SFunc.RunPrefix c mid f out →
      mid.start.context = ctx → mid.start.state.stack = results ++ rest.drop e.frame.length →
      Ends P mid out) : Ends P nd out := by
  cases hs with
  | cut hop last => exact of_fails last (by rw [Region.op, hop]; rfl)
  | callHalt _ found _ next _ run => exact back next (dead all (Region.entry all member found) run)
  | callRet _ shape' _ _ next pop run results cont =>
    cases Option.some.inj (shape'.symm.trans shape)
    obtain ⟨results, count, stack⟩ := results
    have popped := pop.stack_eq
    rw [hst, List.singleton_append] at popped
    rw [← (List.cons.inj popped).2] at stack
    have same := run.end_context
    exact back (out := none) next fun output post ended =>
      body _ results count cont (same.1.trans ((parentNext_context next).1.trans hc)) stack
        output post (same.2.trans ended)

/-- A call of a helper that the walk goes into. `home` is the walk behind the call, for the
point where the helper returns. -/
theorem enter {d : U256} {rest : List U256} {k : Nat} (found : c.prog[k]? = some g)
    (hs : SFunc.RunPrefix c nd (.callNext k f) out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (body : ∀ x out', SFunc.RunPrefix c x g out' → x.start.context = ctx →
      x.start.state.stack = rest → x.start.state.memory.ByteEq M → x.start.state.world = W →
      (∀ mid, out' = some mid → SFunc.RunPrefix c mid f out) → Ends P x out') : Ends P nd out := by
  cases hs with
  | cut hop last => exact of_fails last (by rw [Region.op, hop]; rfl)
  | callHalt _ found' _ next pop run =>
    cases Option.some.inj (found'.symm.trans found)
    have popped := pop.stack_eq
    rw [hst, List.singleton_append] at popped
    exact back next (body _ none run ((parentNext_context next).1.trans hc)
      (List.cons.inj popped).2.symm (fun i => by rw [pop.memory_eq]; exact hm i)
      (pop.world_eq.trans hw) fun _ h => by cases h)
  | callRet _ _ found' _ next pop run _ cont =>
    cases Option.some.inj (found'.symm.trans found)
    have popped := pop.stack_eq
    rw [hst, List.singleton_append] at popped
    exact back next (body _ _ run ((parentNext_context next).1.trans hc)
      (List.cons.inj popped).2.symm (fun i => by rw [pop.memory_eq]; exact hm i)
      (pop.world_eq.trans hw) fun _ h => by cases h; exact cont)

/-- SSTORE: the walk goes on in a world with one word written. -/
theorem sstore {key value : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .sstore) f) out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = key :: value :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (body : ∀ x W', Storage.Stored ctx.recipient key value W W' → SFunc.RunPrefix c x f out →
      x.start.context = ctx → x.start.state.stack = rest → x.start.state.memory.ByteEq M →
      x.start.state.world = W' → Ends P x out) : Ends P nd out := by
  cases hs with
  | cut hop last => exact of_fails last (by rw [Region.op, hop]; rfl)
  | next _ run next _ cont =>
    obtain ⟨stack, memory, stored⟩ := Storage.stored_of_sstore hst run
    rw [hc, hw] at stored
    exact back next (body _ _ stored cont ((parentNext_context next).1.trans hc) stack
      (fun i => by rw [memory]; exact hm i) rfl)

/-- LOG0 to LOG4 change nothing that a rule about the world can see. -/
theorem log {n : Fin 5} {off size : U256} {topics rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain (.log n)) f) out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: size :: topics ++ rest) (count : topics.length = n.val)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ x, SFunc.RunPrefix c x f out → x.start.context = ctx → x.start.state.stack = rest →
      x.start.state.memory.ByteEq M → x.start.state.world = W → Ends P x out) : Ends P nd out := by
  cases hs with
  | cut hop last => exact of_fails last (by rw [Region.op, hop]; rfl)
  | next _ run next _ cont =>
    obtain ⟨stack, memory, world⟩ := step_log hst count run
    exact back next (body _ cont ((parentNext_context next).1.trans hc) stack (memory.trans hm)
      (world.trans hw))

/-- An instruction that makes no message, for those that no lemma of its own fits. What it does is
left to the reader of `run`. -/
theorem plain {op : PlainOp} (hs : SFunc.RunPrefix c nd (.next (.plain op) f) out)
    (hc : nd.start.context = ctx)
    (body : ∀ x, NextOp.Run ctx nd.start.state (.plain op) x.start.state →
      SFunc.RunPrefix c x f out → x.start.context = ctx → Ends P x out) : Ends P nd out := by
  cases hs with
  | cut hop last => exact of_fails last (by rw [Region.op, hop]; rfl)
  | next _ run next _ cont =>
    exact back next (body _ (hc ▸ run) cont ((parentNext_context next).1.trans hc))

/-- An instruction that makes a message: a call or a creation. -/
theorem message {op : MessageOp} (hs : SFunc.RunPrefix c nd (.next (.message op) f) out)
    (hc : nd.start.context = ctx)
    (body : ∀ x, NextOp.Run ctx nd.start.state (.message op) x.start.state →
      SFunc.RunPrefix c x f out → x.start.context = ctx → Ends P x out) : Ends P nd out := by
  cases hs with
  | cut hop last => exact of_fails last (by rw [Region.op, hop]; rfl)
  | next _ run next _ cont =>
    exact back next (body _ (hc ▸ run) cont ((parentNext_context next).1.trans hc))

/-- STOP: the frame ends in the state that the walk has come to. -/
theorem stop (hs : SFunc.RunPrefix c nd (.last .stop) out) (here : P [] nd.start.state) :
    Ends P nd out := by
  intro output post ended
  have halted : HaltOp.step nd.start.context nd.start.state .stop = .ok (.finished output post) := by
    cases hs with
    | cut hop _ | last hop =>
      refine (prefix_of_halt nd.run ?_).2.symm.trans ended
      unfold step
      rw [show nd.start.getOp = some (.halt .stop) from hop]
  cases halted
  exact here

/-- RETURN: the frame ends with the bytes of memory that the stack names, in the world that the
walk has come to. -/
theorem return_ {off size : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.last .return_) out)
    (hst : nd.start.state.stack = off :: size :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (here : ∀ post, post.world = W → P (M.read off.toNat size.toNat).1 post) : Ends P nd out := by
  intro output post ended
  have halted : HaltOp.step nd.start.context nd.start.state .return_ = .ok (.finished output post) := by
    cases hs with
    | cut hop _ | last hop =>
      refine (prefix_of_halt nd.run ?_).2.symm.trans ended
      unfold step
      rw [show nd.start.getOp = some (.halt .return_) from hop]
  obtain ⟨rfl, world, -⟩ := HaltOp.run_return_state hst halted
  rw [Memory.read_eq_of_agreeOn (hm.agreeOn _ _)]
  exact here post (world.trans hw)

#print axioms dead
#print axioms cross
#print axioms enter
#print axioms sstore
#print axioms log
#print axioms return_
#print axioms revert
#print axioms plain
#print axioms message
#print axioms stop

end Ends
