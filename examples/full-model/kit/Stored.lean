import Blanc.Lift.StepFacts

/-!
# What SSTORE leaves of the world

A proof about balances walks a path of the lifted program and meets SLOADs and SSTOREs. Blanc's
walking lemmas carry the world state along: SLOAD, LOG, KECCAK256 and everything that touches
only stack, memory and gas leave it as it was. An SSTORE writes one word. `Stored` says what
that means for every part of the world that a rule can name, and `stored_of_sstore` proves it
for the model's SSTORE.

Nothing here mentions a contract.
-/

open Jaune Blanc.Lift

namespace Storage

/-- The word at `key` in the storage of the account `owner`. -/
abbrev word (W : World) (owner : Address) (key : U256) : U256 := (W.state.get owner).storage.get key

/-- `W'` is `W` after one write: the storage of `owner` has `value` at `key` and is otherwise as
it was. No other account has changed, and no account has another nonce, ether balance or code.
The transient storage is the same. -/
structure Stored (owner : Address) (key value : U256) (W W' : World) : Prop where
  here : word W' owner key = value
  there : ∀ probe, probe ≠ key → word W' owner probe = word W owner probe
  elsewhere : ∀ a, a ≠ owner → W'.state.get a = W.state.get a
  accounts : ∀ a, (W'.state.get a).nonce = (W.state.get a).nonce ∧
    (W'.state.get a).balance = (W.state.get a).balance ∧
    (W'.state.get a).code = (W.state.get a).code
  transient : W'.transientStorage = W.transientStorage

/-- SSTORE writes the second word of the stack at the key on top of it. -/
theorem stored_of_sstore {ctx : CallContext} {s s' : Frame.State} {key value : U256}
    {rest : List U256} (stack : s.stack = key :: value :: rest)
    (run : NextOp.Run ctx s (.plain .sstore) s') :
    s'.stack = rest ∧ s'.memory = s.memory ∧ Stored ctx.recipient key value s.world s'.world := by
  obtain ⟨popped, memory, transient, here, there, elsewhere, balance⟩ := step_sstore_world stack run
  refine ⟨popped, memory, here, there, elsewhere, fun a => ⟨?_, balance a, ?_⟩, transient⟩
  all_goals
    obtain ⟨pc, step⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
    simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      Frame.State.liftStore] at step
    split at step
    · cases step
    rename_i m t row
    cases step
    have write : ∀ k v, t.write ≠ some (.transient k v) := by
      obtain ⟨_, _, _, -, -, -, -, -, -, -, -, rfl⟩ := SstoreRow.step_ok row
      intro _ _ h
      cases h
  · exact Frame.State.applyStoreTouch_nonce _ _ write _ a
  · exact Frame.State.applyStoreTouch_code _ _ write _ a

#print axioms stored_of_sstore

end Storage
