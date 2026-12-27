import rules.ExactTransfer
import kit.Start

/-!
# Sanity of the exact-transfer statement

Nothing here proves the rule for a token. The lemmas show that the statement means what it is
meant to say:

* that for any code a frame of the kind that `Moves` speaks about and one of the kind that
  `Reads` speaks about exist and have an execution (`transfer_exists`, `balanceOf_exists`);
* that the rule fails for a contract that accepts every call and does nothing, whatever the slot
  (`still_not_rule`): the caller's balance has to be lower;
* that it holds for a contract that refuses every call (`shut_rule`): the rule does not say that
  `transfer` or `balanceOf` can be called at all.

That a token satisfies the rule is shown by `weth9/ExactTransfer.lean` and `dai/ExactTransfer.lean`.
-/

open Jaune

namespace ExactTransfer

/-- The 32 bytes of the number one. -/
def one : Bytes := (1 : U256).toBytes

/-- A call of `transfer` of one unit to address 1, under Prague. -/
def pay (code : ByteArray) : CallContext := Start.context code (transfer ++ one ++ one)

/-- A call of `balanceOf` for address 1. -/
def ask (code : ByteArray) : CallContext := Start.context code (balanceOf ++ one)

/-- For any code there is a frame that meets every hypothesis of `Moves` but the outcome, in any
world, and it has an execution. -/
theorem transfer_exists (code : ByteArray) (world : World) :
    ∃ (frame : Frame) (start : Frame.Running) (out : Except Fault Frame.Exit),
      Nonempty (Frame.Run start (.exit out)) ∧ enter frame = .run start ∧
      start.context.code = code ∧ Covered start.context.block.fork ∧
      start.context.calldata.length < 2 ^ 256 ∧ start.context.calldata.take 4 = transfer ∧
      start.state.world = world := by
  obtain ⟨entered, -⟩ := Start.entered (pay code) 100000 world
  obtain ⟨out, run⟩ := Start.runs (Start.start (pay code) 100000 world)
  exact ⟨_, _, out, run, entered, rfl, .inl rfl, show (68 : Nat) < 2 ^ 256 by decide, rfl, rfl⟩

/-- The same for `Reads`. -/
theorem balanceOf_exists (code : ByteArray) (world : World) :
    ∃ (frame : Frame) (start : Frame.Running) (out : Except Fault Frame.Exit),
      Nonempty (Frame.Run start (.exit out)) ∧ enter frame = .run start ∧
      start.context.code = code ∧ Covered start.context.block.fork ∧
      start.context.calldata.length < 2 ^ 256 ∧ start.context.calldata.take 4 = balanceOf ∧
      start.state.world = world := by
  obtain ⟨entered, -⟩ := Start.entered (ask code) 100000 world
  obtain ⟨out, run⟩ := Start.runs (Start.start (ask code) 100000 world)
  exact ⟨_, _, out, run, entered, rfl, .inl rfl, show (36 : Nat) < 2 ^ 256 by decide, rfl, rfl⟩

/-- The amount of `pay` is one. -/
theorem pay_amount (code : ByteArray) : amount (pay code).calldata = 1 := by
  show amount (transfer ++ one ++ one) = 1
  decide +kernel

/-- `Moves` fails for STOP, whatever the slot: a transfer of one unit succeeds and no word has
changed. If the two balances are two words, the caller's is not lower. If they are one word, it
is zero and does not cover the amount. -/
theorem still_not_moves (base : U256) : ¬ Moves Start.still base := by
  intro moves
  obtain ⟨entered, -⟩ := Start.entered (pay Start.still) 100000 Start.nowhere
  obtain ⟨run⟩ := Start.still_stops
    (from_ := Start.start (pay Start.still) 100000 Start.nowhere) rfl rfl
  obtain ⟨paid, -⟩ := moves _ _ _ _ run entered rfl (.inl rfl)
    (show (68 : Nat) < 2 ^ 256 by decide) rfl
  have unit := pay_amount Start.still
  generalize from_ : Start.start (pay Start.still) 100000 Start.nowhere = start at *
  have empty : before start (sender base start) = 0 := by
    subst from_
    show (((∅ : Jaune.State).get _).storage.get _).toNat = 0
    rw [show (∅ : Jaune.State).get _ = _ from Std.TreeMap.getD_emptyc]
    show ((Storage.empty).get _).toNat = 0
    rw [show Storage.empty.get _ = 0 from Std.TreeMap.getD_emptyc]
    rfl
  have amount_one : amount start.context.calldata = 1 := by rw [← from_]; exact unit
  by_cases same : sender base start = receiver base start
  · have covered := (paid.same same).1
    omega
  · have lower := (paid.apart same).1
    have unchanged : after start start.state (sender base start) =
        before start (sender base start) := rfl
    omega

/-- The rule fails for STOP. -/
theorem still_not_rule : ¬ ExactTransfer Start.still :=
  fun ⟨base, _, moves⟩ => still_not_moves base moves

/-- The rule holds for REVERT: no call succeeds. -/
theorem shut_rule : ExactTransfer Start.shut :=
  ⟨0, fun _ _ _ _ run entered image _ _ _ => (Start.shut_fails entered image run).elim,
    fun _ _ _ _ run entered image _ _ _ => (Start.shut_fails entered image run).elim⟩

#print axioms transfer_exists
#print axioms balanceOf_exists
#print axioms still_not_rule
#print axioms shut_rule

end ExactTransfer
