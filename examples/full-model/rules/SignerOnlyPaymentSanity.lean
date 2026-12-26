import lib.Signed
import lib.Start

/-!
# Sanity of the signer-only-payment statement

Nothing here proves the rule for an account. The lemmas show that the statement means what it is
meant to say:

* that for any code, any word in slot 0 and any calldata a frame of the kind the rule speaks about
  exists and has an execution (`entry_exists`);
* that the message has 150 bytes and the request 128 (`message_length`, `request_length`);
* that the rule fails for a contract that accepts every call (`open_not_rule`), and that for one
  that refuses every call it holds for exactly the inputs that the evaluator accepts (`shut_iff`):
  it does not say that a payment can be made;
* what the evaluator accepts and refuses, and that for refused inputs the rule fails for any code
  (`not_rule_of_refused`).
-/

open Jaune

namespace SignerOnlyPayment

/-! ## The lengths -/

theorem message_length (start : Frame.Running) : (message start).length = 150 := by
  unfold message
  simp only [List.length_append]
  rfl

theorem request_length (start : Frame.Running) : (request start).length = 128 := by
  unfold request
  rw [List.length_append, show (start.context.calldata.sliceD 64 96 0).length = 96 from
    List.takeD_length _ _ _]
  rfl

/-! ## The inputs -/

theorem evaluate_same : evaluate 7 7 = true := by decide

theorem evaluate_other : evaluate 7 8 = false := by decide

theorem evaluate_zero : evaluate 0 0 = false := by decide

/-- For inputs that the evaluator refuses the rule fails, whatever the code. -/
theorem not_rule_of_refused (code : ByteArray) {primary expected : Nat}
    (refused : evaluate primary expected = false) : ¬ SignerOnlyPayment code primary expected :=
  fun rule => of_decide_eq_false refused ⟨rule.1, rule.2.1⟩

/-! ## The frames the rule speaks about -/

/-- A world that holds nothing but one word in slot 0 of the account, which is address 0. -/
def ownedBy (key : U256) : World :=
  { Start.nowhere with state := State.setStorageValue ∅ 0 0 key }

/-- In that world the signer is the word, and address 1 holds no code, so no delegation. -/
theorem entry_facts (code : ByteArray) (key : U256) (data : Bytes) :
    let start := Start.start (Start.context code data) 100000 (ownedBy key)
    signer start = key ∧ Direct start := by
  constructor
  · show ((State.setStorageValue ∅ 0 0 key).get 0).storage.get 0 = key
    rw [State.setStorageValue_get_self]
    exact Storage.get_set_self _ _ _
  · show getDelegatedCodeAddress ((State.setStorageValue ∅ 0 0 key).get 1).code = none
    rw [State.setStorageValue_get_ne _ (by decide)]
    decide

/-- For any code, any word in slot 0 and any calldata there is a frame that meets every hypothesis
of the rule but the outcome, and it has an execution. Whether that execution ends without an
error depends on the code. -/
theorem entry_exists (code : ByteArray) (key : U256) (data : Bytes)
    (short : data.length < 2 ^ 256) :
    ∃ (frame : Frame) (start : Frame.Running) (out : Except Fault Frame.Exit),
      Nonempty (Frame.Run start (.exit out)) ∧ enter frame = .run start ∧
      start.context.code = code ∧ Covered start.context.block.fork ∧
      start.context.calldata.length < 2 ^ 256 ∧ signer start = key ∧ Direct start ∧
      start.context.calldata = data := by
  obtain ⟨entered, -⟩ := Start.entered (Start.context code data) 100000 (ownedBy key)
  obtain ⟨out, run⟩ := Start.runs (Start.start (Start.context code data) 100000 (ownedBy key))
  obtain ⟨holds, direct⟩ := entry_facts code key data
  exact ⟨_, _, out, run, entered, rfl, .inl rfl, short, holds, direct, rfl⟩

/-! ## A contract that fails the rule and one that satisfies it for lack of successes -/

/-- The rule fails for STOP, whatever the inputs below 2^256: when slot 0 holds the signer, a call
with one byte of calldata succeeds, and one byte is no signed payment. -/
theorem open_not_rule (primary expected : Nat) (word : expected < 2 ^ 256) :
    ¬ SignerOnlyPayment Start.still primary expected := by
  rintro ⟨-, rfl, guarded⟩
  obtain ⟨entered, -⟩ := Start.entered (Start.context Start.still [0]) 100000
    (ownedBy primary.toU256)
  obtain ⟨run⟩ := Start.still_stops (from_ := Start.start (Start.context Start.still [0]) 100000
    (ownedBy primary.toU256)) rfl rfl
  obtain ⟨holds, direct⟩ := entry_facts Start.still primary.toU256 [0]
  have found := guarded _ _ _ _ run entered rfl (.inl rfl) (show (1 : Nat) < 2 ^ 256 by decide)
    (by rw [holds, U256.toNat_toU256_of_lt word]) direct
  exact absurd ((ite_eq_right (show ([0] : Bytes).length ≠ 0 by decide)).mp found).1
    (show ([0] : Bytes).length ≠ 160 by decide)

/-- For REVERT the rule holds for exactly the inputs that the evaluator accepts, as it does for a
single-signer account. -/
theorem shut_iff (primary expected : Nat) :
    SignerOnlyPayment Start.shut primary expected ↔ evaluate primary expected = true :=
  ⟨fun rule => decide_eq_true ⟨rule.1, rule.2.1⟩,
    fun accepted => ⟨(of_decide_eq_true accepted).1, (of_decide_eq_true accepted).2,
      fun _ _ _ _ run entered image _ _ _ _ => (Start.shut_fails entered image run).elim⟩⟩

#print axioms message_length
#print axioms request_length
#print axioms not_rule_of_refused
#print axioms entry_exists
#print axioms open_not_rule
#print axioms shut_iff

end SignerOnlyPayment
