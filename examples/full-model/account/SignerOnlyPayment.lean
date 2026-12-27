import account.Lifted
import account.Message
import kit.Calls
import kit.Certificate
import kit.Ends
import kit.Signed
import kit.Steps
import kit.Walk

/-!
# signer-only-payment for the account

`Account.signer_only_payment` at the end is the theorem. It says for which signers the rule holds
for the 117 bytes of `account/Code.lean`: slot 0 holds the signer, and the signer is not zero.

The account has one function and no loop. The proof walks through it once, from the first
instruction to the two places where it ends without an error: the STOP for empty calldata, where
nothing has happened, and the STOP behind the payment. On the way to the second it collects what
the rule asks for: the length of the calldata, what ECRECOVER is asked and answers
(`account/Message.lean` and `Calls.asked`), the two comparisons, the new nonce, and the message
that carries the payment (`Calls.called`).
-/

open Jaune Blanc.Lift Blanc.Lift.PccAccount SignerOnlyPayment

namespace Account

/-- What the rule asks at the end of a frame. -/
def Good (start : Frame.Running) (_ : Bytes) (post : Frame.State) : Prop :=
  if start.context.calldata.length = 0 then post.state = start.state.state
  else Authorized start post

variable {start : Frame.Running} {nd : Frame.Run.Node} {out : Option Frame.Run.Node}
  {M : Memory} {W : World}

/-- The instructions at byte 12: JUMPDEST, PUSH0, PUSH0, REVERT. -/
theorem rejects {st : List U256} (hs : SFunc.RunPrefix cert nd t_000c_c0 out)
    (hc : nd.start.context = start.context) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) :
    Ends (Good start) nd out := by
  unfold t_000c_c0 at hs
  steps 3
  exact Ends.revert hs

/-- ISZERO, PUSH1 0c, JUMPI: the account goes on only if the word on the stack is not zero. It
does this five times. -/
theorem checked {short : ([0x0c] : Bytes).length ≤ 32} {g : SFunc} {flag : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd
      (.next (.plain .iszero) (.next (.push [0x0c] short) (.branch g t_000c_c0))) out)
    (hc : nd.start.context = start.context) (hst : nd.start.state.stack = flag :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ x, flag ≠ 0 → SFunc.RunPrefix cert x g out → x.start.context = start.context →
      x.start.state.stack = rest → x.start.state.memory.ByteEq M → x.start.state.world = W →
      Ends (Good start) x out) : Ends (Good start) nd out := by
  steps 2
  refine cpsPre_branch (R := Ends _) hs hc hst hm hw ?_ ?_
  · intro nx zero hs hc hst hm hw
    refine body nx (fun h => ?_) hs hc hst hm hw
    rw [h] at zero
    exact absurd zero (by decide)
  · intro nx _ hs hc hst hm hw
    exact rejects hs hc hst hm hw

/-- **Empty calldata.** -/
theorem keeps {st : List U256} (size : start.context.calldata.length < 2 ^ 256)
    (hs : SFunc.RunPrefix cert nd t_0007_c0 out)
    (hc : nd.start.context = start.context) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = start.state.world) :
    Ends (Good start) nd out := by
  unfold t_0007_c0 at hs
  -- CALLDATASIZE, ISZERO, PUSH1 10, JUMPI
  steps 3
  refine cpsPre_branch (R := Ends _) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact rejects hs hc hst hm hw
  intro nx flag hs hc hst hm hw
  unfold t_0010_c0 at hs
  steps 1
  refine Ends.stop hs ?_
  have empty : start.context.calldata.length = 0 := by
    have zero : start.context.calldata.length.toU256 = 0 :=
      Decidable.byContradiction fun some => flag (ite_eq_right some)
    rw [← U256.toNat_toU256_of_lt size, zero]
    rfl
  unfold Good
  rw [ite_eq_left empty, show nx.start.state.state = nx.start.state.world.state from rfl, hw]

/-- One more than a word, when it does not come out as zero, is one more as a number too. -/
theorem raised {n : U256} (nonzero : (1 : U256) + n ≠ 0) :
    ((1 : U256) + n).toNat = n.toNat + 1 := by
  have below := n.toNat_lt
  have sum : ((1 : U256) + n).toNat = (1 + n.toNat) % 2 ^ 256 := U256.toNat_add 1 n
  rcases Nat.lt_or_ge (1 + n.toNat) (2 ^ 256) with fits | wraps
  · rw [sum, Nat.mod_eq_of_lt fits, Nat.add_comm]
  · refine absurd (U256.toNat_inj _ 0 ?_) nonzero
    rw [sum, Nat.le_antisymm (by omega) wraps]
    rfl

/-- **Calldata of 160 bytes.** -/
theorem pays (size : start.context.calldata.length = 160)
    (fork : Covered start.context.block.fork) (direct : Direct start)
    (hs : SFunc.RunPrefix cert nd t_0012_c0 out)
    (hc : nd.start.context = start.context) (hst : nd.start.state.stack = [])
    (hm : nd.start.state.memory.ByteEq .empty) (hw : nd.start.state.world = start.state.world) :
    Ends (Good start) nd out := by
  unfold t_0012_c0 at hs
  steps 1
  refine Ends.address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  -- PUSH0, MSTORE, PUSH1 19, PUSH1 0a
  steps 4
  refine Ends.mstore8 hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine Ends.chainid hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  -- PUSH1 20, MSTORE, PUSH1 02, SLOAD, PUSH1 40, MSTORE, PUSH1 40, PUSH0, PUSH1 60
  steps 9
  refine Ends.calldatacopy hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  -- PUSH1 96, PUSH1 0a, KECCAK256, PUSH0, MSTORE, PUSH1 60, PUSH1 40, PUSH1 20
  steps 8
  refine Ends.calldatacopy hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  replace hm : nx.start.state.memory.ByteEq (scratch start.context.recipient.toU256
    start.context.block.chainId.toU256 (nonce start) start.context.calldata) := hm
  -- PUSH1 20, PUSH1 a0, PUSH1 80, PUSH0, PUSH1 01
  steps 5
  refine Ends.gas hs hc hst hm hw ?_
  intro nx left hs hc hst hm hw
  have legacy : start.context.block.rules.stateGas = none := by
    show (Fork.ruleSet start.context.block.fork).stateGas = none
    rcases fork with fork | fork | fork | fork <;> rw [fork] <;> rfl
  have native : start.context.block.rules.isPrecompile 1 := by
    show (Fork.ruleSet start.context.block.fork).isPrecompile 1
    rcases fork with fork | fork | fork | fork <;> rw [fork] <;> decide
  refine Ends.message hs hc ?_
  intro x run hs hc
  rcases Calls.asked hst rfl legacy native (by
      show getDelegatedCodeAddress (nx.start.state.world.state.get 1).code = none
      rw [hw]
      exact direct) run with hst | ⟨hst, world, memory⟩
  · exact checked hs hc hst (fun _ => rfl) rfl fun _ good => absurd rfl good
  replace hw := world.trans hw
  -- what ECRECOVER was asked, and where its answer is
  rw [Memory.read_eq_of_agreeOn (hm.agreeOn _ _)] at memory
  replace memory : x.start.state.memory = (nx.start.state.memory.extends
      [((Bytes.toU256 []).toNat, 128), (160, 32)]).write 160
        ((recovered (request start)).take 32) := by
    rw [← asked start]
    exact memory
  have before : (nx.start.state.memory.extends
      [((Bytes.toU256 []).toNat, 128), (160, 32)]).ByteEq (scratch start.context.recipient.toU256
        start.context.block.chainId.toU256 (nonce start) start.context.calldata) := fun j =>
    (Memory.byteAt_extends _ _ j).trans (hm j)
  have answer := answered before (Calls.recovered_length (request start))
  rw [← memory] at answer
  obtain ⟨found, there⟩ : ∃ found, x.start.state.memory.wordAt 160 = found := ⟨_, rfl⟩
  rw [there] at answer
  refine checked hs hc hst (fun _ => rfl) hw ?_
  intro nx _ hs hc hst hm hw
  -- PUSH1 a0, MLOAD, DUP1: the answer is not zero
  unfold t_0048_c0 at hs
  steps 3
  rw [show x.start.state.memory.wordAt (Bytes.toU256 [0xa0]).toNat = found from there] at hst
  refine checked hs hc hst hm hw ?_
  intro nx nonzero hs hc hst hm hw
  replace answer := answer nonzero
  -- PUSH0, SLOAD, EQ: it is the signer
  unfold t_0050_c0 at hs
  steps 3
  refine checked hs hc hst hm hw ?_
  intro nx equal hs hc hst hm hw
  have same : signer start = found := Decidable.byContradiction fun other =>
    equal (ite_eq_right other)
  rw [← same] at nonzero answer
  -- PUSH1 02, SLOAD, PUSH1 01, ADD, DUP1, PUSH1 02
  unfold t_0057_c0 at hs
  steps 6
  refine Ends.sstore hs hc hst hm hw ?_
  intro nx W stored hs hc hst hm hw
  refine checked hs hc hst hm hw ?_
  intro nx next hs hc hst hm hw
  -- PUSH0 four times, and the two words of the calldata
  unfold t_0065_c0 at hs
  steps 8
  refine Ends.gas hs hc hst hm hw ?_
  intro nx left hs hc hst hm hw
  refine Ends.message hs hc ?_
  intro x run hs hc
  rcases Calls.called hst legacy run with hst | ⟨hst, parent, grant, codeAddress, code,
    noPrecompiles, output, gasLeft, meter, substate, trail, world, sent⟩
  · exact checked hs hc hst (fun _ => rfl) rfl fun _ good => absurd rfl good
  refine checked hs hc hst (fun _ => rfl) rfl ?_
  intro nx' _ hs hc hst hm hw'
  unfold t_0074_c0 at hs
  refine Ends.stop hs ?_
  unfold Good
  rw [ite_eq_right (by rw [size]; decide)]
  refine ⟨size, nonzero, answer, parent, grant, codeAddress, code, noPrecompiles, output, gasLeft,
    meter, x.start.state.world, substate, trail, ?_, sent, congrArg World.state hw'⟩
  show (Storage.word parent.world start.context.recipient 2).toNat = _
  rw [world, hw]
  exact (congrArg U256.toNat stored.here).trans (raised next)

/-- **Every frame of the account that ends without an error is as the rule wants**, whatever word
slot 0 holds. When it holds zero, no call with calldata succeeds. -/
theorem good {frame : Frame} {output : Bytes} {post : Frame.State}
    (run : Frame.Run start (.exit (.ok (.finished output post))))
    (entered : enter frame = .run start) (image : start.context.code = Account.code)
    (fork : Covered start.context.block.fork) (size : start.context.calldata.length < 2 ^ 256)
    (direct : Direct start) : Good start output post := by
  obtain ⟨pc, -, hst, memory⟩ := Frame.start_of_enter entered
  obtain ⟨tree, first, hs⟩ := lifted_prefix image pc run
  cases Option.some.inj (first.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hm : start.state.memory.ByteEq .empty := fun j => by rw [memory]
  refine (?_ : Ends (Good start) ⟨start, _, run⟩ none) output post rfl
  have hc : (Frame.Run.Node.mk start _ run).start.context = start.context := rfl
  have hw : (Frame.Run.Node.mk start _ run).start.state.world = start.state.world := rfl
  -- CALLDATASIZE, PUSH1 a0, EQ, PUSH1 12, JUMPI
  unfold t_0000_c0 at hs
  steps 4
  refine cpsPre_branch (R := Ends _) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    exact keeps size hs hc hst hm hw
  intro nx flag hs hc hst hm hw
  refine pays ?_ fork direct hs hc hst hm hw
  have same : (Bytes.toU256 [0xa0]) = start.context.calldata.length.toU256 :=
    Decidable.byContradiction fun other => flag (ite_eq_right other)
  rw [← U256.toNat_toU256_of_lt size, ← same]
  rfl

/-- **The account satisfies signer-only-payment** for exactly the inputs that the evaluator of
`kit/Signed.lean` accepts: the word in storage slot 0 and the wallet's signer, when they are
one number that is not zero. -/
theorem signer_only_payment (primary expected : Nat) :
    SignerOnlyPayment Account.code primary expected ↔
      SignerOnlyPayment.evaluate primary expected = true :=
  ⟨fun rule => decide_eq_true ⟨rule.1, rule.2.1⟩,
    fun accepted => ⟨(of_decide_eq_true accepted).1, (of_decide_eq_true accepted).2,
      fun _ _ _ _ run entered image fork size _ direct =>
        good run entered image fork size direct⟩⟩

#print axioms signer_only_payment

end Account
