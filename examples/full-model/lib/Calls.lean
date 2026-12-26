import rules.SignerOnlyPayment
import Blanc.Lift.CallBoundary

/-!
# What a CALL with value and a STATICCALL to ECRECOVER leave

A call instruction makes a message, the machine processes it, and the calling frame goes on with
a flag on the stack. Blanc's lemmas name some fields of the message. The rule
signer-only-payment names all of it, so the two lemmas about the message are proved here from
the model's definition of the instruction.

* `called`: CALL leaves the flag 0, or the machine has processed the message that the stack
  describes with success, and the calling frame goes on in the world that the message has left.
* `asked`: a STATICCALL to address 1, when that address delegates to no code, leaves the flag 0,
  or the memory holds the answer of ECRECOVER, and the world is as it was.

Both are for forks without state gas, the forks before Amsterdam. Nothing here mentions a
contract.
-/

open Jaune Blanc.Lift SignerOnlyPayment

namespace Calls

/-- A message instruction finishes without a message, or the machine processes a message and the
calling frame resumes from its result. -/
theorem replied {ctx : CallContext} {s s' : Frame.State} {op : MessageOp}
    (run : NextOp.Run ctx s (.message op) s') :
    MessageOp.step ctx s op = .done (.ok s') ∨
      ∃ child pending result, MessageOp.step ctx s op = .spawn child pending ∧
        Processed child result ∧ resumeCaller ctx.block.rules child pending result = .ok s' := by
  have spawned {pc pc' child pending}
      (step : NextOp.step ⟨pc, ctx, s⟩ (.message op) = .spawn child pending pc') :
      MessageOp.step ctx s op = .spawn child pending := by
    dsimp only [NextOp.step] at step
    rcases h : MessageOp.step ctx s op with (_ | _) | _ <;> rw [h] at step <;> cases step
    rfl
  cases NodeRun.of_nextOpRun run with
  | next pc step =>
    dsimp only [NextOp.step] at step
    rcases h : MessageOp.step ctx s op with (_ | _) | _ <;> rw [h] at step <;> cases step
    exact .inl rfl
  | callDone pc step entered resumed =>
    refine .inr ⟨_, _, _, spawned step, ?_, resumed⟩
    unfold Processed
    rw [entered]
  | callRan pc step entered ran resumed =>
    refine .inr ⟨_, _, _, spawned step, ?_, resumed⟩
    unfold Processed
    rw [entered]
    exact ⟨_, ran, rfl⟩

/-- A calling frame that resumes had a result of its child, and the resumption did not halt. -/
private theorem resumed_from {rules : ForkRules} {child : Frame} {pending : Pending}
    {result : Except Fault Frame.Result} {s' : Frame.State}
    (h : resumeCaller rules child pending result = .ok s') :
    ∃ reply, result = .ok reply ∧ resume rules pending child.checkpoint reply = .ok (.ok s') := by
  cases result with
  | error => cases h
  | ok reply =>
    refine ⟨reply, rfl, ?_⟩
    dsimp only [resumeCaller] at h
    generalize resume rules pending child.checkpoint reply = resumption at h ⊢
    rcases resumption with _ | _ | _ <;> cases h
    rfl

private theorem push_no_spawn {s : Frame.State} {g : Frame.State → Frame.State} {child : Frame}
    {pending : Pending} : MessageOp.Outcome.ofExcept (do
      let t ← s.push 0
      return MessageOp.Outcome.done (.ok (g t))) ≠ .spawn child pending := by
  cases s.push 0 <;> intro h <;> cases h

private theorem charge_keeps {s t : Frame.State} {cost : Nat} (h : s.chargeGas cost = .ok t) :
    t.world = s.world := by
  unfold Frame.State.chargeGas Frame.State.liftMachine at h
  split at h <;> cases h
  rfl

private theorem delegation_keeps (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.world = s.world := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem delegation_direct {rules : ForkRules} {s : Frame.State} {a : Address}
    (direct : getDelegatedCodeAddress (s.code a) = none) :
    (ForkRules.accessDelegation rules s a).1 = false ∧
      (ForkRules.accessDelegation rules s a).2.1 = a := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  dsimp only
  rw [direct]
  split <;> exact ⟨rfl, rfl⟩

/-- The whole message of a CALL. -/
theorem call_message {ctx : CallContext} {s : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256} {child : Frame} {pending : Pending}
    (stack : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (legacy : ctx.block.rules.stateGas = none)
    (spawn : MessageOp.step ctx s .call = .spawn child pending) :
    ∃ (grant : Nat) (codeAddress : Address) (code : ByteArray) (noPrecompiles : Bool),
      child.message = callMessage ctx grant value ctx.recipient target.toAddress codeAddress true
        false child.message.context.calldata code noPrecompiles := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at stack
  subst operands
  simp only [MessageOp.step, legacy, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at spawn
  split at spawn
  · cases spawn
  split at spawn
  · cases spawn
  split at spawn
  · exact absurd spawn push_no_spawn
  simp only [prepareCall.step] at spawn
  split at spawn
  · exact absurd spawn (push_no_spawn (g := id))
  cases spawn
  exact ⟨_, _, _, _, rfl⟩

/-- **CALL leaves the flag 0, or the machine has processed the message with success.** -/
theorem called {ctx : CallContext} {s s' : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256}
    (stack : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (legacy : ctx.block.rules.stateGas = none)
    (run : NextOp.Run ctx s (.message .call) s') :
    s'.stack = 0 :: rest ∨ s'.stack = 1 :: rest ∧ ∃ (parent : Frame.State) (grant : Nat) (codeAddress : Address) (code : ByteArray)
        (noPrecompiles : Bool) (output : Bytes) (gasLeft : Nat) (meter : StateGasMeter)
        (substate : Substate) (trail : Trail),
      parent.world = s.world ∧
      Processed
        ⟨callMessage ctx grant value ctx.recipient target.toAddress codeAddress true false
          (s.memory.read ii.toNat size.toNat).1 code noPrecompiles, parent⟩
        (.ok (.success output gasLeft meter s'.world substate trail)) := by
  rcases replied run with refused | ⟨child, pending, result, spawn, processed, resumed⟩
  · exact .inl (message_step_done_eq_of_call stack legacy refused).2
  obtain ⟨-, -, -, -, -, data, -, world, saved, -, place⟩ :=
    message_step_spawn_eq_of_call stack legacy spawn
  obtain ⟨grant, codeAddress, code, noPrecompiles, message⟩ := call_message stack legacy spawn
  obtain ⟨reply, rfl, resumption⟩ := resumed_from resumed
  rcases resume_call_result legacy place resumption with
    ⟨-, zero, -⟩ | ⟨output, gasLeft, meter, left, substate, trail, rfl, one, rfl, -⟩
  · exact .inl (saved ▸ zero)
  rw [data] at message
  rcases child with ⟨_, parent⟩
  cases message
  exact .inr ⟨saved ▸ one, parent, grant, codeAddress, code, noPrecompiles, output, gasLeft, meter,
    substate, trail, world, processed⟩

/-- What the precompiled contract at address 1 answers in a call that pays its charge does not
depend on the gas and the fork. -/
theorem recovered_of_run {input : PrecompileInput} {cost : Nat} {output : Bytes}
    (run : Precompile.run input 1 = .ok cost output) : output = recovered input.calldata := by
  change Precompile.ecrecover input = .ok cost output at run
  have paid : Gas.ecrecover ≤ input.gasLeft := by
    unfold Precompile.ecrecover Precompile.chargeGas at run
    dsimp only at run
    split at run
    · assumption
    · cases run
  have same : Precompile.ecrecover { calldata := input.calldata, gasLeft := Gas.ecrecover, fork := .prague } =
      Precompile.ecrecover input := by
    unfold Precompile.ecrecover Precompile.chargeGas
    simp only [paid, Nat.le_refl, ↓reduceIte]
  unfold recovered
  rw [same, run]

/-- ECRECOVER answers with no bytes or with one word. -/
theorem recovered_length (input : Bytes) :
    recovered input = [] ∨ (recovered input).length = 32 := by
  unfold recovered
  split
  · rename_i cost output success
    unfold Precompile.ecrecover Precompile.chargeGas at success
    dsimp only at success
    repeat' split at success
    all_goals cases success
    all_goals first | exact .inl rfl | exact .inr rfl
  · exact .inl rfl

/-- A message to a precompiled contract that moves no value and ends with success: the output is
the contract's answer, and the world is as it was. -/
theorem answered {child : Frame} {output : Bytes} {gasLeft : Nat} {meter : StateGasMeter}
    {world : World} {substate : Substate} {trail : Trail}
    (kind : child.message.kind = .call) (free : child.message.context.value = 0)
    (code : child.message.codeAddress = some 1) (enabled : child.message.disablePrecompiles = false)
    (native : child.message.context.block.rules.isPrecompile 1)
    (processed : Processed child (.ok (.success output gasLeft meter world substate trail))) :
    output = recovered child.message.context.calldata ∧ world = child.enteredWorld := by
  have unmoved : child.message.transfer child.enteredWorld = .ok child.enteredWorld := by
    unfold Message.transfer
    exact ite_eq_right fun h => h.2 free
  unfold Processed enter enterWith at processed
  simp only [unmoved, code, enabled, native, Bool.not_false, decide_true, Bool.and_self, ↓reduceIte] at processed
  unfold runPrecompile Frame.Exit.ofPrecompileResult at processed
  split at processed
  · rename_i ran
    have answer := recovered_of_run ran
    simp only [bind, Except.bind, settle, kind] at processed
    cases processed
    exact ⟨answer, rfl⟩
  · split at processed <;> cases processed

/-- The whole message of a STATICCALL to an address with no delegated code. -/
theorem staticcall_message {ctx : CallContext} {s : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256} {child : Frame} {pending : Pending}
    (stack : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (legacy : ctx.block.rules.stateGas = none)
    (direct : getDelegatedCodeAddress (s.code target.toAddress) = none)
    (spawn : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.codeAddress = some target.toAddress ∧
      child.message.disablePrecompiles = false ∧ child.message.context.block = ctx.block := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at stack
  subst operands
  simp only [MessageOp.step, legacy, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at spawn
  split at spawn
  · cases spawn
  simp only [prepareCall.step] at spawn
  split at spawn
  · exact absurd spawn (push_no_spawn (g := id))
  cases spawn
  have still : ∀ t : Frame.State, t.world = world →
      (ForkRules.accessDelegation ctx.block.rules t target.toAddress).1 = false ∧
      (ForkRules.accessDelegation ctx.block.rules t target.toAddress).2.1 = target.toAddress :=
    fun t same => delegation_direct (by
      show getDelegatedCodeAddress (t.world.state.get target.toAddress).code = none
      rw [same]
      exact direct)
  have found := still (match ctx.block.rules.access with
    | .eip2929 => Frame.State.addAccessedAddress ⟨⟨rest, memory, gasLeft, stateGas, returnData⟩,
        world, substate, trail⟩ target.toAddress
    | .flat _ => ⟨⟨rest, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩) (by
      cases ctx.block.rules.access <;> rfl)
  exact ⟨congrArg some found.2, found.1, rfl⟩

/-- **STATICCALL to ECRECOVER leaves the flag 0, or the answer is in memory.** -/
theorem asked {ctx : CallContext} {s s' : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    (stack : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (one : target.toAddress = 1)
    (legacy : ctx.block.rules.stateGas = none) (native : ctx.block.rules.isPrecompile 1)
    (direct : getDelegatedCodeAddress (s.code 1) = none)
    (run : NextOp.Run ctx s (.message .staticcall) s') :
    s'.stack = 0 :: rest ∨ s'.stack = 1 :: rest ∧ s'.world = s.world ∧
      s'.memory = (s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
        ((recovered (s.memory.read ii.toNat size.toNat).1).take os.toNat) := by
  rcases replied run with refused | ⟨child, pending, result, spawn, processed, resumed⟩
  · exact .inl (message_step_done_eq_of_staticcall stack legacy refused).2
  obtain ⟨kind, -, free, -, data, entered, world, saved, memory, place⟩ :=
    message_step_spawn_eq_of_staticcall stack legacy spawn
  obtain ⟨code, enabled, block⟩ := staticcall_message stack legacy (one ▸ direct) spawn
  obtain ⟨reply, rfl, resumption⟩ := resumed_from resumed
  rcases resume_call_result legacy place resumption with
    ⟨-, zero, -⟩ | ⟨output, gasLeft, meter, left, substate, trail, rfl, good, rfl, -, written⟩
  · exact .inl (saved ▸ zero)
  obtain ⟨rfl, same⟩ := answered kind free (one ▸ code) enabled (block ▸ native) processed
  rw [data, memory] at written
  exact .inr ⟨saved ▸ good, same.trans entered, written⟩

#print axioms called
#print axioms recovered_length
#print axioms asked

end Calls
