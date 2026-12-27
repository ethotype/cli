import lib.Ends

/-!
# Five instructions that Blanc's walking tactic leaves out

ADDRESS, CHAINID, GAS, MSTORE8 and CALLDATACOPY, in the form of the lemmas in `lib/Ends.lean`.
What CHAINID and MSTORE8 do is proved here from the model. For the others Blanc has the fact
(`Blanc/Lift/StepFacts.lean`).
-/

open Jaune Blanc.Lift

namespace Steps

theorem chainid {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .chainid) s') :
    s'.stack = ctx.block.chainId.toU256 :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, stack, memory, world, out⟩ := step_word_ok (op := .chainid) rfl run
  dsimp only [WordRow.context, Words.toList] at stack out
  rw [List.nil_append] at stack
  rw [← stack] at out
  exact ⟨out, memory, world⟩

/-- MSTORE8 writes the low byte of the second word of the stack. -/
theorem mstore8 {ctx : CallContext} {s s' : Frame.State} {i x : U256} {rest : List U256}
    (stack : s.stack = i :: x :: rest) (run : NextOp.Run ctx s (.plain .mstore8) s') :
    s'.stack = rest ∧ s'.memory = s.memory.write i.toNat [x.2.2.toUInt8] ∧ s'.world = s.world := by
  obtain ⟨pc, step⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at step
  obtain ⟨m, row, rfl⟩ := liftMachine_ok step
  obtain ⟨_, args, rest', pushed, popped, _, applied, out, _⟩ := MemoryRow.step_ok row
  rcases args with ⟨a, b⟩
  change s.stack = a :: b :: rest' at popped
  rw [stack] at popped
  obtain ⟨rfl, below⟩ := List.cons.inj popped
  obtain ⟨rfl, rfl⟩ := List.cons.inj below
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at applied
  obtain ⟨memory, nothing⟩ := applied
  subst nothing
  exact ⟨by rw [withMachine_stack, out]; rfl,
    by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← memory], rfl⟩

end Steps

namespace Ends

variable {P : Bytes → Frame.State → Prop} {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
  {out : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World} {rest : List U256}

theorem address (hs : SFunc.RunPrefix c nd (.next (.plain .address) f) out)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ x, SFunc.RunPrefix c x f out → x.start.context = ctx →
      x.start.state.stack = ctx.recipient.toU256 :: rest → x.start.state.memory.ByteEq M →
      x.start.state.world = W → Ends P x out) : Ends P nd out :=
  plain hs hc fun x run hs hc => by
    obtain ⟨stack, memory, world⟩ := step_address run
    exact body x hs hc (hst ▸ stack) (memory ▸ hm) (world.trans hw)

theorem chainid (hs : SFunc.RunPrefix c nd (.next (.plain .chainid) f) out)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ x, SFunc.RunPrefix c x f out → x.start.context = ctx →
      x.start.state.stack = ctx.block.chainId.toU256 :: rest → x.start.state.memory.ByteEq M →
      x.start.state.world = W → Ends P x out) : Ends P nd out :=
  plain hs hc fun x run hs hc => by
    obtain ⟨stack, memory, world⟩ := Steps.chainid run
    exact body x hs hc (hst ▸ stack) (memory ▸ hm) (world.trans hw)

/-- GAS pushes some word. -/
theorem gas (hs : SFunc.RunPrefix c nd (.next (.plain .gas) f) out)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ x left, SFunc.RunPrefix c x f out → x.start.context = ctx →
      x.start.state.stack = left :: rest → x.start.state.memory.ByteEq M →
      x.start.state.world = W → Ends P x out) : Ends P nd out :=
  plain hs hc fun x run hs hc => by
    obtain ⟨stack, memory, world⟩ := step_gas run
    exact body x _ hs hc (hst ▸ stack) (memory ▸ hm) (world.trans hw)

/-- MSTORE8 writes the low byte of the second word of the stack. -/
theorem mstore8 {i v : U256} (hs : SFunc.RunPrefix c nd (.next (.plain .mstore8) f) out)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = i :: v :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ x, SFunc.RunPrefix c x f out → x.start.context = ctx →
      x.start.state.stack = rest →
      x.start.state.memory.ByteEq (M.write i.toNat [v.2.2.toUInt8]) →
      x.start.state.world = W → Ends P x out) : Ends P nd out :=
  plain hs hc fun x run hs hc => by
    obtain ⟨stack, memory, world⟩ := Steps.mstore8 hst run
    exact body x hs hc stack (memory ▸ byteEq_write hm _ _) (world.trans hw)

/-- CALLDATACOPY reads zeros behind the end of the calldata. -/
theorem calldatacopy {dest off size : U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .calldatacopy) f) out)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = dest :: off :: size :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ x, SFunc.RunPrefix c x f out → x.start.context = ctx →
      x.start.state.stack = rest →
      x.start.state.memory.ByteEq
        (M.write dest.toNat (ctx.calldata.sliceD off.toNat size.toNat 0)) →
      x.start.state.world = W → Ends P x out) : Ends P nd out :=
  plain hs hc fun x run hs hc => by
    obtain ⟨stack, memory, world⟩ := step_calldatacopy hst run
    exact body x hs hc stack (memory ▸ byteEq_write hm _ _) (world.trans hw)

#print axioms address
#print axioms chainid
#print axioms gas
#print axioms mstore8
#print axioms calldatacopy

end Ends
