import weth9.QuietTransfer
import kit.Ends
import kit.Paid
import kit.Scratch
import kit.Walk

/-!
# WETH9 satisfies exact-transfer

`Weth9.exact_transfer : ExactTransfer Weth9.code`, with the mapping at slot 3.

The proof walks the lifted program of `weth9/Cert.lean`. The comments in the walks name the
instructions. Two walks go from the first instruction to the RETURN:

* `reads`: the dispatcher, entry 28, and entry 14, the getter of `balanceOf`. The getter hashes
  the masked argument and 3 to a key and loads the word there. Entry 28 returns the word.
* `moves`: the dispatcher, entry 30, entry 17, which is the function of `transfer`, and
  entry 11, which is `transferFrom` with the caller as the source. Entry 11 has the `require`
  on the balance. It then asks whether the source is the caller. It is, so the arm that
  lowers an allowance does not run. Entries 4 and 5 hold the rest: the two writes and the log.

Each step of a walk is a lemma of Blanc about one instruction of the model. The property that a
walk carries is `Ends P` of `kit/Ends.lean`: if the frame ends without an error, then `P`. The
arms that revert or run out of gas are done with it at once.

That the frame marks no account for removal needs no walk of its own. It follows from
`Weth9.plain_chain`, the fact that quiet-transfer rests on.
-/

open Jaune Blanc.Lift

namespace Weth9

open PccWeth9 ExactTransfer Storage

/-- The slot of `balanceOf` in WETH9. -/
abbrev balances : U256 := Bytes.toU256 [0x03]

variable {P : Bytes → Frame.State → Prop} {nd : Frame.Run.Node} {out : Option Frame.Run.Node}
  {ctx : CallContext} {W : World}

/-! ## The function of `transfer` -/

/-- Three ISZEROs behind an LT that leave a word that is not zero: the LT answered zero. -/
theorem covers_of_flag {x y : U256}
    (flag : U256.eqCheck (U256.eqCheck (U256.eqCheck (U256.ltCheck x y) 0) 0) 0 ≠ 0) :
    ¬ x < y := by
  rw [U256.eqCheck_ne_zero_iff, U256.eqCheck_eq_zero_iff] at flag
  exact U256.not_lt_of_ltCheck_eq_zero (U256.eq_of_eqCheck_ne_zero flag)

/-- **Entry 5: the two writes.** -/
theorem entry5 {z wad dst src home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_08cf_c5 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = z :: wad :: dst :: src :: home :: below)
    (hw : nd.start.state.world = W)
    (enough : wad ≤ word W ctx.recipient (slot balances src.toAddress))
    (body : ∀ x, out = some x → x.start.context = ctx →
      x.start.state.stack = Bytes.toU256 [0x01] :: below →
      Moved ctx.recipient (slot balances src.toAddress) (slot balances dst.toAddress) wad W
        x.start.state.world → Ends P x out) :
    Ends P nd out := by
  obtain ⟨M, hm⟩ : ∃ M, nd.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  unfold t_08cf_c5 at hs
  -- JUMPDEST and 18 instructions that write the source and 3 to memory, KECCAK256
  steps 20
  rw [Scratch.slot_masked] at hst
  -- PUSH1 00, DUP3, DUP3, SLOAD, SUB, SWAP3, POP, POP, DUP2, SWAP1, SSTORE
  steps 10
  refine Ends.sstore hs hc hst hm hw ?_
  intro nx mid debit hs hc hst _ hw
  drop_hidden
  obtain ⟨M, hm⟩ : ∃ M, nx.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  -- POP and 18 instructions that write the recipient and 3 to memory, KECCAK256
  steps 20
  rw [Scratch.slot_masked] at hst
  -- PUSH1 00, DUP3, DUP3, SLOAD, ADD, SWAP3, POP, POP, DUP2, SWAP1, SSTORE
  steps 10
  refine Ends.sstore hs hc hst hm hw ?_
  intro nx last credit hs hc hst _ hw
  drop_hidden
  obtain ⟨M, hm⟩ : ∃ M, nx.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  -- POP and 25 instructions that put the topics and the amount in place, LOG3
  steps 26
  refine Ends.log (topics := [_, _, _]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  -- PUSH1 01, SWAP1, POP, SWAP4, SWAP3, POP, POP, POP and the jump back
  steps 8
  refine cpsPre_ret (R := Ends P) hs hc hst hm hw ?_
  intro x returns context stack _ world
  exact body x returns context stack (world ▸ ⟨enough, mid, debit, credit⟩)

/-- **Entry 11 with the caller as the source.** -/
theorem entry11 {wad dst home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_068c_c11 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = wad :: dst :: ctx.caller.toU256 :: home :: below)
    (hw : nd.start.state.world = W)
    (body : ∀ x, out = some x → x.start.context = ctx →
      x.start.state.stack = Bytes.toU256 [0x01] :: below →
      Moved ctx.recipient (slot balances ctx.caller) (slot balances dst.toAddress) wad W
        x.start.state.world → Ends P x out) :
    Ends P nd out := by
  obtain ⟨M, hm⟩ : ∃ M, nd.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  unfold t_068c_c11 at hs
  -- JUMPDEST and 19 instructions that write the caller and 3 to memory, KECCAK256
  steps 21
  rw [Scratch.slot_masked, toAddress_toU256] at hst
  -- SLOAD, LT, ISZERO, ISZERO, ISZERO, PUSH2 06dc, JUMPI: the arm that does not jump reverts
  steps 6
  refine cpsPre_branch (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    -- PUSH1 00, DUP1, REVERT
    unfold t_06d8_c11 at hs
    steps 2
    exact Ends.revert hs
  intro nx flag hs hc hst hm hw
  drop_hidden
  have enough := U256.not_lt.mp (covers_of_flag flag)
  -- JUMPDEST, CALLER, two masks, EQ: the caller is the source, so the allowance is not asked for
  steps 12
  rw [show ∀ x : U256, U256.eqCheck x x = 1 from fun x => ite_eq_left rfl] at hst
  refine cpsPre_branchTo (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx zero
    exact absurd zero (by decide +kernel)
  intro nx g _ found hs hc hst hm hw
  drop_hidden
  cases Option.some.inj ((show cert.prog[4]? = some t_07b4_c4 from rfl).symm.trans found)
  -- entry 4: JUMPDEST, ISZERO, PUSH2 08cf, JUMPI
  unfold t_07b4_c4 at hs
  steps 3
  refine cpsPre_branchTo (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx zero
    exact absurd zero (by decide +kernel)
  intro nx g _ found hs hc hst _ hw
  cases Option.some.inj ((show cert.prog[5]? = some t_08cf_c5 from rfl).symm.trans found)
  exact entry5 hs hc hst hw (by rw [toAddress_toU256]; exact enough) fun x returns cx stack moved =>
    body x returns cx stack (by rwa [toAddress_toU256] at moved)

/-- **Entry 17, the function of `transfer`.** -/
theorem entry17 {wad dst home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_0bce_c17 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = wad :: dst :: home :: below)
    (hw : nd.start.state.world = W)
    (body : ∀ x, out = some x → x.start.context = ctx →
      x.start.state.stack = Bytes.toU256 [0x01] :: below →
      Moved ctx.recipient (slot balances ctx.caller) (slot balances dst.toAddress) wad W
        x.start.state.world → Ends P x out) :
    Ends P nd out := by
  obtain ⟨M, hm⟩ : ∃ M, nd.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  unfold t_0bce_c17 at hs
  -- JUMPDEST, PUSH1 00, PUSH2 0bdb, CALLER, DUP5, DUP5, PUSH2 068c and the call of entry 11
  steps 7
  refine Ends.enter (show cert.prog[11]? = some t_068c_c11 from rfl) hs hc hst hm hw ?_
  intro x out' hs hc hst _ hw behind
  refine entry11 hs hc hst hw fun x returns hc hst moved => ?_
  have hs := behind x returns
  obtain ⟨M, hm⟩ : ∃ M, x.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  obtain ⟨W', hw⟩ : ∃ W', x.start.state.world = W' := ⟨_, rfl⟩
  rw [hw] at moved
  show Ends P x out
  -- JUMPDEST, SWAP1, POP, SWAP3, SWAP2, POP, POP and the jump back
  unfold t_0bdb_c17 at hs
  steps 7
  refine cpsPre_ret (R := Ends P) hs hc hst hm hw ?_
  intro x returns cx stack _ world
  exact body x returns cx stack (world ▸ moved)

/-! ## The two walks from the first instruction -/

/-- **`transfer` of WETH9 moves the amount from the caller's word to the recipient's and leaves
everything else.** -/
theorem moves : Moves Weth9.code balances := by
  intro frame start output post run entered image fork size selected
  obtain ⟨tree, stack⟩ := from_start run entered image
  refine paid_of_moved ?_ ?_
  swap
  · refine Quiet.same_deletions run ?_ (plain_chain (.inl selected) tree rfl stack)
    show (Fork.ruleSet start.context.block.fork).stateGas = none
    rcases fork with fork | fork | fork | fork <;> rw [fork] <;> rfl
  refine dispatch (R := Ends fun _ post => Moved start.context.recipient (sender balances start)
      (receiver balances start) (argument start.context.calldata 36) start.state.world post.world)
    selected rfl (by decide +kernel) tree rfl stack (fun _ => rfl) rfl
    (fun _ short => absurd (Selector.not_short size selected rfl) short) ?_ output post rfl
  intro x hs hc hst hm hw
  change SFunc.RunPrefix cert x t_0370_c30 none at hs
  -- entry 30: JUMPDEST, CALLVALUE, ISZERO, PUSH2 037b, JUMPI
  unfold t_0370_c30 at hs
  steps 4
  refine cpsPre_branch (R := Ends _) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0377_c30 at hs
    steps 2
    exact Ends.revert hs
  intro nx _ hs hc hst hm hw
  -- JUMPDEST and 24 instructions that read the two arguments, the call of entry 17
  unfold t_037b_c30 at hs
  steps 25
  refine Ends.enter (show cert.prog[17]? = some t_0bce_c17 from rfl) hs hc hst hm hw ?_
  intro x out' hs hc hst _ hw behind
  refine entry17 hs hc hst hw fun x returns hc hst moved => ?_
  rw [Scratch.masked, toAddress_toU256] at moved
  have hs := behind x returns
  obtain ⟨M, hm⟩ : ∃ M, x.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  obtain ⟨W', hw⟩ : ∃ W', x.start.state.world = W' := ⟨_, rfl⟩
  rw [hw] at moved
  show Ends _ x none
  -- JUMPDEST and 21 instructions that write `true` to memory, RETURN
  unfold t_03b0_c30 at hs
  steps 22
  exact Ends.return_ hs hst hm hw fun post world => world ▸ moved

/-- **`balanceOf` of WETH9 answers with the word of the holder in the mapping at slot 3.** -/
theorem reads : Reads Weth9.code balances := by
  intro frame start output post run entered image fork size selected
  obtain ⟨tree, stack⟩ := from_start run entered image
  refine dispatch (R := Ends fun output _ => output = (start.state.storageValue
      start.context.recipient (slot balances (account start.context.calldata))).toBytes)
    selected rfl (by decide +kernel) tree rfl stack (fun _ => rfl) rfl
    (fun _ short => absurd (Selector.not_short size selected rfl) short) ?_ output post rfl
  intro x hs hc hst hm hw
  change SFunc.RunPrefix cert x t_0295_c28 none at hs
  -- entry 28: JUMPDEST, CALLVALUE, ISZERO, PUSH2 02a0, JUMPI
  unfold t_0295_c28 at hs
  steps 4
  refine cpsPre_branch (R := Ends _) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_029c_c28 at hs
    steps 2
    exact Ends.revert hs
  intro nx _ hs hc hst hm hw
  -- JUMPDEST and 16 instructions that read the argument, the call of entry 14
  unfold t_02a0_c28 at hs
  steps 17
  refine Ends.enter (show cert.prog[14]? = some t_0b18_c14 from rfl) hs hc hst hm hw ?_
  intro x out' hs hc hst hm hw behind
  -- entry 14: JUMPDEST, PUSH1 03, PUSH1 20, MSTORE, DUP1, PUSH1 00, MSTORE, PUSH1 40, PUSH1 00
  unfold t_0b18_c14 at hs
  -- and KECCAK256
  steps 10
  have pointer := Scratch.pointer_getter
    (M := start.state.memory.write (Bytes.toU256 [0x40]).toNat (Bytes.toU256 [0x60]).toBytes)
    (x := U256.and (Bytes.toU256 Scratch.mask20)
      (Bytes.toU256 (start.context.calldata.sliceD (Bytes.toU256 [0x04]).toNat 32 0)))
    (base := balances)
  rw [Memory.wordAt_write_self] at pointer
  rw [Scratch.slot_getter] at hst
  -- PUSH1 00, SWAP2, POP, SWAP1, POP, SLOAD, DUP2 and the jump back
  steps 7
  refine cpsPre_ret (R := Ends _) hs hc hst hm hw ?_
  intro x returns hc hst hm hw
  have hs := behind x returns
  show Ends _ x none
  obtain ⟨M, hm, pointer⟩ : ∃ M, x.start.state.memory.ByteEq M ∧
      M.wordAt (Bytes.toU256 [0x40]).toNat = Bytes.toU256 [0x60] := ⟨_, hm, pointer⟩
  -- JUMPDEST, PUSH1 40, MLOAD, DUP1, DUP3, DUP2, MSTORE: the word goes where the pointer says
  unfold t_02cc_c28 at hs
  steps 3
  rw [pointer] at hst
  steps 4
  -- PUSH1 20, ADD, SWAP2, POP, POP, PUSH1 40, MLOAD: the pointer again
  steps 7
  rw [Scratch.pointer_answer _ pointer (by decide +kernel)] at hst
  -- DUP1, SWAP2, SUB, SWAP1, RETURN: 32 bytes from 0x60
  steps 4
  refine Ends.return_ hs hst hm hw fun post _ => ?_
  exact Scratch.answer M (Bytes.toU256 [0x60]) _

/-- **WETH9 satisfies exact-transfer.** -/
theorem exact_transfer : ExactTransfer Weth9.code := ⟨balances, reads, moves⟩

#print axioms moves
#print axioms exact_transfer

end Weth9

-- The statement is the rule of `rules/ExactTransfer.lean` for the bytes of `weth9/Code.lean`.
example : ExactTransfer Weth9.code := Weth9.exact_transfer
