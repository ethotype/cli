import dai.QuietTransfer
import kit.Ends
import kit.Paid
import kit.Scratch
import kit.Walk

/-!
# DAI satisfies exact-transfer

`Dai.exact_transfer : ExactTransfer Dai.code`, with the mapping at slot 2.

The proof walks the lifted program of `dai/Cert.lean`. The comments in the walks name the
instructions. Two walks go from the first instruction to the RETURN:

* `reads`: the dispatcher, entry 54, and entry 29, the getter of `balanceOf`. The getter hashes
  the masked argument and 2 to a key and loads the word there. Entry 54 returns the word.
* `moves`: the dispatcher, entry 38, entry 10, which is the function of `transfer`, and
  entry 34, which is `transferFrom` with the caller as the source. Entry 34 has the `require`
  on the balance. It then asks whether the source is the caller. It is, so the arm that
  lowers an allowance does not run. Entries 4 and 5 hold the rest: the two writes and the log.

DAI adds and subtracts with a check: entries 36 and 37 revert when the result wraps. The proof
does not need the check. It takes from them that they leave the difference and the sum.

The property that a walk carries is `Ends P` of `kit/Ends.lean`: if the frame ends without an
error, then `P`. The arms that revert or run out of gas are done with it at once.
-/

open Jaune Blanc.Lift

namespace Dai

open PccDai ExactTransfer Storage

/-- The slot of `balanceOf` in DAI. -/
abbrev balances : U256 := Bytes.toU256 [0x02]

variable {P : Bytes → Frame.State → Prop} {nd : Frame.Run.Node} {out : Option Frame.Run.Node}
  {ctx : CallContext} {M : Memory} {W : World}

/-! ## Entries 36 and 37: `sub` and `add` -/

/-- **Entry 36, `sub`**, leaves `x - y` on the stack and changes nothing else. -/
theorem entry36 {y x home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_1e77_c36 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = y :: x :: home :: below)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ mid, out = some mid → mid.start.context = ctx →
      mid.start.state.stack = (x - y) :: below → mid.start.state.memory.ByteEq M →
      mid.start.state.world = W → Ends P mid out) : Ends P nd out := by
  -- JUMPDEST, PUSH1 00, DUP3, DUP3, DUP5, SUB, SWAP2, POP, DUP2, GT, ISZERO, PUSH2 1e8b, JUMPI
  unfold t_1e77_c36 at hs
  steps 12
  refine cpsPre_branch (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_1e87_c36 at hs
    steps 2
    exact Ends.revert hs
  intro nx _ hs hc hst hm hw
  -- JUMPDEST, SWAP3, SWAP2, POP, POP and the jump back
  unfold t_1e8b_c36 at hs
  steps 5
  exact cpsPre_ret (R := Ends P) hs hc hst hm hw body

/-- **Entry 37, `add`**, leaves `x + y` on the stack and changes nothing else. -/
theorem entry37 {y x home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_1e91_c37 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = y :: x :: home :: below)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (body : ∀ mid, out = some mid → mid.start.context = ctx →
      mid.start.state.stack = (x + y) :: below → mid.start.state.memory.ByteEq M →
      mid.start.state.world = W → Ends P mid out) : Ends P nd out := by
  -- JUMPDEST, PUSH1 00, DUP3, DUP3, DUP5, ADD, SWAP2, POP, DUP2, LT, ISZERO, PUSH2 1ea5, JUMPI
  unfold t_1e91_c37 at hs
  steps 12
  refine cpsPre_branch (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_1ea1_c37 at hs
    steps 2
    exact Ends.revert hs
  intro nx _ hs hc hst hm hw
  -- JUMPDEST, SWAP3, SWAP2, POP, POP and the jump back
  unfold t_1ea5_c37 at hs
  steps 5
  exact cpsPre_ret (R := Ends P) hs hc hst hm hw body

/-! ## The function of `transfer` -/

/-- **Entry 5: the two writes.** The stack holds a word that is dropped, the amount, the
recipient, the source and the place to return to. -/
theorem entry5 {z wad dst src home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_0db2_c5 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = z :: wad :: dst :: src :: home :: below)
    (hw : nd.start.state.world = W)
    (enough : wad ≤ word W ctx.recipient (slot balances src.toAddress))
    (body : ∀ x, out = some x → x.start.context = ctx →
      x.start.state.stack = Bytes.toU256 [0x01] :: below →
      Moved ctx.recipient (slot balances src.toAddress) (slot balances dst.toAddress) wad W
        x.start.state.world → Ends P x out) :
    Ends P nd out := by
  obtain ⟨M, hm⟩ : ∃ M, nd.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  unfold t_0db2_c5 at hs
  -- JUMPDEST, PUSH2 0dfb and 17 instructions that write the source and 2 to memory, KECCAK256
  steps 20
  rw [Scratch.slot_masked] at hst
  -- SLOAD, DUP4, PUSH2 1e77 and the call of entry 36: the source's word minus the amount
  steps 3
  refine Ends.enter (show cert.prog[36]? = some t_1e77_c36 from rfl) hs hc hst hm hw ?_
  intro x mid hs hc hst hm hw behind
  refine entry36 hs hc hst hm hw fun x returns hc hst _ hw => ?_
  have hs := behind x returns
  obtain ⟨M, hm⟩ : ∃ M, x.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  show Ends P x out
  drop_hidden
  -- JUMPDEST and 17 instructions that write the source and 2 to memory, KECCAK256
  unfold t_0dfb_c5 at hs
  steps 19
  rw [Scratch.slot_masked] at hst
  -- DUP2, SWAP1, SSTORE
  steps 2
  refine Ends.sstore hs hc hst hm hw ?_
  intro nx mid debit hs hc hst _ hw
  drop_hidden
  obtain ⟨M, hm⟩ : ∃ M, nx.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  -- POP, PUSH2 0e87 and 17 instructions that write the recipient and 2 to memory, KECCAK256
  steps 20
  rw [Scratch.slot_masked] at hst
  -- SLOAD, DUP4, PUSH2 1e91 and the call of entry 37: the recipient's word plus the amount
  steps 3
  refine Ends.enter (show cert.prog[37]? = some t_1e91_c37 from rfl) hs hc hst hm hw ?_
  intro x _ hs hc hst hm hw behind
  refine entry37 hs hc hst hm hw fun x returns hc hst _ hw => ?_
  have hs := behind x returns
  obtain ⟨M, hm⟩ : ∃ M, x.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  show Ends P x out
  drop_hidden
  -- JUMPDEST and 17 instructions that write the recipient and 2 to memory, KECCAK256
  unfold t_0e87_c5 at hs
  steps 19
  rw [Scratch.slot_masked] at hst
  -- DUP2, SWAP1, SSTORE
  steps 2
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
  intro x returns cx stack _ world
  exact body x returns cx stack (world ▸ ⟨enough, mid, debit, credit⟩)

/-- **Entry 34 with the caller as the source.** If the frame does not fail, the caller's word
covers the amount, and the rest is entry 5. -/
theorem entry34 {wad dst home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_0a25_c34 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = wad :: dst :: ctx.caller.toU256 :: home :: below)
    (hw : nd.start.state.world = W)
    (body : ∀ x, out = some x → x.start.context = ctx →
      x.start.state.stack = Bytes.toU256 [0x01] :: below →
      Moved ctx.recipient (slot balances ctx.caller) (slot balances dst.toAddress) wad W
        x.start.state.world → Ends P x out) :
    Ends P nd out := by
  obtain ⟨M, hm⟩ : ∃ M, nd.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  unfold t_0a25_c34 at hs
  -- JUMPDEST and 19 instructions that write the caller and 2 to memory, KECCAK256
  steps 21
  rw [Scratch.slot_masked, toAddress_toU256] at hst
  -- SLOAD, LT, ISZERO, PUSH2 0adc, JUMPI: the arm that does not jump reverts with a text
  steps 4
  refine cpsPre_branch (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0a6f_c34 at hs
    steps 37
    exact Ends.revert hs
  intro nx flag hs hc hst hm hw
  drop_hidden
  have enough := U256.not_lt.mp (U256.not_lt_of_ltCheck_eq_zero (U256.eq_of_eqCheck_ne_zero flag))
  -- JUMPDEST, CALLER, two masks, EQ: the caller is the source, so the allowance is not asked for
  unfold t_0adc_c34 at hs
  steps 12
  rw [show ∀ x : U256, U256.eqCheck x x = 1 from fun x => ite_eq_left rfl] at hst
  refine cpsPre_branchTo (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx zero
    exact absurd zero (by decide +kernel)
  intro nx g _ found hs hc hst hm hw
  drop_hidden
  cases Option.some.inj ((show cert.prog[4]? = some t_0bb4_c4 from rfl).symm.trans found)
  -- entry 4: JUMPDEST, ISZERO, PUSH2 0db2, JUMPI
  unfold t_0bb4_c4 at hs
  steps 3
  refine cpsPre_branchTo (R := Ends P) hs hc hst hm hw ?_ ?_
  · intro nx zero
    exact absurd zero (by decide +kernel)
  intro nx g _ found hs hc hst _ hw
  cases Option.some.inj ((show cert.prog[5]? = some t_0db2_c5 from rfl).symm.trans found)
  exact entry5 hs hc hst hw (by rw [toAddress_toU256]; exact enough) fun x returns cx stack moved =>
    body x returns cx stack (by rwa [toAddress_toU256] at moved)

/-- **Entry 10, the function of `transfer`.** -/
theorem entry10 {wad dst home : U256} {below : List U256}
    (hs : SFunc.RunPrefix cert nd t_1df4_c10 out) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = wad :: dst :: home :: below)
    (hw : nd.start.state.world = W)
    (body : ∀ x, out = some x → x.start.context = ctx →
      x.start.state.stack = Bytes.toU256 [0x01] :: below →
      Moved ctx.recipient (slot balances ctx.caller) (slot balances dst.toAddress) wad W
        x.start.state.world → Ends P x out) :
    Ends P nd out := by
  obtain ⟨M, hm⟩ : ∃ M, nd.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  unfold t_1df4_c10 at hs
  -- JUMPDEST, PUSH1 00, PUSH2 1e01, CALLER, DUP5, DUP5, PUSH2 0a25 and the call of entry 34
  steps 7
  refine Ends.enter (show cert.prog[34]? = some t_0a25_c34 from rfl) hs hc hst hm hw ?_
  intro x out' hs hc hst _ hw behind
  refine entry34 hs hc hst hw fun x returns hc hst moved => ?_
  have hs := behind x returns
  obtain ⟨M, hm⟩ : ∃ M, x.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  obtain ⟨W', hw⟩ : ∃ W', x.start.state.world = W' := ⟨_, rfl⟩
  rw [hw] at moved
  show Ends P x out
  -- JUMPDEST, SWAP1, POP, SWAP3, SWAP2, POP, POP and the jump back
  unfold t_1e01_c10 at hs
  steps 7
  refine cpsPre_ret (R := Ends P) hs hc hst hm hw ?_
  intro x returns cx stack _ world
  exact body x returns cx stack (world ▸ moved)

/-! ## The two walks from the first instruction -/

/-- A call with ether, or with calldata shorter than four bytes, reverts. -/
theorem rejects : Region.admits Ends.fails [] t_000c_c0 = true ∧
    Region.admits Ends.fails [] t_0142_c0 = true := by decide +kernel

/-- **`transfer` of DAI moves the amount from the caller's word to the recipient's and leaves
everything else.** -/
theorem moves : Moves Dai.code balances := by
  intro frame start output post run entered image fork _ selected
  obtain ⟨tree, stack⟩ := from_start run entered image
  refine paid_of_moved ?_ ?_
  swap
  · refine Quiet.same_deletions run ?_ (plain_chain (.inl selected) tree rfl stack)
    show (Fork.ruleSet start.context.block.fork).stateGas = none
    rcases fork with fork | fork | fork | fork <;> rw [fork] <;> rfl
  refine dispatch (R := Ends fun _ post => Moved start.context.recipient (sender balances start)
      (receiver balances start) (argument start.context.calldata 36) start.state.world post.world)
    selected rfl (by decide +kernel) tree rfl stack (fun _ => rfl) rfl
    (fun _ => Ends.dead (entries := []) rfl rejects.1)
    (fun _ => Ends.dead (entries := []) rfl rejects.2) ?_ output post rfl
  intro x hs hc hst hm hw
  change SFunc.RunPrefix cert x t_06b4_c38 none at hs
  -- entry 38: JUMPDEST, PUSH2 0700, PUSH1 04, DUP1, CALLDATASIZE, SUB, PUSH1 40, DUP2, LT,
  -- ISZERO, PUSH2 06ca, JUMPI: the arm that does not jump reverts
  unfold t_06b4_c38 at hs
  steps 11
  refine cpsPre_branch (R := Ends _) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_06c6_c38 at hs
    steps 2
    exact Ends.revert hs
  intro nx _ hs hc hst hm hw
  -- JUMPDEST and 28 instructions that read the two arguments, the call of entry 10
  unfold t_06ca_c38 at hs
  steps 29
  refine Ends.enter (show cert.prog[10]? = some t_1df4_c10 from rfl) hs hc hst hm hw ?_
  intro x out' hs hc hst _ hw behind
  refine entry10 hs hc hst hw fun x returns hc hst moved => ?_
  rw [Scratch.masked, toAddress_toU256] at moved
  have hs := behind x returns
  obtain ⟨M, hm⟩ : ∃ M, x.start.state.memory.ByteEq M := ⟨_, fun _ => rfl⟩
  obtain ⟨W', hw⟩ : ∃ W', x.start.state.world = W' := ⟨_, rfl⟩
  rw [hw] at moved
  show Ends _ x none
  -- JUMPDEST and 21 instructions that write `true` to memory, RETURN
  unfold t_0700_c38 at hs
  steps 22
  exact Ends.return_ hs hst hm hw fun post world => world ▸ moved

/-- **`balanceOf` of DAI answers with the word of the holder in the mapping at slot 2.** -/
theorem reads : Reads Dai.code balances := by
  intro frame start output post run entered image fork _ selected
  obtain ⟨tree, stack⟩ := from_start run entered image
  refine dispatch (R := Ends fun output _ => output = (start.state.storageValue
      start.context.recipient (slot balances (account start.context.calldata))).toBytes)
    selected rfl (by decide +kernel) tree rfl stack (fun _ => rfl) rfl
    (fun _ => Ends.dead (entries := []) rfl rejects.1)
    (fun _ => Ends.dead (entries := []) rfl rejects.2) ?_ output post rfl
  intro x hs hc hst hm hw
  change SFunc.RunPrefix cert x t_0449_c54 none at hs
  -- entry 54: JUMPDEST, PUSH2 048b, PUSH1 04, DUP1, CALLDATASIZE, SUB, PUSH1 20, DUP2, LT,
  -- ISZERO, PUSH2 045f, JUMPI: the arm that does not jump reverts
  unfold t_0449_c54 at hs
  steps 11
  refine cpsPre_branch (R := Ends _) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_045b_c54 at hs
    steps 2
    exact Ends.revert hs
  intro nx _ hs hc hst hm hw
  -- JUMPDEST and 19 instructions that read the argument, the call of entry 29
  unfold t_045f_c54 at hs
  steps 20
  refine Ends.enter (show cert.prog[29]? = some t_128f_c29 from rfl) hs hc hst hm hw ?_
  intro x out' hs hc hst hm hw behind
  -- entry 29: JUMPDEST, PUSH1 02, PUSH1 20, MSTORE, DUP1, PUSH1 00, MSTORE, PUSH1 40, PUSH1 00,
  -- KECCAK256
  unfold t_128f_c29 at hs
  steps 10
  have pointer := Scratch.pointer_getter
    (M := start.state.memory.write (Bytes.toU256 [0x40]).toNat (Bytes.toU256 [0x80]).toBytes)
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
      M.wordAt (Bytes.toU256 [0x40]).toNat = Bytes.toU256 [0x80] := ⟨_, hm, pointer⟩
  -- JUMPDEST, PUSH1 40, MLOAD, DUP1, DUP3, DUP2, MSTORE: the word goes where the pointer says
  unfold t_048b_c54 at hs
  steps 3
  rw [pointer] at hst
  steps 4
  -- PUSH1 20, ADD, SWAP2, POP, POP, PUSH1 40, MLOAD: the pointer again
  steps 7
  rw [Scratch.pointer_answer _ pointer (by decide +kernel)] at hst
  -- DUP1, SWAP2, SUB, SWAP1, RETURN: 32 bytes from 0x80
  steps 4
  refine Ends.return_ hs hst hm hw fun post _ => ?_
  exact Scratch.answer M (Bytes.toU256 [0x80]) _

/-- **DAI satisfies exact-transfer.** -/
theorem exact_transfer : ExactTransfer Dai.code := ⟨balances, reads, moves⟩

#print axioms exact_transfer

end Dai

-- The statement is the rule of `rules/ExactTransfer.lean` for the bytes of `dai/Code.lean`.
example : ExactTransfer Dai.code := Dai.exact_transfer
