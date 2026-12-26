import dai.Check
import lib.Certificate
import lib.Selector
import lib.Route

/-!
# DAI satisfies quiet-transfer

`Dai.quiet_transfer : QuietTransfer Dai.code`, for the 7,904 bytes in `dai/Code.lean`.

The certificate in `dai/Cert.lean` gives the bytes as 60 trees. Lean's kernel has checked it.
The proof walks the first tree, the dispatcher:

1. Eight instructions up to the branch on the ether of the message. DAI takes no ether: with
   a value that is not zero the dispatcher goes on in three instructions that end with REVERT.
2. Seven instructions up to the branch on the calldata size. With fewer than four bytes the
   dispatcher goes on in four instructions that end with REVERT. DAI has no fallback.
3. Four instructions that compute the selector word. It is the first four calldata bytes.
4. The comparisons, a binary search. They send `a9059cbb` to entry 38 and `23b872dd` to
   entry 58, and every selector that the search does not know to REVERT.
5. From entry 38 the trees refer to entries 10, 34, 4, 5, 36 and 37. From entry 58 they refer
   to 34, 4, 5, 36 and 37. None of these holds a call instruction. The one call instruction
   of DAI, a STATICCALL of the precompiled contract for signatures, is in entry 18, the body of
   `permit`. Only entry 45, the wrapper of `permit`, refers to it.

`Dai.dispatch` is the walk through 1 to 4 for any property that Blanc's walking lemmas carry.
The proof of exact-transfer uses it again.
-/

open Jaune Blanc.Lift

namespace Dai

open PccDai (cert t_0000_c0 t_000c_c0 t_0010_c0 t_001a_c0 t_0142_c0)

/-- The certificate fits the bytes. Lean's kernel decides this in `dai/Check.lean`. -/
theorem cert_fits : Cert.check Dai.code cert = true := PccDai.cert_check

/-! ## What the kernel computes from the certificate -/

/-- The entries that `transfer` and `transferFrom` reach: 38 and 58 with 10, 34, 4, 5, 36
and 37. -/
def reached : List Nat := [38, 58, 10, 34, 4, 5, 36, 37]

/-- These entries hold no call instruction and no SELFDESTRUCT, and refer only to each other. -/
theorem reached_plain : Region.closed Quiet.plain cert reached = true := by decide +kernel

/-- Nor do the two trees of the dispatcher that revert. -/
theorem rejects_plain : Region.admits Quiet.plain reached t_000c_c0 = true ∧
    Region.admits Quiet.plain reached t_0142_c0 = true := by decide +kernel

/-- The comparisons of the dispatcher, behind the four instructions that compute the selector
word. -/
abbrev comparisons : SFunc := Selector.skip 4 t_001a_c0

/-- The comparisons send `a9059cbb` and `23b872dd` to trees that are plain, too. -/
theorem selected_plain : ∀ sel ∈ [QuietTransfer.transfer, QuietTransfer.transferFrom],
    Region.admits Quiet.plain reached (Selector.follow cert (Bytes.toU256 sel) comparisons) =
      true := by
  decide +kernel

/-! ## The walk through the dispatcher -/

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
  {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}

/-- The walk from the first tree of DAI: a call with ether and calldata shorter than four bytes
go to trees that revert, and other calldata to the tree that the comparisons send its first
four bytes to. -/
theorem dispatch {sel : Bytes} (take : ctx.calldata.take 4 = sel) (four : sel.length = 4)
    (small : (Bytes.toU256 sel).toNat < 2 ^ 32)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (paid : ∀ x, SFunc.RunPrefix cert x t_000c_c0 none → R x none)
    (short : ∀ x, SFunc.RunPrefix cert x t_0142_c0 none → R x none)
    (body : ∀ x, SFunc.RunPrefix cert x
        (Selector.follow cert (Bytes.toU256 sel) comparisons) none → x.start.context = ctx →
      x.start.state.stack = [Bytes.toU256 sel] →
      x.start.state.memory.ByteEq
        (M.write (Bytes.toU256 [0x40]).toNat (Bytes.toU256 [0x80]).toBytes) →
      x.start.state.world = W → R x none) : R nd none := by
  -- PUSH1 80, PUSH1 40, MSTORE, CALLVALUE, DUP1, ISZERO, PUSH2 0010, JUMPI
  unfold t_0000_c0 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · exact fun x _ run _ _ _ _ => paid x run
  · -- JUMPDEST, POP, PUSH1 04, CALLDATASIZE, LT, PUSH2 0142, JUMPI
    intro nx _ hs hc hst hm hw
    unfold t_0010_c0 at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · -- PUSH1 00, CALLDATALOAD, PUSH1 e0, SHR
      intro nx _ hs hc hst hm hw
      unfold t_001a_c0 at hs
      iterate 4 step_spine_input
      rw [Selector.word_shr take four small] at hst
      exact Selector.arrive (t := comparisons) hs hc hst hm hw body
    · exact fun x _ run _ _ _ _ => short x run

/-- From the first tree of DAI to the end of the frame every instruction is plain when the
calldata selects `transfer` or `transferFrom`. -/
theorem plain_chain (selected : QuietTransfer.Selected ctx.calldata)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) : Quiet.Chain nd none := by
  rcases selected with take | take <;>
    exact dispatch take rfl (by decide +kernel) hs hc hst (fun _ => rfl) rfl
      (fun _ => Quiet.Chain.of_region reached_plain rejects_plain.1)
      (fun _ => Quiet.Chain.of_region reached_plain rejects_plain.2)
      fun _ run _ _ _ _ => Quiet.Chain.of_region reached_plain
        (selected_plain _ (by simp only [List.mem_cons, true_or, or_true])) run

/-! ## The theorem -/

/-- Every execution of a frame for the bytes of DAI is a walk from the first tree, with an
empty stack. -/
theorem from_start {frame : Frame} {start : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run start (.exit out)) (entered : enter frame = .run start)
    (image : start.context.code = Dai.code) :
    SFunc.RunPrefix cert ⟨start, out, run⟩ t_0000_c0 none ∧ start.state.stack = [] := by
  obtain ⟨pc, -, stack, -⟩ := Frame.start_of_enter entered
  obtain ⟨f, first, tree⟩ := lift_prefix_spine cert_fits image pc run
  cases Option.some.inj (first.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact ⟨tree, stack⟩

/-- **DAI satisfies quiet-transfer.** -/
theorem quiet_transfer : QuietTransfer Dai.code := by
  intro frame start out run entered image _ _ selected
  obtain ⟨tree, stack⟩ := from_start run entered image
  exact Quiet.no_calls run (plain_chain selected tree rfl stack)

#print axioms quiet_transfer

end Dai

-- The statement is the rule of `rules/QuietTransfer.lean` for the bytes of `dai/Code.lean`.
example : QuietTransfer Dai.code := Dai.quiet_transfer
