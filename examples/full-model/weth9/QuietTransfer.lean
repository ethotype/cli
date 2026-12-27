import weth9.Check
import kit.Certificate
import kit.Selector
import kit.Route

/-!
# WETH9 satisfies quiet-transfer

`Weth9.quiet_transfer : QuietTransfer Weth9.code`, for the 3,124 bytes in `weth9/Code.lean`.

The certificate in `weth9/Cert.lean` gives the bytes as 33 trees. Lean's kernel has checked
it. The proof walks the first tree, the dispatcher:

1. Eight instructions up to the branch on the calldata size. With fewer than four bytes the
   dispatcher calls entry 18, the fallback. Entry 18 holds no call instruction.
2. Seven instructions that compute the selector word. It is the first four calldata bytes.
3. The comparisons. They send `a9059cbb` to entry 30 and `23b872dd` to entry 25.
4. From entry 30 the trees refer to entries 17, 11, 4 and 5. From entry 25 they refer to
   11, 4 and 5. None of these holds a call instruction. The one call instruction of WETH9
   is in entry 12, the body of `withdraw`.

`Weth9.dispatch` is the walk through 1 to 3 for any property that Blanc's walking lemmas carry.
The proof of exact-transfer uses it again.
-/

open Jaune Blanc.Lift

namespace Weth9

open PccWeth9 (cert t_0000_c0 t_000d_c0 t_00af_c0)

/-- The certificate fits the bytes. Lean's kernel decides this in `weth9/Check.lean`. -/
theorem cert_fits : Cert.check Weth9.code cert = true := PccWeth9.cert_check

/-! ## What the kernel computes from the certificate -/

/-- The entries that the walk can reach: the fallback, `transfer` and `transferFrom` with what
they refer to. -/
def reached : List Nat := [18, 30, 25, 17, 11, 4, 5]

/-- These entries hold no call instruction and no SELFDESTRUCT, and refer only to each other. -/
theorem reached_plain : Region.closed Quiet.plain cert reached = true := by decide +kernel

/-- The dispatcher's arm for short calldata: the fallback. -/
theorem fallback_plain : Region.admits Quiet.plain reached t_00af_c0 = true := by decide +kernel

/-- The comparisons of the dispatcher, behind the seven instructions that compute the selector
word. -/
abbrev comparisons : SFunc := Selector.skip 7 t_000d_c0

/-- The comparisons send `a9059cbb` and `23b872dd` to trees that are plain, too. -/
theorem selected_plain : ∀ sel ∈ [QuietTransfer.transfer, QuietTransfer.transferFrom],
    Region.admits Quiet.plain reached (Selector.follow cert (Bytes.toU256 sel) comparisons) =
      true := by
  decide +kernel

/-! ## The walk through the dispatcher -/

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
  {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}

/-- The walk from the first tree of WETH9: calldata shorter than four bytes goes to the
fallback, and other calldata to the tree that the comparisons send its first four bytes to. The
word at 0x40 of the memory is then the free memory pointer of solc, 0x60. -/
theorem dispatch {sel : Bytes} (take : ctx.calldata.take 4 = sel) (four : sel.length = 4)
    (small : (Bytes.toU256 sel).toNat < 2 ^ 32)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (short : ∀ x, U256.ltCheck (Nat.toU256 ctx.calldata.length) (Bytes.toU256 [0x04]) ≠ 0 →
      SFunc.RunPrefix cert x t_00af_c0 none → R x none)
    (body : ∀ x, SFunc.RunPrefix cert x
        (Selector.follow cert (Bytes.toU256 sel) comparisons) none → x.start.context = ctx →
      x.start.state.stack = [Bytes.toU256 sel] → x.start.state.memory.ByteEq
        (M.write (Bytes.toU256 [0x40]).toNat (Bytes.toU256 [0x60]).toBytes) →
      x.start.state.world = W → R x none) : R nd none := by
  -- PUSH1 60, PUSH1 40, MSTORE, PUSH1 04, CALLDATASIZE, LT, PUSH2 00af, JUMPI
  unfold t_0000_c0 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · -- PUSH1 00, CALLDATALOAD, PUSH29 0100…00, SWAP1, DIV, PUSH4 ffffffff, AND
    intro nx _ hs hc hst hm hw
    unfold t_000d_c0 at hs
    iterate 7 step_spine_input
    rw [Selector.word_div take four small] at hst
    exact Selector.arrive (t := comparisons) hs hc hst hm hw fun x run cx st mem w =>
      body x run cx st mem w
  · exact fun x less run _ _ _ _ => short x less run

/-- From the first tree of WETH9 to the end of the frame every instruction is plain when the
calldata selects `transfer` or `transferFrom`. -/
theorem plain_chain (selected : QuietTransfer.Selected ctx.calldata)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) : Quiet.Chain nd none := by
  rcases selected with take | take <;>
    exact dispatch take rfl (by decide +kernel) hs hc hst (fun _ => rfl) rfl
      (fun _ _ => Quiet.Chain.of_region reached_plain fallback_plain)
      fun _ run _ _ _ _ => Quiet.Chain.of_region reached_plain
        (selected_plain _ (by simp only [List.mem_cons, true_or, or_true])) run

/-! ## The theorem -/

/-- Every execution of a frame for the bytes of WETH9 is a walk from the first tree, with an
empty stack. -/
theorem from_start {frame : Frame} {start : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run start (.exit out)) (entered : enter frame = .run start)
    (image : start.context.code = Weth9.code) :
    SFunc.RunPrefix cert ⟨start, out, run⟩ t_0000_c0 none ∧ start.state.stack = [] := by
  obtain ⟨pc, -, stack, -⟩ := Frame.start_of_enter entered
  obtain ⟨f, first, tree⟩ := lift_prefix_spine cert_fits image pc run
  cases Option.some.inj (first.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact ⟨tree, stack⟩

/-- **WETH9 satisfies quiet-transfer.** -/
theorem quiet_transfer : QuietTransfer Weth9.code := by
  intro frame start out run entered image _ _ selected
  obtain ⟨tree, stack⟩ := from_start run entered image
  exact Quiet.no_calls run (plain_chain selected tree rfl stack)

#print axioms quiet_transfer

end Weth9

-- The statement is the rule of `rules/QuietTransfer.lean` for the bytes of `weth9/Code.lean`.
example : QuietTransfer Weth9.code := Weth9.quiet_transfer
