import weth9.Check
import lib.Certificate
import lib.Selector
import lib.Route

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
-/

open Jaune Blanc.Lift

namespace Weth9

open PccWeth9 (cert t_0000_c0 t_000d_c0 t_0041_c0 t_00af_c0)

/-- The certificate fits the bytes. Lean's kernel decides this in `weth9/Check.lean`. -/
theorem cert_fits : Cert.check Weth9.code cert = true := PccWeth9.cert_check

/-! ## What the kernel computes from the certificate -/

/-- The entries named in `entries`, as one mark for each of the 33 entries. -/
def marks (entries : List Nat) : List Bool := (List.range 33).map entries.contains

/-- The fallback: entry 18 holds no call instruction and refers to no entry. -/
theorem fallback_closed : entriesOpsOk Quiet.noMessage cert.prog (marks [18]) = true := by
  decide +kernel

/-- The dispatcher's arm for short calldata holds no call instruction and refers to
entry 18 only. -/
theorem fallback_arm : t_00af_c0.opsOk Quiet.noMessage (marks [18]) = true := by decide +kernel

/-- `transfer`: entries 30, 17, 11, 4 and 5 hold no call instruction and refer only to each
other. -/
theorem transfer_closed :
    entriesOpsOk Quiet.noMessage cert.prog (marks [30, 17, 11, 4, 5]) = true := by
  decide +kernel

/-- `transferFrom`: entries 25, 11, 4 and 5 hold no call instruction and refer only to each
other. -/
theorem transferFrom_closed :
    entriesOpsOk Quiet.noMessage cert.prog (marks [25, 11, 4, 5]) = true := by
  decide +kernel

/-- The comparisons of the dispatcher send `a9059cbb` to entry 30. -/
theorem transfer_route :
    (Selector.route (Bytes.toU256 QuietTransfer.transfer) 30 t_0041_c0).isSome = true := by
  decide +kernel

/-- The comparisons of the dispatcher send `23b872dd` to entry 25. -/
theorem transferFrom_route :
    (Selector.route (Bytes.toU256 QuietTransfer.transferFrom) 25 t_0041_c0).isSome = true := by
  decide +kernel

/-! ## The walk through the dispatcher -/

/-- On the way from the first tree of WETH9 to the end of the frame no call instruction is
passed when the calldata selects `transfer` or `transferFrom`. -/
theorem no_call {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    (selected : QuietTransfer.Selected ctx.calldata)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Quiet.Spine nd none := by
  -- PUSH1 60, PUSH1 40, MSTORE, PUSH1 04, CALLDATASIZE, LT, PUSH2 00af, JUMPI
  unfold t_0000_c0 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · -- PUSH1 00, CALLDATALOAD, PUSH29 0100…00, SWAP1, DIV, PUSH4 ffffffff, AND
    intro nx _ hs hc hst hm hw
    unfold t_000d_c0 at hs
    iterate 7 step_spine_input
    -- DUP1, PUSH4 06fdde03, EQ, PUSH2 00b9, JUMPI: `name()`, not selected
    repeat step_spine_input
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      rcases selected with take | take
      · rw [Selector.word_div take rfl (by decide +kernel)] at hst
        refine ((Selector.route _ 30 t_0041_c0).get transfer_route).down.enter
          hs hc hst hm hw ?_
        intro f x entry run _ _ _ _
        exact Quiet.Spine.of_tree transfer_closed run
          (entry_opsOk transfer_closed (by decide +kernel) entry)
      · rw [Selector.word_div take rfl (by decide +kernel)] at hst
        refine ((Selector.route _ 25 t_0041_c0).get transferFrom_route).down.enter
          hs hc hst hm hw ?_
        intro f x entry run _ _ _ _
        exact Quiet.Spine.of_tree transferFrom_closed run
          (entry_opsOk transferFrom_closed (by decide +kernel) entry)
    · intro nx g nonzero _ _ _ _ _ _
      rcases selected with take | take <;>
        rw [Selector.word_div take rfl (by decide +kernel)] at nonzero <;>
        exact absurd (U256.eqCheck_ne_zero_iff.mp nonzero) (by decide +kernel)
  · -- calldata shorter than four bytes: the fallback
    intro nx _ hs _ _ _ _
    exact Quiet.Spine.of_tree fallback_closed hs fallback_arm

/-! ## The theorem -/

/-- **WETH9 satisfies quiet-transfer.** -/
theorem quiet_transfer : QuietTransfer Weth9.code := by
  intro frame start out run entered image _ _ selected
  refine Quiet.quiet_of_spine cert_fits run entered image ?_
  intro f first tree stack memory
  cases Option.some.inj (first.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact no_call selected tree rfl stack memory rfl

#print axioms quiet_transfer

end Weth9

-- The statement is the rule of `rules/QuietTransfer.lean` for the bytes of `weth9/Code.lean`.
example : QuietTransfer Weth9.code := Weth9.quiet_transfer
