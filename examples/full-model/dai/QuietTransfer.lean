import dai.Check
import lib.Certificate
import lib.Search

/-!
# DAI satisfies quiet-transfer

`Dai.quiet_transfer : QuietTransfer Dai.code`, for the 7,904 bytes in `dai/Code.lean`.

The certificate in `dai/Cert.lean` gives the bytes as 60 trees. Lean's kernel has checked it.
The first tree, the dispatcher, has the shape that Blanc's `BinaryDispatch` knows:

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
-/

open Jaune Blanc.Lift

namespace Dai

open PccDai (cert t_0000_c0 t_002b_c0 t_00b8_c0)

/-- The certificate fits the bytes. Lean's kernel decides this in `dai/Check.lean`. -/
theorem cert_fits : Cert.check Dai.code cert = true := PccDai.cert_check

/-! ## What the kernel computes from the certificate -/

/-- The binary search of the dispatcher: what follows the four instructions that compute the
selector word. -/
def search : SFunc :=
  .next (.plain (.dup 0)) (.next (.push [0x7e, 0xce, 0xbe, 0x00] (by decide)) (.next (.plain .gt)
    (.next (.push [0x00, 0xb8] (by decide)) (.branch t_002b_c0 t_00b8_c0))))

/-- The first tree is the head of solc's dispatcher with that search. -/
theorem first : t_0000_c0 = BinaryDispatch.entry [0x01, 0x42] (by decide) search := rfl

/-- Entry 16 is where the search sends a selector that it does not know:
`JUMPDEST PUSH1 00 DUP1 REVERT`. -/
theorem unknown : cert.prog[16]? = some (.dest BinaryDispatch.reject) := rfl

/-- The entries named in `entries`, as one mark for each of the 60 entries. -/
def marks (entries : List Nat) : List Bool := (List.range 60).map entries.contains

/-- The entries that `transfer` and `transferFrom` reach: 38 and 58 with 10, 34, 4, 5, 36
and 37. -/
def reached : List Bool := marks [38, 58, 10, 34, 4, 5, 36, 37]

/-- These entries hold no call instruction and refer only to each other. -/
theorem closed : entriesOpsOk Quiet.noMessage cert.prog reached = true := by decide +kernel

/-- The two selectors of the rule, as words. -/
def selectors : List U256 :=
  [Bytes.toU256 QuietTransfer.transfer, Bytes.toU256 QuietTransfer.transferFrom]

/-- The search sends each of the two selectors to one of these entries or to REVERT, and
every other selector somewhere. -/
theorem routed :
    (BinaryDispatch.verify (fun s i => reached.getD i false || !selectors.contains s) 16 64
      search).isSome = true := by decide +kernel

/-! ## The walk through the dispatcher -/

/-- On the way from the first tree of DAI to the end of the frame no call instruction is
passed when the calldata selects `transfer` or `transferFrom`. -/
theorem no_call {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    (selected : QuietTransfer.Selected ctx.calldata)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Quiet.Spine nd none := by
  rw [first] at hs
  refine BinaryDispatch.dispatch routed unknown hs hc hst hm hw (fun _ run => Quiet.Spine.halt run) ?_
  intro i f x allowed entry run _ _ _ _
  have member : selectors.contains (BinaryDispatch.word ctx.calldata) = true := by
    rcases selected with take | take <;>
      rw [Selector.word_search take rfl (by decide +kernel)] <;> decide +kernel
  rw [member, Bool.not_true, Bool.or_false] at allowed
  exact Quiet.Spine.of_tree closed run (entry_opsOk closed allowed entry)

/-! ## The theorem -/

/-- **DAI satisfies quiet-transfer.** -/
theorem quiet_transfer : QuietTransfer Dai.code := by
  intro frame start out run entered image _ _ selected
  refine Quiet.quiet_of_spine cert_fits run entered image ?_
  intro f first tree stack memory
  cases Option.some.inj (first.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact no_call selected tree rfl stack memory rfl

#print axioms quiet_transfer

end Dai

-- The statement is the rule of `rules/QuietTransfer.lean` for the bytes of `dai/Code.lean`.
example : QuietTransfer Dai.code := Dai.quiet_transfer
