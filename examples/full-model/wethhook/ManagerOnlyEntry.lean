import wethhook.Lifted
import rules.ManagerOnlyEntry
import kit.Certificate
import kit.Ends
import kit.Selector
import kit.Route
import Blanc.Chain.AddrWords

/-!
# WETHHook satisfies manager-only-entry

`Wethhook.manager_only_entry : ManagerOnlyEntry Wethhook.code manager` for the pool manager of Ethereum mainnet,
and for the 6,257 bytes in `wethhook/Code.lean`: every successful call of one of the ten callbacks of `IHooks` has
`0x000000000004444c5dc75cB358380D2e3dE08A90` as caller.

The certificate in `wethhook/Cert.lean` gives the bytes as 54 trees. Lean's kernel has checked
it. Every execution is a walk through these trees from the first one, the dispatcher
(`Wethhook.lifted_prefix`). The proof carries one property along that walk, `Guarded`: if the
frame ends without an error, the caller is the manager.

The walk:

1. Ten instructions up to the branch on the calldata size. Selected calldata has four bytes
   or more and, by the bound of the rule, fewer than 2^256, so the walk goes to the selector.
2. Thirteen instructions that compute the selector word and compare it with `0bc6bffc`,
   which is none of the ten selectors, and a POP.
3. The comparisons. They send nine of the ten selectors to the entry of a wrapper, and
   `afterDonate` to a tree of the dispatcher itself.
4. Eight callbacks end there: the trees they are sent to end only with REVERT and refer only
   to trees that do (`dead`). No frame that comes to one ends without an error, so the rule
   asks nothing of their caller.
5. `beforeInitialize` and `beforeSwap` can succeed. Their wrappers check the value and the
   size of the calldata and call decoders. Every side branch reverts and every decoder
   returns or reverts, so the walk reaches the comparison of the caller. Its branch for
   another caller reverts, and on the other branch the caller is the manager.

The proof does not look at what `beforeSwap` does after the comparison.
-/

open Jaune Blanc Blanc.Lift Blanc.Chain

namespace Wethhook

open PccWethhook

/-- Uniswap v4's pool manager on Ethereum mainnet, `0x000000000004444c5dc75cB358380D2e3dE08A90`. -/
def mainnetManager : Nat := 0x000000000004444c5dc75cB358380D2e3dE08A90

/-- If the frame ends without an error, `caller` is the manager. -/
abbrev Guarded (caller : Address) : Frame.Run.Node → Option Frame.Run.Node → Prop :=
  Ends fun _ _ => caller.toNat = mainnetManager

/-! ## What the kernel computes from the certificate -/

/-- The wrappers of eight callbacks, the decoders, and every entry they refer to. -/
def dead : List Nat := [2, 3, 5, 6, 18, 25, 26, 27, 28, 29, 33, 42, 43, 47, 48, 49]

/-- No tree of these entries ends with STOP, RETURN or SELFDESTRUCT, and they refer only to
each other. -/
theorem dead_closed : Region.closed Ends.fails cert dead = true := by decide +kernel

/-- The same for the two trees inside the wrappers that answer a call with value, malformed
calldata or another caller, and for the body of `afterDonate`. -/
theorem dead_trees : Region.admits Ends.fails dead t_0cb9_c45 = true ∧
    Region.admits Ends.fails dead t_03ff_c53 = true ∧
    Region.admits Ends.fails dead t_00d5_c0 = true := by decide +kernel

variable {caller : Address} {nd : Frame.Run.Node}

/-- A walk from an entry of `dead`. -/
theorem dead_entry {j : Nat} {f : SFunc} (marked : dead.contains j = true)
    (entry : cert.prog[j]? = some f) (run : SFunc.RunPrefix cert nd f none) :
    Guarded caller nd none :=
  Ends.dead dead_closed (Region.entry dead_closed marked entry) run

/-! ## The comparison of the caller -/

/-- The constant that the code compares with the caller: the 32 bytes it pushes, under the
mask of 20 bytes it pushes before them. -/
abbrev managerWord : U256 :=
  U256.and
    (Bytes.toU256 [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38, 0x0d, 0x2e,
      0x3d, 0xe0, 0x8a, 0x90])
    (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])

/-- A caller whose word minus that constant is zero is the pool manager of Ethereum
mainnet. -/
theorem manager_of_sub {caller : Address} (zero : caller.toU256 - managerWord = 0) :
    caller.toNat = mainnetManager := by
  rw [← addressWord_toNat, WordBits.U256.sub_eq_zero_iff'.mp zero]
  decide +kernel

/-- Once the caller is known to be the manager, nothing more is asked of the walk. -/
theorem guarded_of_manager (manager : caller.toNat = mainnetManager) :
    Guarded caller nd none :=
  fun _ _ _ => manager

/-! ## The walk through the dispatcher -/

/-- The dispatcher after its first comparison and the POP that follows it. -/
abbrev comparisons : SFunc := Selector.skip 1 t_0030_c0

/-- Each of the ten selectors has four bytes, and the first comparison is with another
selector. -/
theorem first_comparison : ∀ sel ∈ ManagerOnlyEntry.callbacks,
    sel.length = 4 ∧ (Bytes.toU256 sel).toNat < 2 ^ 32 ∧
      Bytes.toU256 [0x0b, 0xc6, 0xbf, 0xfc] ≠ Bytes.toU256 sel := by
  decide +kernel

/-- The walk from the first tree reaches the comparisons with the selector on top of a stack
of two words, when the calldata begins with one of the ten selectors. -/
theorem at_comparisons {sel : Bytes} {ctx : CallContext}
    (size : ctx.calldata.length < 2 ^ 256) (take : ctx.calldata.take 4 = sel)
    (member : sel ∈ ManagerOnlyEntry.callbacks)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [])
    (body : ∀ x z, SFunc.RunPrefix cert x comparisons none → x.start.context = ctx →
      x.start.state.stack = [Bytes.toU256 sel, z] → Guarded caller x none) :
    Guarded caller nd none := by
  obtain ⟨four, small, other⟩ := first_comparison sel member
  have hm : nd.start.state.memory.ByteEq nd.start.state.memory := fun _ => rfl
  have hw : nd.start.state.world = nd.start.state.world := rfl
  -- PUSH1 80, DUP1, PUSH1 40, MSTORE, PUSH1 04, CALLDATASIZE, LT, ISZERO, PUSH2 001c, JUMPI
  unfold t_0000_c0 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · -- calldata shorter than four bytes selects nothing
    intro nx short _ _ _ _ _
    exact absurd short (Selector.size_not_short size take four)
  · -- JUMPDEST, PUSH0, SWAP1, PUSH0, CALLDATALOAD, PUSH1 e0, SHR, SWAP1, DUP2,
    -- PUSH4 0bc6bffc, EQ, PUSH2 1046, JUMPI
    intro nx _ hs hc hst hm hw
    unfold t_001c_c0 at hs
    repeat step_spine_input
    rw [Selector.word_shr0 take four small] at hst
    apply cpsPre_branch hs hc hst hm hw
    · -- POP
      intro nx _ hs hc hst hm hw
      unfold t_0030_c0 at hs
      step_spine_input
      exact body _ _ hs hc hst
    · intro nx same _ _ _ _ _
      exact absurd (U256.eqCheck_ne_zero_iff.mp same) other

/-! ## The callbacks that never succeed -/

/-- The comparisons send seven of the ten selectors to trees that never end the frame without
an error. -/
theorem dead_callbacks : ∀ sel ∈ [ManagerOnlyEntry.afterInitialize,
      ManagerOnlyEntry.beforeAddLiquidity, ManagerOnlyEntry.afterAddLiquidity,
      ManagerOnlyEntry.beforeRemoveLiquidity, ManagerOnlyEntry.afterRemoveLiquidity,
      ManagerOnlyEntry.afterSwap, ManagerOnlyEntry.beforeDonate],
    sel ∈ ManagerOnlyEntry.callbacks ∧ Region.admits Ends.fails dead
      (Selector.follow cert (Bytes.toU256 sel) comparisons) = true := by
  decide +kernel

/-! ## The two wrappers that can succeed

The stack is the one of the comparisons: the selector and one word below it. -/

/-- `beforeInitialize`, entry 53: a step that ends the frame with success is taken only when
the caller is the manager. -/
theorem beforeInitialize_wrapper {ctx : CallContext} {a b : U256}
    (hs : SFunc.RunPrefix cert nd t_0175_c53 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [a, b]) : Guarded ctx.caller nd none := by
  have hm : nd.start.state.memory.ByteEq nd.start.state.memory := fun _ => rfl
  have hw : nd.start.state.world = nd.start.state.world := rfl
  -- JUMPDEST, POP, CALLVALUE, PUSH2 0172, JUMPI: a call with value reverts
  unfold t_0175_c53 at hs
  repeat step_spine_input
  apply cpsPre_branchTo hs hc hst hm hw
  swap; · exact fun _ _ _ entry run _ _ _ _ => dead_entry (by decide) entry run
  intro nx _ hs hc hst hm hw
  -- PUSH1 e0, PUSH32 ff…fc, CALLDATASIZE, ADD, SLT, PUSH2 0172, JUMPI: too few arguments revert
  unfold t_017c_c53 at hs
  repeat step_spine_input
  apply cpsPre_branchTo hs hc hst hm hw
  swap; · exact fun _ _ _ entry run _ _ _ _ => dead_entry (by decide) entry run
  intro nx _ hs hc hst hm hw
  -- PUSH2 01ad, PUSH2 10b2, JUMP: the decoder of an address, entry 26
  unfold t_01a6_c53 at hs
  repeat step_spine_input
  refine Ends.cross 26 dead_closed (by decide) rfl hs hc hst fun mid results count hs hc hst => ?_
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp count
  replace hst : mid.start.state.stack = [x, b] := hst
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  have hw : mid.start.state.world = mid.start.state.world := rfl
  -- JUMPDEST, POP, PUSH1 a0, PUSH32 ff…dc, CALLDATASIZE, ADD, SLT, PUSH2 0172, JUMPI
  unfold t_01ad_c53 at hs
  repeat step_spine_input
  apply cpsPre_branchTo hs hc hst hm hw
  swap; · exact fun _ _ _ entry run _ _ _ _ => dead_entry (by decide) entry run
  intro nx _ hs hc hst hm hw
  -- PUSH2 01e0, PUSH2 129f, JUMP: the decoder of the pool key, entry 28
  unfold t_01d9_c53 at hs
  repeat step_spine_input
  refine Ends.cross 28 dead_closed (by decide) rfl hs hc hst fun mid results count hs hc hst => ?_
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp count
  replace hst : mid.start.state.stack = [y, b] := hst
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  have hw : mid.start.state.world = mid.start.state.world := rfl
  -- JUMPDEST, POP, PUSH20 ff…ff, PUSH32 manager, AND, CALLER, SUB, PUSH2 03ff, JUMPI
  unfold t_01e0_c53 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · exact fun _ zero _ _ _ _ _ => guarded_of_manager (manager_of_sub zero)
  · exact fun _ _ run _ _ _ _ => Ends.dead dead_closed dead_trees.2.1 run

/-- `beforeSwap`, entry 45: the same. -/
theorem beforeSwap_wrapper {ctx : CallContext} {a b : U256}
    (hs : SFunc.RunPrefix cert nd t_0967_c45 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [a, b]) : Guarded ctx.caller nd none := by
  have hm : nd.start.state.memory.ByteEq nd.start.state.memory := fun _ => rfl
  have hw : nd.start.state.world = nd.start.state.world := rfl
  -- JUMPDEST, POP, CALLVALUE, PUSH2 0cb9, JUMPI: a call with value reverts
  unfold t_0967_c45 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  swap; · exact fun _ _ run _ _ _ _ => Ends.dead dead_closed dead_trees.1 run
  intro nx _ hs hc hst hm hw
  -- PUSH2 0140, PUSH32 ff…fc, CALLDATASIZE, ADD, SLT, PUSH2 0cb9, JUMPI
  unfold t_096e_c45 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  swap; · exact fun _ _ run _ _ _ _ => Ends.dead dead_closed dead_trees.1 run
  intro nx _ hs hc hst hm hw
  -- PUSH2 09a0, PUSH2 10b2, JUMP: the decoder of an address, entry 26
  unfold t_0999_c45 at hs
  repeat step_spine_input
  refine Ends.cross 26 dead_closed (by decide) rfl hs hc hst fun mid results count hs hc hst => ?_
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp count
  replace hst : mid.start.state.stack = [x, b] := hst
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  have hw : mid.start.state.world = mid.start.state.world := rfl
  -- JUMPDEST, POP, PUSH1 a0, PUSH32 ff…dc, CALLDATASIZE, ADD, SLT, PUSH2 0cb9, JUMPI
  unfold t_09a0_c45 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  swap; · exact fun _ _ run _ _ _ _ => Ends.dead dead_closed dead_trees.1 run
  intro nx _ hs hc hst hm hw
  -- PUSH1 60, PUSH32 ff…3c, CALLDATASIZE, ADD, SLT, PUSH2 0cb9, JUMPI
  unfold t_09cc_c45 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  swap; · exact fun _ _ run _ _ _ _ => Ends.dead dead_closed dead_trees.1 run
  intro nx _ hs hc hst hm hw
  -- PUSH2 0124, CALLDATALOAD, PUSH8 ff…ff, DUP2, GT, PUSH2 0cb9, JUMPI
  unfold t_09f6_c45 at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  swap; · exact fun _ _ run _ _ _ _ => Ends.dead dead_closed dead_trees.1 run
  intro nx _ hs hc hst hm hw
  -- PUSH2 0a16, SWAP1, CALLDATASIZE, SWAP1, PUSH1 04, ADD, PUSH2 10d5, JUMP: the decoder of
  -- the hook data, entry 27
  unfold t_0a09_c45 at hs
  repeat step_spine_input
  refine Ends.cross 27 dead_closed (by decide) rfl hs hc hst fun mid results count hs hc hst => ?_
  obtain ⟨y, z, rfl⟩ := List.length_eq_two.mp count
  replace hst : mid.start.state.stack = [y, z, b] := hst
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  have hw : mid.start.state.world = mid.start.state.world := rfl
  -- JUMPDEST, POP, POP, PUSH20 ff…ff, PUSH32 manager, AND, SWAP1, DUP2, CALLER, SUB,
  -- PUSH2 0ec0, JUMPI
  unfold t_0a16_c45 at hs
  repeat step_spine_input
  apply cpsPre_branchTo hs hc hst hm hw
  · exact fun _ zero _ _ _ _ _ => guarded_of_manager (manager_of_sub zero)
  · exact fun _ _ _ entry run _ _ _ _ => dead_entry (by decide) entry run

/-! ## The ten callbacks -/

/-- `afterDonate` matches no comparison with EQ. The walk comes to the last one, which
subtracts the selector word from `e1b4af69`. -/
theorem afterDonate_sub :
    Bytes.toU256 [0xe1, 0xb4, 0xaf, 0x69] - Bytes.toU256 ManagerOnlyEntry.afterDonate = 0 := by
  decide +kernel

/-- From the first tree, with calldata that begins with one of the ten selectors: if the frame
ends without an error, the caller is the manager. -/
theorem guarded {ctx : CallContext} (size : ctx.calldata.length < 2 ^ 256)
    (selected : ManagerOnlyEntry.Selected ctx.calldata)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) : Guarded ctx.caller nd none := by
  have never {sel : Bytes} (take : ctx.calldata.take 4 = sel)
      (facts : sel ∈ ManagerOnlyEntry.callbacks ∧ Region.admits Ends.fails dead
        (Selector.follow cert (Bytes.toU256 sel) comparisons) = true) :
      Guarded ctx.caller nd none :=
    at_comparisons size take facts.1 hs hc hst fun x z run context stack =>
      Selector.arrive run context stack (fun _ => rfl) rfl fun _ run _ _ _ _ =>
        Ends.dead dead_closed facts.2 run
  simp only [ManagerOnlyEntry.Selected, ManagerOnlyEntry.callbacks, List.mem_cons,
    List.not_mem_nil, or_false] at selected
  rcases selected with take | take | take | take | take | take | take | take | take | take
  · -- beforeInitialize: entry 53
    refine at_comparisons size take (by decide) hs hc hst fun x z run context stack => ?_
    exact Selector.arrive run context stack (fun _ => rfl) rfl fun x run context stack _ _ =>
      beforeInitialize_wrapper run context stack
  · exact never take (dead_callbacks _ (by decide))
  · exact never take (dead_callbacks _ (by decide))
  · exact never take (dead_callbacks _ (by decide))
  · exact never take (dead_callbacks _ (by decide))
  · exact never take (dead_callbacks _ (by decide))
  · -- beforeSwap: entry 45
    refine at_comparisons size take (by decide) hs hc hst fun x z run context stack => ?_
    exact Selector.arrive run context stack (fun _ => rfl) rfl fun x run context stack _ _ =>
      beforeSwap_wrapper run context stack
  · exact never take (dead_callbacks _ (by decide))
  · exact never take (dead_callbacks _ (by decide))
  · -- afterDonate: a tree of the dispatcher
    refine at_comparisons size take (by decide) hs hc hst fun x z run context stack => ?_
    refine Selector.arrive run context stack (fun _ => rfl) rfl fun x hs hc hst hm hw => ?_
    -- PUSH4 e1b4af69, SUB, PUSH2 000f, JUMPI
    replace hs : SFunc.RunPrefix cert x t_00cb_c0 none := hs
    unfold t_00cb_c0 at hs
    repeat step_spine_input
    apply cpsPre_branchTo hs hc hst hm hw
    · exact fun _ _ run _ _ _ _ => Ends.dead dead_closed dead_trees.2.2 run
    · exact fun _ _ nonzero _ _ _ _ _ _ => absurd afterDonate_sub nonzero

/-! ## The theorem -/

/-- **WETHHook satisfies manager-only-entry for the pool manager of Ethereum mainnet.** The theorem is one-way: about
another address it says nothing. -/
theorem manager_only_entry (manager : Nat) (mainnet : manager = mainnetManager) :
    ManagerOnlyEntry Wethhook.code manager := by
  subst mainnet
  intro frame start output post run entered image _ size selected
  obtain ⟨pc, -, stack, -⟩ := Frame.start_of_enter entered
  obtain ⟨f, first, tree⟩ := lifted_prefix image pc run
  cases Option.some.inj (first.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact guarded size selected tree rfl stack output post rfl

#print axioms manager_only_entry

end Wethhook
