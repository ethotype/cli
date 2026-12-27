import rules.ManagerOnlyEntry
import lib.Start

/-!
# Sanity of the manager-only-entry statement

Nothing here proves the rule for a hook. The lemmas show that the statement means what it is
meant to say:

* that each selector is the first four bytes of the hash of the callback's signature;
* that for any code, caller and value a frame of the kind the rule speaks about exists and has
  an execution (`entry_exists`);
* that the rule fails for a contract that accepts every call (`open_not_rule`), and holds for one
  that refuses every call (`shut_rule`): it does not say that a callback can be called at all;
* that for a hook with a callback that somebody can call, no two managers satisfy the rule
  (`unique_of_live`).
-/

open Jaune

namespace ManagerOnlyEntry

/-! ## The selectors -/

/-- A signature as bytes. The signatures hold ASCII characters only. -/
def ascii (signature : String) : Bytes := signature.toList.map fun c => c.toNat.toUInt8

/-- The selector of a function: the first four bytes of the Keccak-256 of its signature. -/
def selectorOf (signature : String) : Bytes := (ascii signature).keccak.toBytes.take 4

/-! Each selector of the rule is the selector of its signature in `IHooks`, with the pool key,
the liquidity parameters and the swap parameters written out as tuples. Lean's kernel computes
each hash with the model's Keccak-256, one decision for each so that no decision is large. -/

theorem beforeInitialize_eq : beforeInitialize = selectorOf
    "beforeInitialize(address,(address,address,uint24,int24,address),uint160)" := by
  decide +kernel

theorem afterInitialize_eq : afterInitialize = selectorOf
    "afterInitialize(address,(address,address,uint24,int24,address),uint160,int24)" := by
  decide +kernel

theorem beforeAddLiquidity_eq : beforeAddLiquidity = selectorOf
    "beforeAddLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),bytes)" := by
  decide +kernel

theorem afterAddLiquidity_eq : afterAddLiquidity = selectorOf
    "afterAddLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),int256,int256,bytes)" := by
  decide +kernel

theorem beforeRemoveLiquidity_eq : beforeRemoveLiquidity = selectorOf
    "beforeRemoveLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),bytes)" := by
  decide +kernel

theorem afterRemoveLiquidity_eq : afterRemoveLiquidity = selectorOf
    "afterRemoveLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),int256,int256,bytes)" := by
  decide +kernel

theorem beforeSwap_eq : beforeSwap = selectorOf
    "beforeSwap(address,(address,address,uint24,int24,address),(bool,int256,uint160),bytes)" := by
  decide +kernel

theorem afterSwap_eq : afterSwap = selectorOf
    "afterSwap(address,(address,address,uint24,int24,address),(bool,int256,uint160),int256,bytes)" := by
  decide +kernel

theorem beforeDonate_eq : beforeDonate = selectorOf
    "beforeDonate(address,(address,address,uint24,int24,address),uint256,uint256,bytes)" := by
  decide +kernel

theorem afterDonate_eq : afterDonate = selectorOf
    "afterDonate(address,(address,address,uint24,int24,address),uint256,uint256,bytes)" := by
  decide +kernel

/-! ## The frames the rule speaks about -/

/-- A call of `beforeSwap` without arguments from any caller, under Prague. -/
def call (code : ByteArray) (caller : Address) (value : U256) : CallContext :=
  { Start.context code beforeSwap with caller, value }

theorem call_selected (code : ByteArray) (caller : Address) (value : U256) :
    Selected (call code caller value).calldata :=
  show beforeSwap.take 4 ∈ callbacks by decide

/-- For any code, caller and value there is a frame that meets every hypothesis of the rule but
the outcome, and it has an execution. Whether that execution ends without an error depends on
the code. -/
theorem entry_exists (code : ByteArray) (caller : Address) (value : U256) :
    ∃ (frame : Frame) (start : Frame.Running) (out : Except Fault Frame.Exit),
      Nonempty (Frame.Run start (.exit out)) ∧ enter frame = .run start ∧
      start.context.code = code ∧ Covered start.context.block.fork ∧
      start.context.calldata.length < 2 ^ 256 ∧ Selected start.context.calldata ∧
      start.context.caller = caller ∧ start.context.value = value := by
  obtain ⟨entered, -⟩ := Start.entered (call code caller value) 100000 Start.nowhere
  obtain ⟨out, run⟩ := Start.runs (Start.start (call code caller value) 100000 Start.nowhere)
  exact ⟨_, _, out, run, entered, rfl, .inl rfl, show (4 : Nat) < 2 ^ 256 by decide,
    call_selected code caller value, rfl, rfl⟩

/-! ## A contract that fails the rule and one that satisfies it for every manager -/

/-- The rule fails for STOP, whatever the manager: a call from address 0 and a call from address 1
both succeed. -/
theorem open_not_rule (manager : Nat) : ¬ ManagerOnlyEntry Start.still manager := by
  intro rule
  have asked : ∀ caller : Address, caller.toNat = manager := by
    intro caller
    obtain ⟨entered, -⟩ := Start.entered (call Start.still caller 0) 100000 Start.nowhere
    obtain ⟨run⟩ := Start.still_stops
      (from_ := Start.start (call Start.still caller 0) 100000 Start.nowhere) rfl rfl
    have selected := call_selected Start.still caller 0
    have found := rule _ _ _ _ run entered rfl (.inl rfl) (show (4 : Nat) < 2 ^ 256 by decide)
      selected
    exact found
  have same : (0 : Address).toNat = (1 : Address).toNat := (asked 0).trans (asked 1).symm
  revert same
  decide

/-- The rule holds for REVERT, whatever the manager: no call succeeds. The rule alone does not
say that a callback can be called at all. -/
theorem shut_rule (manager : Nat) : ManagerOnlyEntry Start.shut manager :=
  fun _ _ _ _ run entered image _ _ _ => (Start.shut_fails entered image run).elim

/-- When some call of a callback succeeds, the rule holds for one number at most. -/
theorem unique_of_live {code : ByteArray} {frame : Frame} {start : Frame.Running} {output : Bytes}
    {post : Frame.State} (run : Frame.Run start (.exit (.ok (.finished output post))))
    (entered : enter frame = .run start) (image : start.context.code = code)
    (fork : Covered start.context.block.fork) (size : start.context.calldata.length < 2 ^ 256)
    (selected : Selected start.context.calldata) {m m' : Nat}
    (rule : ManagerOnlyEntry code m) (rule' : ManagerOnlyEntry code m') : m = m' :=
  (rule _ _ _ _ run entered image fork size selected).symm.trans
    (rule' _ _ _ _ run entered image fork size selected)

#print axioms beforeSwap_eq
#print axioms entry_exists
#print axioms open_not_rule
#print axioms shut_rule
#print axioms unique_of_live

end ManagerOnlyEntry
