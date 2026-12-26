import Blanc.Lift.CalldataSelectorWord
import Blanc.Lift.WordBits

/-!
# The selector word of a dispatcher

A dispatcher compiled by solc starts by putting the selector on the stack: the first four
bytes of the calldata as a number. Two instruction sequences do this.

* Newer solc, for an EVM that has SHR:
  `PUSH1 0 CALLDATALOAD PUSH1 0xe0 SHR`. See `word_shr`, and `word_shr0` for the form with
  PUSH0.
* Older solc, and newer solc for an EVM without SHR:
  `PUSH1 0 CALLDATALOAD PUSH29 0100…00 SWAP1 DIV PUSH4 ffffffff AND`. See `word_div`.

Both lemmas ask for the first four bytes of the calldata, and that they are four. The left
sides are written as the walk through the instructions leaves them on the stack. Nothing here
mentions a contract. Other sequences, for example Vyper's, need their own lemma.
-/

open Jaune Blanc.Lift

namespace Selector

/-- The word that old solc divides by: PUSH29 01 00 … 00, the number 2^224. -/
abbrev unit224 : Bytes :=
  [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- The mask that old solc applies: PUSH4 ff ff ff ff. -/
abbrev mask32 : Bytes := [0xff, 0xff, 0xff, 0xff]

/-- A word is the word of its own number. -/
theorem toU256_toNat (x : U256) : Nat.toU256 x.toNat = x :=
  U256.toNat_inj _ _ (U256.toNat_toU256_of_lt x.toNat_lt)

/-- The first calldata word shifted down by 224 bits is the first four bytes of the calldata,
when the calldata has four. `small` holds for every four bytes; for given bytes `by decide`
proves it. -/
theorem word_shift {data sel : Bytes} (take : data.take 4 = sel) (four : sel.length = 4)
    (small : (Bytes.toU256 sel).toNat < 2 ^ 32) :
    Bytes.toU256 (data.sliceD 0 32 0) >>> 224 = Bytes.toU256 sel := by
  have long : 4 ≤ data.length := by
    have length := congrArg List.length take
    rw [four, List.length_take] at length
    omega
  have selector : Blanc.Chain.calldataSelector data = (Bytes.toU256 sel).toNat := by
    unfold Blanc.Chain.calldataSelector
    rw [List.take_append_of_le_length long, take]
  rw [calldataSelectorWord_shr selector small, toU256_toNat]

/-- The selector word that new solc computes with `PUSH1 0 CALLDATALOAD PUSH1 0xe0 SHR`:
the first four bytes of the calldata. -/
theorem word_shr {data sel : Bytes} (take : data.take 4 = sel) (four : sel.length = 4)
    (small : (Bytes.toU256 sel).toNat < 2 ^ 32) :
    Bytes.toU256 (data.sliceD (Bytes.toU256 [0x00]).toNat 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 sel :=
  word_shift take four small

/-- The selector word that old solc computes with
`PUSH1 0 CALLDATALOAD PUSH29 0100…00 SWAP1 DIV PUSH4 ffffffff AND`:
the first four bytes of the calldata. -/
theorem word_div {data sel : Bytes} (take : data.take 4 = sel) (four : sel.length = 4)
    (small : (Bytes.toU256 sel).toNat < 2 ^ 32) :
    U256.and (Bytes.toU256 mask32)
        (Bytes.toU256 (data.sliceD (Bytes.toU256 [0x00]).toNat 32 0) / Bytes.toU256 unit224) =
      Bytes.toU256 sel := by
  have unit : Bytes.toU256 unit224 = Nat.toU256 (2 ^ 224) := by decide +kernel
  have mask : Bytes.toU256 mask32 = Nat.toU256 0xffffffff := by decide +kernel
  have shifted := selectorWord_shr_eq_div_and (Bytes.toU256 (data.sliceD 0 32 0))
  rw [show (Bytes.toU256 [224]).toNat = 224 from by decide +kernel,
    word_shift take four small] at shifted
  rw [shifted, unit, mask]
  exact WordBits.U256.and_comm _ _

/-- The selector word that solc 0.8 computes with `PUSH0 CALLDATALOAD PUSH1 0xe0 SHR`. -/
theorem word_shr0 {data sel : Bytes} (take : data.take 4 = sel) (four : sel.length = 4)
    (small : (Bytes.toU256 sel).toNat < 2 ^ 32) :
    Bytes.toU256 (data.sliceD (Bytes.toU256 []).toNat 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 sel :=
  word_shift take four small

/-- Calldata that begins with a selector passes the test `CALLDATASIZE < 4`. CALLDATASIZE is the
length modulo 2^256, hence `size`. -/
theorem not_short {data sel : Bytes} (size : data.length < 2 ^ 256)
    (take : data.take 4 = sel) (four : sel.length = 4) :
    (Nat.toU256 data.length).ltCheck (Bytes.toU256 [0x04]) = 0 := by
  have long : 4 ≤ data.length := by
    have length := congrArg List.length take
    rw [four, List.length_take] at length
    omega
  apply U256.ltCheck_eq_zero_of_toNat_le
  rw [U256.toNat_toU256_of_lt size, show (Bytes.toU256 [0x04]).toNat = 4 from by decide +kernel]
  exact long

/-- The same test with an ISZERO behind it. -/
theorem size_not_short {data sel : Bytes} (size : data.length < 2 ^ 256)
    (take : data.take 4 = sel) (four : sel.length = 4) :
    ((Nat.toU256 data.length).ltCheck (Bytes.toU256 [0x04])).eqCheck 0 ≠ 0 := by
  rw [not_short size take four]
  decide +kernel

#print axioms word_shr
#print axioms word_div
#print axioms word_shr0
#print axioms size_not_short

end Selector
