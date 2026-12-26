import lib.Selector
import Blanc.Lift.BinaryDispatch

/-!
# The dispatcher of newer solc

Since version 0.5 solc starts a contract without a payable fallback in one way: it sets the
free memory pointer, reverts when the message carries ether, reverts when the calldata is
shorter than four bytes, puts the selector word on the stack with
`PUSH1 0 CALLDATALOAD PUSH1 0xe0 SHR`, and searches the selectors with GT and EQ. Blanc's
`BinaryDispatch` knows this shape: `BinaryDispatch.entry` is the head, `BinaryDispatch.verify`
lets the kernel check a search tree, and `BinaryDispatch.dispatch` takes a walk through both
to the entry that the selector belongs to.

This file ties the selector word of that walk to the first four bytes of the calldata.
Nothing here mentions a contract.
-/

open Jaune Blanc.Lift

namespace Selector

/-- The selector word of Blanc's dispatcher walk is the first four bytes of the calldata,
when the calldata has four. -/
theorem word_search {data sel : Bytes} (take : data.take 4 = sel) (four : sel.length = 4)
    (small : (Bytes.toU256 sel).toNat < 2 ^ 32) :
    BinaryDispatch.word data = Bytes.toU256 sel := by
  unfold BinaryDispatch.word
  rw [show (Bytes.toU256 [0xe0]).toNat = 224 from by decide +kernel]
  exact word_shift take four small

#print axioms word_search

end Selector
