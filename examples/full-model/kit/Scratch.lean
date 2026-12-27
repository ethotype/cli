import rules.ExactTransfer
import Blanc.Lift.MemFacts
import Blanc.Lift.AddressMask
import Blanc.Lift.WordBits

/-!
# The key of a mapping, as solc computes it in memory

Solidity hashes the key of `m[holder]` from 64 bytes of memory: the holder at 0, the slot of `m`
at 0x20. Old solc masks the holder to 160 bits twice, writes the holder first, and computes the
second offset as `0x20 + 0` and the length as `0x20 + (0x20 + 0)`. A getter writes the slot
first and pushes all three numbers.

Behind that memory lies the word at 0x40, the free memory pointer. A function writes its answer
where the pointer says and returns it from there. `pointer_getter`, `pointer_answer` and `answer`
follow the pointer through that.

The two lemmas `slot_masked` and `slot_getter` give the hash as `ExactTransfer.slot`. Their left
sides are written as the walk through the instructions leaves them on the stack, for any
memory. Nothing here mentions a contract.
-/

open Jaune Blanc.Lift

namespace Scratch

/-- The mask of an address: PUSH20 ff … ff. -/
abbrev mask20 : Bytes :=
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

/-- A word under the mask is the word of its address. -/
theorem masked (x : U256) : U256.and (Bytes.toU256 mask20) x = x.toAddress.toU256 := by
  rw [← mask160_eq_toAddress_toU256, show Bytes.toU256 mask20 = Nat.toU256 (2 ^ 160 - 1) from by
    decide +kernel]
  exact WordBits.U256.and_comm _ _

/-- The 64 bytes under two words written side by side. -/
theorem two_words (M : Memory) (a b : U256) :
    (((M.write 0 a.toBytes).write 32 b.toBytes).read 0 64).1 = a.toBytes ++ b.toBytes := by
  rw [show 64 = 32 + 32 from rfl, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, Memory.wordAt_write_disjoint _ _ _ _ (.inr (Nat.le_refl 32)),
    Memory.wordAt_write_self, Memory.wordAt_write_self]

/-- The same when the second word is written first. -/
theorem two_words_second_first (M : Memory) (a b : U256) :
    (((M.write 32 b.toBytes).write 0 a.toBytes).read 0 64).1 = a.toBytes ++ b.toBytes := by
  rw [show 64 = 32 + 32 from rfl, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, Memory.wordAt_write_self,
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 32)), Memory.wordAt_write_self]

/-- The key of a mapping at `base` for the address in the word `x`, as solc before 0.5
computes it. -/
theorem slot_masked (M : Memory) (x base : U256) :
    keccakBytes ((((M.write (Bytes.toU256 [0x00]).toNat
        (U256.and (Bytes.toU256 mask20) (U256.and (Bytes.toU256 mask20) x)).toBytes).write
          (Bytes.toU256 [0x20] + Bytes.toU256 [0x00]).toNat base.toBytes).read
      (Bytes.toU256 [0x00]).toNat
      (Bytes.toU256 [0x20] + (Bytes.toU256 [0x20] + Bytes.toU256 [0x00])).toNat).1) =
      ExactTransfer.slot base x.toAddress := by
  rw [masked, masked, toAddress_toU256,
    show (Bytes.toU256 [0x20] + (Bytes.toU256 [0x20] + Bytes.toU256 [0x00])).toNat = 64 from by
      decide +kernel,
    show (Bytes.toU256 [0x20] + Bytes.toU256 [0x00]).toNat = 32 from by decide +kernel,
    show (Bytes.toU256 [0x00]).toNat = 0 from by decide +kernel, two_words]
  rfl

/-- The key of a mapping at `base` for the address in the word `x`, as a getter computes it. -/
theorem slot_getter (M : Memory) (x base : U256) :
    keccakBytes ((((M.write (Bytes.toU256 [0x20]).toNat base.toBytes).write
        (Bytes.toU256 [0x00]).toNat (U256.and (Bytes.toU256 mask20) x).toBytes).read
      (Bytes.toU256 [0x00]).toNat (Bytes.toU256 [0x40]).toNat).1) =
      ExactTransfer.slot base x.toAddress := by
  rw [masked, show (Bytes.toU256 [0x40]).toNat = 64 from by decide +kernel,
    show (Bytes.toU256 [0x20]).toNat = 32 from by decide +kernel,
    show (Bytes.toU256 [0x00]).toNat = 0 from by decide +kernel, two_words_second_first]
  rfl

/-- The two words of a getter's key lie below the free memory pointer. -/
theorem pointer_getter (M : Memory) (x base : U256) :
    ((M.write (Bytes.toU256 [0x20]).toNat base.toBytes).write (Bytes.toU256 [0x00]).toNat
      x.toBytes).wordAt (Bytes.toU256 [0x40]).toNat = M.wordAt (Bytes.toU256 [0x40]).toNat := by
  rw [show (Bytes.toU256 [0x40]).toNat = 64 from by decide +kernel,
    show (Bytes.toU256 [0x20]).toNat = 32 from by decide +kernel,
    show (Bytes.toU256 [0x00]).toNat = 0 from by decide +kernel,
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 0 + 32 ≤ 64 by decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 64))]

/-- A word that is written at the free memory pointer `p` leaves the pointer as it was. -/
theorem pointer_answer {M : Memory} {p : U256} (v : U256)
    (pointer : M.wordAt (Bytes.toU256 [0x40]).toNat = p) (above : 96 ≤ p.toNat) :
    (M.write p.toNat v.toBytes).wordAt (Bytes.toU256 [0x40]).toNat = p := by
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr ?_), pointer]
  rw [show (Bytes.toU256 [0x40]).toNat = 64 from by decide +kernel]
  exact above

/-- The 32 bytes from there are that word. -/
theorem answer (M : Memory) (p v : U256) :
    ((M.write p.toNat v.toBytes).read p.toNat 32).1 = v.toBytes := by
  rw [Memory.read_wordAt_bytes, Memory.wordAt_write_self]

#print axioms slot_masked
#print axioms slot_getter
#print axioms pointer_getter
#print axioms pointer_answer
#print axioms answer

end Scratch
