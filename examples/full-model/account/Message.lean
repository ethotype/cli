import rules.SignerOnlyPayment
import Blanc.Lift.MemFacts

/-!
# The memory of the account when it asks ECRECOVER

The account writes what is signed to memory, hashes it in place, and overwrites it with what
ECRECOVER takes:

    bytes 10 to 159   0x19, 0x00, the account, the chain id, the nonce, recipient and amount
    bytes 0 to 127    the hash of these 150 bytes, then v, r and s

`signed` and `asked` say that these are the `message` and the `request` of the rule.
`answered` is about the word at 160, where the answer goes: it is zero before that, so if it is not
zero afterwards, it is the answer.
-/

open Jaune Blanc.Lift SignerOnlyPayment

namespace Account

/-- The memory when the 150 bytes are hashed. `self` is the word of the account's address. -/
def written (self chain nonce : U256) (data : Bytes) : Memory :=
  (((((.empty : Memory).write 0 self.toBytes).write 10 [0x19]).write 32 chain.toBytes).write 64
    nonce.toBytes).write 96 (data.sliceD 0 64 0)

/-- The memory when ECRECOVER is asked. -/
def scratch (self chain nonce : U256) (data : Bytes) : Memory :=
  ((written self chain nonce data).write 0
    (((written self chain nonce data).read 10 150).1.keccak : U256).toBytes).write 32
      (data.sliceD 64 96 0)

private theorem slice_length (data : Bytes) (m n : Nat) : (data.sliceD m n 0).length = n :=
  List.takeD_length _ _ _

private theorem word_length (x : U256) : x.toBytes.length = 32 := rfl

private theorem slice_split (data : Bytes) (m a b : Nat) :
    data.sliceD m (a + b) 0 = data.sliceD m a 0 ++ data.sliceD (m + a) b 0 := by
  unfold List.sliceD
  rw [← List.drop_drop]
  generalize data.drop m = rest
  induction a generalizing rest with
  | zero => simp only [Nat.zero_add, List.takeD_zero, List.nil_append, List.drop_zero]
  | succ a ih =>
    rw [Nat.succ_add, List.takeD_succ, List.takeD_succ, List.cons_append, ih rest.tail,
      ← List.drop_one, List.drop_drop, Nat.add_comm 1 a]

/-- Reading elsewhere than where bytes were written. -/
private theorem elsewhere {M : Memory} {i n j : Nat} (bs : Bytes)
    (apart : j + bs.length ≤ i ∨ i + n ≤ j) : ((M.write j bs).read i n).1 = (M.read i n).1 :=
  Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint M j i (i + n) bs apart)

/-- Reading what was written. -/
private theorem back {M : Memory} {i n : Nat} (bs : Bytes) (length : bs.length = n) :
    ((M.write i bs).read i n).1 = bs := by
  rw [← length, Memory.read_write_exact]

/-- The word of an address is twelve zero bytes and the address. -/
private theorem padded (a : Address) : a.toU256.toBytes.drop 11 = 0 :: a.toBytes := by
  have high : (a.1.toUInt64 >>> 32).toUInt32 = 0 := by
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
    change (a.1.toNat >>> 32) % 4294967296 = 0
    rw [Nat.shiftRight_eq_zero _ _ a.1.toNat_lt]
  simp only [Address.toBytes, Address.toU256, U256.toBytes, U128.toBytes, UInt64.toBytes, high,
    UInt32.toUInt32_toUInt64]
  rfl

private theorem header (a : Address) (M : Memory) :
    (((M.write 0 a.toU256.toBytes).write 10 [0x19]).read 10 22).1 = [0x19, 0x00] ++ a.toBytes := by
  have mark : (((M.write 0 a.toU256.toBytes).write 10 [0x19]).read 10 1).1 = [0x19] := back _ rfl
  have rest : (((M.write 0 a.toU256.toBytes).write 10 [0x19]).read 11 21).1 = 0 :: a.toBytes :=
    (elsewhere [0x19] (.inl (Nat.le_refl 11))).trans
      ((Memory.read_write_drop M 0 11 a.toU256.toBytes (by rw [word_length]; decide)).trans
        (padded a))
  rw [show 22 = 1 + 21 from rfl, Memory.read_append, mark, rest]
  rfl

/-- **The 150 bytes that are hashed are the message of the rule.** -/
theorem signed (start : Frame.Running) :
    ((written start.context.recipient.toU256 start.context.block.chainId.toU256 (nonce start)
      start.context.calldata).read 10 150).1 = message start := by
  have who : ((written start.context.recipient.toU256 start.context.block.chainId.toU256
      (nonce start) start.context.calldata).read 10 22).1 =
        [0x19, 0x00] ++ start.context.recipient.toBytes :=
    (elsewhere _ (.inr (by decide))).trans ((elsewhere _ (.inr (by decide))).trans
      ((elsewhere _ (.inr (by decide))).trans (header _ _)))
  have chain : ((written start.context.recipient.toU256 start.context.block.chainId.toU256
      (nonce start) start.context.calldata).read 32 32).1 =
        start.context.block.chainId.toU256.toBytes :=
    (elsewhere _ (.inr (by decide))).trans ((elsewhere _ (.inr (by decide))).trans
      (back _ (word_length _)))
  have number : ((written start.context.recipient.toU256 start.context.block.chainId.toU256
      (nonce start) start.context.calldata).read 64 32).1 = (nonce start).toBytes :=
    (elsewhere _ (.inr (by decide))).trans (back _ (word_length _))
  have payment : ((written start.context.recipient.toU256 start.context.block.chainId.toU256
      (nonce start) start.context.calldata).read 96 64).1 =
        start.context.calldata.sliceD 0 64 0 := back _ (slice_length _ _ _)
  unfold message word
  rw [show 150 = 22 + (32 + (32 + 64)) from rfl, Memory.read_append, Memory.read_append,
    Memory.read_append, who, chain, number, payment, slice_split _ 0 32 32,
    Bytes.toBytes_toU256 _ (slice_length _ _ _), Bytes.toBytes_toU256 _ (slice_length _ _ _)]
  simp only [List.append_assoc, Nat.zero_add]

/-- **The 128 bytes that ECRECOVER gets are the request of the rule.** -/
theorem asked (start : Frame.Running) :
    ((scratch start.context.recipient.toU256 start.context.block.chainId.toU256 (nonce start)
      start.context.calldata).read 0 128).1 = request start := by
  unfold scratch request
  rw [signed, show 128 = 32 + 96 from rfl, Memory.read_append]
  generalize (message start).keccak = hash
  exact congrArg₂ (· ++ ·) ((elsewhere _ (.inr (Nat.le_refl 32))).trans (back _ (word_length _)))
    (back _ (slice_length _ _ _))

/-- The word at 160 is zero before the answer comes. -/
theorem unanswered (self chain nonce : U256) (data : Bytes) :
    (scratch self chain nonce data).wordAt 160 = 0 := by
  unfold scratch written
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [slice_length]; decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 0 + 32 ≤ 160 by decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [slice_length])),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 64 + 32 ≤ 160 by decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 32 + 32 ≤ 160 by decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 10 + 1 ≤ 160 by decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 0 + 32 ≤ 160 by decide))]
  decide +kernel

/-- **The word at 160, if it is not zero, is the answer.** -/
theorem answered {self chain nonce : U256} {data : Bytes} {M : Memory} {answer : Bytes}
    (before : M.ByteEq (scratch self chain nonce data))
    (shape : answer = [] ∨ answer.length = 32)
    (nonzero : (M.write 160 (answer.take 32)).wordAt 160 ≠ 0) :
    answer = ((M.write 160 (answer.take 32)).wordAt 160).toBytes := by
  rcases shape with rfl | length
  · refine absurd ?_ nonzero
    rw [List.take_nil, Memory.wordAt_write_disjoint M 160 160 [] (.inl (Nat.le_refl 160)),
      Memory.wordAt_eq_of_agreeOn (before.agreeOn _ _), unanswered]
  · rw [List.take_of_length_le (Nat.le_of_eq length), ← Memory.read_wordAt_bytes, back _ length]

#print axioms signed
#print axioms asked
#print axioms answered

end Account
