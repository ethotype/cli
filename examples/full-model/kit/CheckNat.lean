import Blanc.Lift.Check
import Blanc.CodeTrie
import Jaune.MulDiv
import Jaune.WordBits

/-!
# A check of certificates that Lean's kernel computes fast

`Cert.check` (`Blanc/Lift/Check.lean`) says when a certificate describes the bytes of a contract.
`Cert.checkNat` answers the same question with far fewer steps of Lean's kernel, and
`Cert.check_of_checkNat` says that its `true` can be trusted:

  `Cert.checkNat code c = true → Cert.check code c = true`

Only this direction is proved, and only this one is needed. `EXCHANGE`, `DUPN` and `SWAPN` are always refused.
Everything else that `Cert.check` accepts is meant to be accepted.

The procedure walks the same trees with the same abstract stack. What differs is what the kernel computes with:

* **The bytes are one natural number**, `num`, with the byte at `i` at the bits from `8 * i` on. The kernel shifts
  and masks natural numbers with GMP. `pack` builds the number from the list of bytes, and nothing has to be
  generated or stored for it. An instruction is read from the 289 bytes of its `page`. The kernel remembers the
  value of a closed term that it has computed, so it cuts each page out of the number once.
* **Constants are natural numbers** (`Word`), not pairs of pairs of `UInt64`. An instruction touches only the
  words that it reads, and a constant is computed only where something depends on it.
* **The tables and the walk are recursors**, written out. A `match` or a structural recursion would be compiled to
  the same recursors with several definitions around them, which the kernel unfolds at each step. Every case of
  a recursor is a closed term, so the kernel does not copy the cases when it takes one. And every node of
  the tree goes through a definition of its own (`onNext`, `onJump`, …): there the kernel comes back from
  the depth of its recursion, which therefore does not grow with the contract.
* **Sums are `Nat.add`, not `+`**, because the kernel would have to unfold the instance.

The procedures pass on their results to a function `k` that decides the rest. Each has one lemma that says what
follows from `true`, and the soundness of the walk (`node_sound`) is put together from these.
-/

namespace Blanc.Lift.CheckNat

open Jaune

/-! ## The procedure -/

noncomputable section

/-- `b && x`. -/
def ands (b x : Bool) : Bool := Bool.rec false x b

/-- An abstract word. It is an `AVal` with its constant as a natural number. -/
inductive Word : Type
  | const (n : Nat)
  | ret
  | unk
  | nonzero

def Word.of : AVal → Word
  | .const c => .const c.toNat
  | .ret => .ret
  | .unk => .unk
  | .nonzero => .nonzero

abbrev Frame : Type := List Word

/-! ### Reading the code -/

def one (b : UInt8) (r : List UInt8) (k : Nat → List UInt8 → Bool) : Bool := k b.toNat r

/-- Pass on the number of the first `2 ^ d` bytes of a list, and the rest of the list. -/
def pack (d : Nat) : List UInt8 → (Nat → List UInt8 → Bool) → Bool :=
  Nat.rec (fun l k => List.rec (k 0 []) (fun b r _ => one b r k) l)
    (fun d ih l k => List.rec (k 0 [])
      (fun _ _ _ => ih l fun x r => ih r fun y r => k (Nat.add x (Nat.shiftLeft y (Nat.shiftLeft 8 d))) r) l) d

/-- `k n`, with `n` computed before `k` sees it. -/
def force (n : Nat) : (Nat → Bool) → Bool := Nat.rec (fun k => k 0) (fun m _ k => k (Nat.succ m)) n

/-- The 289 bytes from position `256 * j` on: every instruction that starts in the first 256 of them ends there. -/
def page (N j : Nat) : Nat := Nat.mod (Nat.shiftRight N (Nat.mul 2048 j)) (Nat.pow 2 2312)

/-- Pass on the bytes from `pc` on, at least 33 of them. -/
def readAt (N pc : Nat) (k : Nat → Bool) : Bool :=
  force (Nat.div pc 256) fun j => k (Nat.shiftRight (page N j) (Nat.mul 8 (Nat.mod pc 256)))

/-- The byte at `pc` is `c`, and `x`. -/
def opAt (N pc c : Nat) (x : Bool) : Bool := readAt N pc fun w => ands (Nat.beq (Nat.mod w 256) c) x

/-! ### The stack -/

/-- The top word and the rest. -/
def pop (a : Frame) (k : Word → Frame → Bool) : Bool := List.rec false (fun v r _ => k v r) a

/-- The frame below its `n` upper words. -/
def pops (n : Nat) : Frame → (Frame → Bool) → Bool :=
  Nat.rec (fun a k => k a) (fun _ ih a k => List.rec false (fun _ r _ => ih r k) a) n

/-- The word below the `i` upper ones. -/
def nth (i : Nat) : Frame → (Word → Bool) → Bool :=
  Nat.rec (fun a k => List.rec false (fun v _ _ => k v) a) (fun _ ih a k => List.rec false (fun _ r _ => ih r k) a) i

/-- Put `v` in the place of the word below the `i` upper ones, and pass on that word and the new frame. -/
def exchange (i : Nat) : Word → Frame → (Word → Frame → Bool) → Bool :=
  Nat.rec (fun v a k => List.rec false (fun u r _ => k u (v :: r)) a)
    (fun _ ih v a k => List.rec false (fun u r _ => ih v r fun t s => k t (u :: s)) a) i

/-- `k n` for the constant `n`, and `e` for any other word. -/
def ifConst (v : Word) (k : Nat → Bool) (e : Bool) : Bool := Word.rec k e e e v

/-! ### Instructions -/

/-- What an instruction does, given its byte in the code and the frame. The first function decides the rest with the
new frame. The second one takes over after a `DUP1` of an unknown word, with the frame below the two. -/
abbrev Row : Type := Nat → Frame → (Frame → Bool) → (Frame → Bool) → Bool

/-- The byte is `c`. The instruction pops `n` words. -/
def takes (c n : Nat) : Row := fun b a k _ => ands (Nat.beq b c) (pops n a k)

/-- The byte is `c`. The instruction pops `n` words and pushes one that is not known. -/
def makes (c n : Nat) : Row := fun b a k _ => ands (Nat.beq b c) (pops n a fun a => k (.unk :: a))

/-- The byte is `c`. The instruction computes `f` of the two upper words. -/
def folds (c : Nat) (f : Nat → Nat → Nat) : Row := fun b a k _ =>
  ands (Nat.beq b c) <| pop a fun x a => pop a fun y a =>
    ifConst x (fun m => ifConst y (fun n => k (.const (f m n) :: a)) (k (.unk :: a))) (k (.unk :: a))

def flag (b : Bool) : Nat := Bool.rec 0 1 b

def isZero : Row := fun b a k _ =>
  ands (Nat.beq b 0x15) <| pop a fun v a =>
    Word.rec (fun n => k (.const (flag (Nat.beq n 0)) :: a)) (k (.unk :: a)) (k (.unk :: a)) (k (.const 0 :: a)) v

/-- `DUP1`, and `DUP2` to `DUP16`. -/
def dup (i : Fin 16) : Row := fun b a k z =>
  ands (Nat.beq b (Nat.add 0x80 i.val)) <|
    Nat.rec
      (pop a fun v r => Word.rec (fun _ => k (v :: a)) (k (v :: a)) (z r) (k (v :: a)) v)
      (fun _ _ => nth i.val a fun v => k (v :: a)) i.val

def swap (i : Fin 16) : Row := fun b a k _ =>
  ands (Nat.beq b (Nat.add 0x90 i.val)) <| pop a fun v a => exchange i.val v a fun u a => k (u :: a)

abbrev two256 : Nat := Nat.pow 2 256

/-- The instructions in the order of their constructors. `PC` has its own node in a tree and is refused here. -/
def plainRow (p : PlainOp) : Row :=
  PlainOp.rec (motive := fun _ => Row)
    (folds 0x01 fun x y => Nat.mod (Nat.add x y) two256) -- ADD
    (folds 0x02 fun x y => Nat.mod (Nat.mul x y) two256) -- MUL
    (folds 0x03 fun x y => Nat.mod (Nat.sub (Nat.add two256 x) y) two256) -- SUB
    (folds 0x04 Nat.div) -- DIV
    (makes 0x05 2) (makes 0x06 2) (makes 0x07 2) -- SDIV, MOD, SMOD
    (makes 0x08 3) (makes 0x09 3) (makes 0x0a 2) (makes 0x0b 2) -- ADDMOD, MULMOD, EXP, SIGNEXTEND
    (folds 0x10 fun x y => flag (Nat.blt x y)) -- LT
    (folds 0x11 fun x y => flag (Nat.blt y x)) -- GT
    (makes 0x12 2) (makes 0x13 2) -- SLT, SGT
    (folds 0x14 fun x y => flag (Nat.beq x y)) -- EQ
    isZero
    (folds 0x16 Nat.land) -- AND
    (folds 0x17 Nat.lor) -- OR
    (makes 0x18 2) (makes 0x19 1) (makes 0x1a 2) -- XOR, NOT, BYTE
    (makes 0x1b 2) (makes 0x1c 2) (makes 0x1d 2) (makes 0x1e 1) (makes 0x20 2) -- SHL, SHR, SAR, CLZ, KECCAK256
    (makes 0x30 0) (makes 0x31 1) (makes 0x32 0) (makes 0x33 0) (makes 0x34 0) -- ADDRESS to CALLVALUE
    (makes 0x35 1) (makes 0x36 0) (takes 0x37 3) -- CALLDATALOAD, CALLDATASIZE, CALLDATACOPY
    (makes 0x38 0) (takes 0x39 3) (makes 0x3a 0) -- CODESIZE, CODECOPY, GASPRICE
    (makes 0x3b 1) (takes 0x3c 4) (makes 0x3d 0) (takes 0x3e 3) (makes 0x3f 1) -- EXTCODESIZE to EXTCODEHASH
    (makes 0x40 1) (makes 0x41 0) (makes 0x42 0) (makes 0x43 0) (makes 0x44 0) -- BLOCKHASH to PREVRANDAO
    (makes 0x45 0) (makes 0x46 0) (makes 0x47 0) (makes 0x48 0) -- GASLIMIT, CHAINID, SELFBALANCE, BASEFEE
    (makes 0x49 1) (makes 0x4a 0) (makes 0x4b 0) -- BLOBHASH, BLOBBASEFEE, SLOTNUM
    (takes 0x50 1) (makes 0x51 1) (takes 0x52 2) (takes 0x53 2) -- POP, MLOAD, MSTORE, MSTORE8
    (makes 0x54 1) (takes 0x55 2) (makes 0x5c 1) (takes 0x5d 2) (takes 0x5e 3) -- SLOAD, SSTORE, TLOAD, TSTORE, MCOPY
    (fun _ _ _ _ => false) (makes 0x59 0) (makes 0x5a 0) -- PC, MSIZE, GAS
    dup swap (fun i => takes (Nat.add 0xa0 i.val) (Nat.add i.val 2)) p

def messageRow (x : MessageOp) : Row :=
  MessageOp.rec (motive := fun _ => Row)
    (makes 0xf0 3) (makes 0xf1 7) (makes 0xf2 7) (makes 0xf4 6) (makes 0xf5 4) (makes 0xfa 6) x

/-- The bytes of a push as a number, the first byte lowest, with a one above them. -/
def marked (bs : Bytes) : Nat := List.rec 1 (fun b _ x => Nat.add b.toNat (Nat.mul 256 x)) bs

/-- The word that a push leaves, the first byte highest, below the digits `x`. -/
def pushed (bs : Bytes) : Nat → Nat :=
  List.rec (fun x => x) (fun b _ ih x => ih (Nat.add (Nat.mul 256 x) b.toNat)) bs

/-- `PUSH0` to `PUSH32`: with the byte `95 + n` in the code, the `n` bytes after it are those of the tree. -/
def push (bs : Bytes) (w : Nat) (x : Bool) : Bool :=
  ands (Nat.ble 95 (Nat.mod w 256)) <|
    let m := Nat.shiftLeft 1 (Nat.mul 8 (Nat.sub (Nat.mod w 256) 95))
    ands (Nat.beq (marked bs) (Nat.add (Nat.mod (Nat.shiftRight w 8) m) m)) x

/-! ### Nodes -/

/-- What is left to check of a tree: its program counter and its frame are still to come. -/
abbrev Step : Type := Nat → Frame → Bool

def onNext (N : Nat) (n : NextOp) (f : SFunc) (ih : Step) (pc : Nat) (a : Frame) : Bool :=
  readAt N pc fun w =>
    NextOp.rec (motive := fun _ => Nat → Nat → Frame → Step → SFunc → Bool)
      (fun p w pc a ih f => plainRow p (Nat.mod w 256) a (ih (Nat.succ pc)) fun r =>
        Bool.rec (ih (Nat.succ pc) (.unk :: .unk :: r))
          (ands (ih (Nat.succ pc) (.const 0 :: .const 0 :: r)) (ih (Nat.succ pc) (.nonzero :: .nonzero :: r)))
          (zeroTest (.plain (.dup 0)) f))
      (fun x w pc a ih _ => messageRow x (Nat.mod w 256) a (ih (Nat.succ pc)) fun _ => false)
      (fun bs _ w pc a ih _ => push bs w (ih (Nat.add pc (Nat.sub (Nat.mod w 256) 94)) (.const (pushed bs 0) :: a)))
      (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) n w pc a ih f

def haltByte (l : HaltOp) : Nat := HaltOp.rec 0x00 0xf3 0xfd 0xff l

def onLast (N : Nat) (l : HaltOp) (pc : Nat) (_ : Frame) : Bool := opAt N pc (haltByte l) true

def onDest (N : Nat) (ih : Step) (pc : Nat) (a : Frame) : Bool := opAt N pc 0x5b (ih (Nat.succ pc) a)

def onPc (N p : Nat) (ih : Step) (pc : Nat) (a : Frame) : Bool :=
  opAt N pc 0x58 (ands (Nat.beq p pc) (ih (Nat.succ pc) (.const (Nat.mod pc two256) :: a)))

/-- `0xfe` is the usual byte that is no instruction. For another one, ask the decoder. -/
def onUndefined (N pc : Nat) (_ : Frame) : Bool :=
  readAt N pc fun w => Bool.rec (decodeAt (UInt8.ofNat (Nat.mod w 256)) 0 []).isNone true (Nat.beq (Nat.mod w 256) 0xfe)

/-- The sides of a `JUMPI` that its condition `v` leaves open. -/
def sides (v : Word) (jump fall : Bool) : Bool :=
  Word.rec (fun n => Nat.rec fall (fun _ _ => jump) n) (ands jump fall) (ands jump fall) jump v

def onBranch (N : Nat) (ihf ihg : Step) (pc : Nat) (a : Frame) : Bool :=
  opAt N pc 0x57 <| pop a fun t a => ifConst t (fun t => pop a fun v a => sides v (ihg t a) (ihf (Nat.succ pc) a)) false

def isRet (v : Word) : Bool := Word.rec (fun _ => false) true false false v

/-- The number of words of a frame. -/
def height (a : Frame) : Nat := List.rec 0 (fun _ _ n => Nat.succ n) a

def onRet (N m pc : Nat) (a : Frame) : Bool :=
  opAt N pc 0x56 <| pop a fun t a => ands (isRet t) (Nat.beq (height a) m)

/-! ### Jumps to entries -/

/-- The entries after the first `k`. They are the tail of those after the first `k - 1`, which the kernel
remembers. -/
def after (es : List Entry) (k : Nat) : List Entry :=
  Nat.rec es (fun _ r => List.rec [] (fun _ r _ => r) r) k

/-- What `g` says about the entry `k`, if its program counter is `t`. -/
def entryAt (es : List Entry) (k t : Nat) (g : List AVal → Nat → Bool) : Bool :=
  Option.rec false (fun e => Entry.rec (fun pc frame rets => ands (Nat.beq pc t) (g frame rets)) e)
    (List.rec (motive := fun _ => Option Entry) none (fun e _ _ => some e) (after es k))

/-- `gotoCompat`, with the declared frame first. -/
def fits (e : List AVal) : Frame → Bool :=
  List.rec (fun a => List.rec true (fun _ _ _ => false) a)
    (fun x _ ih a => pop a fun v r =>
      AVal.rec (fun c => ifConst v (fun n => ands (Nat.beq n c.toNat) (ih r)) false) (ands (isRet v) (ih r)) (ih r)
        false x) e

def goes (es : List Entry) (m k t : Nat) (a : Frame) : Bool :=
  entryAt es k t fun frame rets => ands (Nat.beq rets m) (fits frame a)

/-- Even when the jump is never taken, `checkNode` asks for an entry `k`. -/
def onBranchTo (N : Nat) (es : List Entry) (m k : Nat) (ih : Step) (pc : Nat) (a : Frame) : Bool :=
  opAt N pc 0x57 <| pop a fun t a =>
    ifConst t (fun t => pop a fun v a =>
      ands (List.rec false (fun _ _ _ => true) (after es k)) <|
        sides v (goes es m k t a) (ih (Nat.succ pc) a)) false

def onJump (N : Nat) (es : List Entry) (m k pc : Nat) (a : Frame) : Bool :=
  opAt N pc 0x56 <| pop a fun t a => ifConst t (fun t => goes es m k t a) false

/-- `callCompat` in one pass, with the declared frame first. `r` is the return address, once it is known. What is
passed on is the return address and the frame below the callee's. -/
def called (e : List AVal) : Frame → Option Nat → (Option Nat → Frame → Bool) → Bool :=
  List.rec (fun a r k => k r a)
    (fun x _ ih a r k => pop a fun v s =>
      AVal.rec (fun c => ifConst v (fun n => ands (Nat.beq n c.toNat) (ih s r k)) false)
        (ifConst v (fun n => Option.rec (ih s (some n) k) (fun q => ands (Nat.beq n q) (ih s r k)) r) false)
        (ih s r k) false x) e

/-- `n` unknown words on top. -/
def unks (n : Nat) (a : Frame) : Frame := Nat.rec a (fun _ a => .unk :: a) n

def isDest : SFunc → Bool
  | .dest _ => true
  | _ => false

def onCall (N : Nat) (es : List Entry) (k : Nat) (f : SFunc) (ih : Step) (pc : Nat) (a : Frame) : Bool :=
  opAt N pc 0x56 <| pop a fun t a => ifConst t (fun t => ands (isDest f) <| entryAt es k t fun frame rets =>
    called frame a none fun r a => Option.rec true (fun r => ih r (unks rets a)) r) false

/-! ### The walk -/

/-- `checkNode`: a tree against the code `N`, with the entries `es` and `m` words left at a return. -/
def node (N : Nat) (es : List Entry) (m : Nat) (f : SFunc) : Step :=
  SFunc.rec (motive := fun _ => Step) (fun _ _ => onBranch N) (fun _ k => onBranchTo N es m k) (onLast N) (onNext N)
    (fun _ => onDest N) (onJump N es m) (onCall N es) (onRet N m) (fun p _ => onPc N p) (onUndefined N) f

def all (N : Nat) (es : List Entry) (c : Cert) : Bool :=
  List.rec true (fun p _ ih => ands (node N es p.1.rets p.2 p.1.pc (p.1.frame.map Word.of)) ih) c

/-- `Cert.check` for a code of at most `2 ^ 20` bytes. -/
def _root_.Blanc.Lift.Cert.checkNat (code : ByteArray) (c : Cert) : Bool :=
  ands (match c with
    | (e, _) :: _ => e.pc == 0 && e.frame == []
    | [] => false) <|
  pack 20 code.data.toList fun N r => ands r.isEmpty (all N c.entries c)

end

/-! ## Soundness -/

theorem and_true {b x : Bool} (hb : b = true) (hx : x = true) : (b && x) = true := by
  rw [hb, hx]
  rfl

theorem ands_iff {b x : Bool} : ands b x = true ↔ b = true ∧ x = true := by
  cases b <;> simp [ands]

/-! ### The number of a list of bytes -/

/-- The number of a list of bytes: the byte at `i` is at the bits from `8 * i` on. -/
def num : List UInt8 → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * num l

theorem num_take_add (m n : Nat) (l : List UInt8) :
    num (l.take (m + n)) = num (l.take m) + num ((l.drop m).take n) <<< (8 * m) := by
  induction m generalizing l with
  | zero => simp [num]
  | succ m ih =>
    cases l with
    | nil => simp [num]
    | cons b l =>
      rw [Nat.add_right_comm, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, num, num, ih,
        Nat.mul_add, ← Nat.add_assoc, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add,
        Nat.mul_comm 256 (_ * _), Nat.mul_assoc]

theorem pack_eq (d : Nat) (l : List UInt8) (k : Nat → List UInt8 → Bool) :
    pack d l k = k (num (l.take (2 ^ d))) (l.drop (2 ^ d)) := by
  induction d generalizing l k with
  | zero => cases l <;> rfl
  | succ d ih =>
    cases l with
    | nil => simp only [List.take_nil, List.drop_nil]; rfl
    | cons b l =>
      change pack d (b :: l) (fun x r => pack d r fun y r => k (x + y <<< (8 <<< d)) r) = _
      rw [ih, ih, List.drop_drop, Nat.shiftLeft_eq 8, Nat.pow_succ, Nat.mul_two, num_take_add]

theorem num_byte (l : List UInt8) (i : Nat) : num l >>> (8 * i) % 256 = (l[i]?.getD 0).toNat := by
  induction l generalizing i with
  | nil => simp [num]
  | cons b l ih =>
    have hb := b.toNat_lt
    cases i with
    | zero => simp [num]
    | succ i =>
      rw [List.getElem?_cons_succ, ← ih, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, num,
        show (b.toNat + 256 * num l) >>> 8 = num l by rw [Nat.shiftRight_eq_div_pow]; omega]

/-- `N` is the number of the code. -/
def Holds (code : ByteArray) (N : Nat) : Prop := ∀ i, N >>> (8 * i) % 256 = (code.byteD i).toNat

theorem holds_num (code : ByteArray) : Holds code (num code.data.toList) := by
  intro i
  rw [num_byte]
  unfold ByteArray.byteD
  split
  · next h =>
    rw [List.getElem?_eq_getElem (by simpa using h)]
    rfl
  · next h =>
    rw [List.getElem?_eq_none (by simpa using h)]
    rfl

/-! ### Reading an instruction -/

/-- `w` begins with the 33 bytes of the code from `pc` on. -/
def Window (N pc w : Nat) : Prop := ∀ m ≤ 264, w % 2 ^ m = N >>> (8 * pc) % 2 ^ m

set_option exponentiation.threshold 2312 in
theorem readAt_true {N pc : Nat} {k : Nat → Bool} (h : readAt N pc k = true) : ∃ w, Window N pc w ∧ k w = true := by
  have hforce : ∀ (n : Nat) (k : Nat → Bool), force n k = k n := fun n k => by cases n <;> rfl
  rw [readAt, hforce] at h
  refine ⟨_, fun m hm => ?_, h⟩
  have := Nat.div_add_mod pc 256
  have := Nat.mod_lt pc (show 0 < 256 by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  change ((N >>> (2048 * (pc / 256)) % 2 ^ 2312) >>> (8 * (pc % 256)) % 2 ^ m).testBit i = _
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < m
  · rw [show 2048 * (pc / 256) + (8 * (pc % 256) + i) = 8 * pc + i by omega]
    simp only [hi, decide_true, Bool.true_and, show 8 * (pc % 256) + i < 2312 by omega]
  · simp only [hi, decide_false, Bool.false_and]

theorem Window.byte {code : ByteArray} {N pc w : Nat} (hN : Holds code N) (hw : Window N pc w) {i : Nat} (hi : i ≤ 32) :
    w >>> (8 * i) % 256 = (code.byteD (pc + i)).toNat := by
  rw [← hN, Nat.mul_add, Nat.shiftRight_add]
  have h := congrArg (· >>> (8 * i)) (hw (8 * i + 8) (by omega))
  simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_right_div_self] using h

/-- Jaune's decoder as a function of the bytes from `pc` on. Past the end of code both sides are `STOP`. -/
theorem getOp_eq (code : ByteArray) (pc : Nat) :
    code.getOp pc = decodeAt (code.byteD pc) (code.byteD (pc + 1)) (code.sliceD (pc + 1) 32 0) := by
  by_cases h : pc < code.size
  · rw [getOp_eq_decodeAt h]
    unfold ByteArray.byteD
    rw [dite_eq_left h]
  · rw [show code.byteD pc = 0 by unfold ByteArray.byteD; exact dite_eq_right h]
    unfold ByteArray.getOp
    rw [dite_eq_right h]
    rfl

theorem opAt_true {code : ByteArray} {N pc c : Nat} {x : Bool} (hN : Holds code N) (h : opAt N pc c x = true) :
    code.getOp pc = decodeAt (UInt8.ofNat c) (code.byteD (pc + 1)) (code.sliceD (pc + 1) 32 0) ∧ x = true := by
  obtain ⟨w, hw, h⟩ := readAt_true h
  obtain ⟨hc, hx⟩ := ands_iff.mp h
  have hb := hw.byte hN (Nat.zero_le _)
  rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at hb
  have hc : w % 256 = c := Nat.eq_of_beq_eq_true hc
  rw [getOp_eq, ← hc, hb, UInt8.ofNat_toNat]
  exact ⟨rfl, hx⟩

theorem marked_pos (bs : Bytes) : 0 < marked bs := by
  induction bs with
  | nil => exact Nat.one_pos
  | cons b bs ih =>
    change 0 < b.toNat + 256 * marked bs
    omega

/-- `marked` gives the bytes of a push back. -/
theorem marked_inj (bs : Bytes) (n x : Nat) (h : marked bs = x % 2 ^ (8 * n) + 2 ^ (8 * n)) :
    bs = (List.range n).map fun i => UInt8.ofNat (x >>> (8 * i)) := by
  induction bs generalizing n x with
  | nil =>
    have := Nat.one_lt_two_pow_iff (n := 8 * n)
    change 1 = _ at h
    obtain rfl : n = 0 := by omega
    rfl
  | cons b bs ih =>
    change b.toNat + 256 * marked bs = _ at h
    have hb := b.toNat_lt
    have hpos := marked_pos bs
    cases n with
    | zero => simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one] at h; omega
    | succ n =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2 ^ 8), Nat.mod_mul] at h
      have hx : marked bs = (x >>> 8) % 2 ^ (8 * n) + 2 ^ (8 * n) := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      have hbx : b = UInt8.ofNat x := by
        rw [← UInt8.toNat_inj, UInt8.toNat_ofNat']; omega
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, ih n _ hx]
      simp only [hbx, Nat.mul_zero, Nat.shiftRight_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.mul_succ, Nat.add_comm _ 8, Nat.shiftRight_add]

/-- `pushed` computes modulo `2 ^ 256`. -/
theorem pushed_mod (bs : Bytes) (x : Nat) : pushed bs (x % 2 ^ 256) % 2 ^ 256 = pushed bs x % 2 ^ 256 := by
  induction bs generalizing x with
  | nil => exact Nat.mod_mod _ _
  | cons b bs ih =>
    change pushed bs (256 * (x % 2 ^ 256) + b.toNat) % 2 ^ 256 = pushed bs (256 * x + b.toNat) % 2 ^ 256
    rw [← ih, ← ih (256 * x + b.toNat)]
    congr 2
    omega

theorem pushed_lt (bs : Bytes) (x : Nat) : pushed bs x < (x + 1) * 2 ^ (8 * bs.length) := by
  induction bs generalizing x with
  | nil => change x < _; simp
  | cons b bs ih =>
    have hb := b.toNat_lt
    refine Nat.lt_of_lt_of_le (ih (256 * x + b.toNat)) ?_
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ 8, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The word with these limbs, the highest first. -/
def limbs (a b c d : UInt64) : U256 := ((a, b), (c, d))

theorem toNat_limbs (a b c d : UInt64) :
    (limbs a b c d).toNat = ((a.toNat * 2 ^ 64 + b.toNat) * 2 ^ 64 + c.toNat) * 2 ^ 64 + d.toNat := by
  have join {x y k : Nat} (h : y < 2 ^ k) : x <<< k ||| y = x * 2 ^ k + y := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  have hab : a.toNat <<< 64 ||| b.toNat = a.toNat * 2 ^ 64 + b.toNat := join b.toNat_lt
  have hcd : c.toNat <<< 64 ||| d.toNat = c.toNat * 2 ^ 64 + d.toNat := join d.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  change (a.toNat <<< 64 ||| b.toNat) <<< 128 ||| (c.toNat <<< 64 ||| d.toNat) = _
  rw [hab, hcd, join (by omega)]
  omega

/-- A limb after the next byte: what moves up from the limb below fills the low bits. -/
theorem toNat_limb (a : UInt64) (n : Nat) (hn : n < 2 ^ 8) :
    (a.toNat <<< 8 % 2 ^ 64) ||| n = a.toNat * 2 ^ 8 % 2 ^ 64 + n := by
  rw [Nat.shiftLeft_eq, show a.toNat * 2 ^ 8 % 2 ^ 64 = (a.toNat % 2 ^ 56) <<< 8 by rw [Nat.shiftLeft_eq]; omega,
    Nat.shiftLeft_add_eq_or_of_lt hn]

theorem toNat_go (bs : Bytes) (a b c d : UInt64) :
    (Bytes.toU256.go a b c d bs).toNat = pushed bs (limbs a b c d).toNat % 2 ^ 256 := by
  induction bs generalizing a b c d with
  | nil => exact (Nat.mod_eq_of_lt (U256.toNat_lt _)).symm
  | cons x bs ih =>
    have := a.toNat_lt
    have := b.toNat_lt
    have := c.toNat_lt
    have := d.toNat_lt
    have := x.toNat_lt
    have up (a b : UInt64) : (a <<< 8 ||| b >>> 56).toNat = a.toNat * 2 ^ 8 % 2 ^ 64 + b.toNat / 2 ^ 56 := by
      have := b.toNat_lt
      rw [← toNat_limb _ _ (by omega), ← Nat.shiftRight_eq_div_pow]
      rfl
    have last : (d <<< 8 ||| x.toUInt64).toNat = d.toNat * 2 ^ 8 % 2 ^ 64 + x.toNat := by
      rw [← toNat_limb _ _ (by omega)]
      rfl
    rw [Bytes.toU256.go, ih, ← pushed_mod bs (limbs _ _ _ _).toNat]
    change _ = pushed bs (256 * (limbs a b c d).toNat + x.toNat) % 2 ^ 256
    rw [← pushed_mod bs (256 * _ + _)]
    congr 2
    simp only [toNat_limbs, up, last]
    omega

/-- The word that a push leaves. -/
theorem toNat_toU256 {bs : Bytes} (h : bs.length ≤ 32) : bs.toU256.toNat = pushed bs 0 := by
  rw [Bytes.toU256, toNat_go, show (limbs 0 0 0 0).toNat = 0 from rfl]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (pushed_lt bs 0) ?_)
  rw [Nat.zero_add, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ### The stack -/

/-- The frame of `checkNode` with its constants as natural numbers. -/
def frame (a : List AVal) : Frame := a.map Word.of

theorem pop_true {a : List AVal} {k : Word → Frame → Bool} (h : pop (frame a) k = true) :
    ∃ v r, a = v :: r ∧ k (.of v) (frame r) = true := by
  cases a with
  | nil => cases h
  | cons v r => exact ⟨v, r, rfl, h⟩

theorem pops_true {n : Nat} {a : List AVal} {k : Frame → Bool} (h : pops n (frame a) k = true) :
    n ≤ a.length ∧ k (frame (a.drop n)) = true := by
  induction n generalizing a with
  | zero => exact ⟨Nat.zero_le _, h⟩
  | succ n ih =>
    cases a with
    | nil => cases h
    | cons v a => exact ⟨Nat.succ_le_succ (ih h).1, (ih h).2⟩

theorem nth_true {i : Nat} {a : List AVal} {k : Word → Bool} (h : nth i (frame a) k = true) :
    ∃ v, a[i]? = some v ∧ k (.of v) = true := by
  induction i generalizing a with
  | zero => cases a with
    | nil => cases h
    | cons v a => exact ⟨v, rfl, h⟩
  | succ i ih => cases a with
    | nil => cases h
    | cons v a => exact ih h

theorem exchange_true {i : Nat} {v : AVal} {a : List AVal} {k : Word → Frame → Bool}
    (h : exchange i (.of v) (frame a) k = true) : ∃ u, a[i]? = some u ∧ k (.of u) (frame (a.set i v)) = true := by
  induction i generalizing a k with
  | zero => cases a with
    | nil => cases h
    | cons u a => exact ⟨u, rfl, h⟩
  | succ i ih => cases a with
    | nil => cases h
    | cons u a =>
      obtain ⟨t, ht, hk⟩ := ih h
      exact ⟨t, ht, hk⟩

theorem ifConst_true {v : AVal} {k : Nat → Bool} (h : ifConst (.of v) k false = true) :
    ∃ c, v = .const c ∧ k c.toNat = true := by
  cases v with
  | const c => exact ⟨c, rfl, h⟩
  | _ => cases h

theorem isRet_true {v : AVal} (h : isRet (.of v) = true) : v = .ret := by
  cases v with
  | ret => rfl
  | _ => cases h

/-! ### Instructions -/

/-- What the `true` of a row says: `n` is the instruction in the code, and one of the two functions accepts the frame
that `checkNode` goes on with. -/
def Sound (r : Row) (n : NextOp) : Prop :=
  ∀ (x : UInt8) (a : List AVal) (k z : Frame → Bool), r x.toNat (frame a) k z = true →
    (∀ i bs, decodeAt x i bs = some (.next n)) ∧ ∃ b, absNext n a = some b ∧
      ((∀ f, nextFrames n f b = [b]) ∧ k (frame b) = true ∨
        n = .plain (.dup 0) ∧ ∃ r, b = .unk :: .unk :: r ∧ z (frame r) = true)

/-- Every row first compares the byte. -/
theorem Sound.of {c : Nat} {n : NextOp} {g : Frame → (Frame → Bool) → (Frame → Bool) → Bool}
    (byte : ∀ i bs, decodeAt (UInt8.ofNat c) i bs = some (.next n))
    (step : ∀ (a : List AVal) (k z : Frame → Bool), g (frame a) k z = true → ∃ b, absNext n a = some b ∧
      ((∀ f, nextFrames n f b = [b]) ∧ k (frame b) = true ∨
        n = .plain (.dup 0) ∧ ∃ r, b = .unk :: .unk :: r ∧ z (frame r) = true)) :
    Sound (fun b a k z => ands (Nat.beq b c) (g a k z)) n := by
  intro x a k z h
  obtain ⟨hx, h⟩ := ands_iff.mp h
  exact ⟨by rw [← UInt8.ofNat_toNat (x := x), Nat.eq_of_beq_eq_true hx]; exact byte, step a k z h⟩

/-- What `checkNode` goes on with after an instruction that pops `n` words, and pushes a word that is not known if
`up` says so. -/
theorem absNext_pops {op : NextOp} {n : Nat} {up : Bool} {a : List AVal} (hn : n ≤ a.length)
    (shape : nextShape op = some (.pops n up)) (value : foldConst op a = none) (hop : ∀ bs hb, op ≠ .push bs hb) :
    absNext op a = some ((if up then [.unk] else []) ++ a.drop n) := by
  have hs : absShape (.pops n up) a = some ((if up then [.unk] else []) ++ a.drop n) := ite_eq_left hn
  cases op with
  | push bs hb => exact absurd rfl (hop bs hb)
  | _ =>
    simp only [absNext, shape, hs, value, Option.bind_eq_bind, Option.bind_some]
    rfl

theorem takes_sound {c n : Nat} {op : NextOp} (byte : ∀ i bs, decodeAt (UInt8.ofNat c) i bs = some (.next op))
    (shape : nextShape op = some (.pops n false)) (value : ∀ a, foldConst op a = none)
    (hop : ∀ bs hb, op ≠ .push bs hb) (one : ∀ b f, nextFrames op f b = [b]) : Sound (takes c n) op :=
  .of byte fun a _ _ h =>
    have h := pops_true h
    ⟨_, absNext_pops h.1 shape (value a) hop, .inl ⟨one _, h.2⟩⟩

theorem makes_sound {c n : Nat} {op : NextOp} (byte : ∀ i bs, decodeAt (UInt8.ofNat c) i bs = some (.next op))
    (shape : nextShape op = some (.pops n true)) (value : ∀ a, foldConst op a = none)
    (hop : ∀ bs hb, op ≠ .push bs hb) (one : ∀ b f, nextFrames op f b = [b]) : Sound (makes c n) op :=
  .of byte fun a k _ h =>
    have h := pops_true (k := fun a => k (.unk :: a)) h
    ⟨_, absNext_pops h.1 shape (value a) hop, .inl ⟨one _, h.2⟩⟩

/-- `g` on two constants, and a word that is not known otherwise. -/
def both (g : U256 → U256 → U256) : AVal → AVal → AVal
  | .const m, .const n => .const (g m n)
  | _, _ => .unk

theorem folds_sound {c : Nat} {f : Nat → Nat → Nat} {op : NextOp} (g : U256 → U256 → U256)
    (byte : ∀ i bs, decodeAt (UInt8.ofNat c) i bs = some (.next op)) (value : ∀ x y, (g x y).toNat = f x.toNat y.toNat)
    (step : ∀ x y a, absNext op (x :: y :: a) = some (both g x y :: a)) (one : ∀ b f, nextFrames op f b = [b]) :
    Sound (folds c f) op :=
  .of byte fun a k _ h => by
    obtain ⟨x, _, rfl, h'⟩ := pop_true h
    obtain ⟨y, a, rfl, h'⟩ := pop_true h'
    refine ⟨_, step x y a, .inl ⟨one _, ?_⟩⟩
    cases x with
    | const m => cases y with
      | const n =>
        change k (.const (g m n).toNat :: frame a) = true
        rw [value]
        exact h'
      | _ => exact h'
    | _ => cases y <;> exact h'

theorem toNat_flag {p : Prop} [Decidable p] {b : Bool} (h : p ↔ b = true) :
    (if p then (1 : U256) else 0).toNat = flag b := by
  cases b with
  | true => rw [ite_eq_left (h.mpr rfl)]; rfl
  | false => rw [ite_eq_right fun hp => nomatch h.mp hp]; rfl

theorem toNat_eqCheck (x y : U256) : (U256.eqCheck x y).toNat = flag (Nat.beq x.toNat y.toNat) :=
  toNat_flag ⟨fun h => h ▸ Nat.beq_refl _, fun h => U256.toNat_inj _ _ (Nat.eq_of_beq_eq_true h)⟩

theorem toNat_ltCheck (x y : U256) : (U256.ltCheck x y).toNat = flag (Nat.blt x.toNat y.toNat) :=
  toNat_flag (U256.lt_iff_toNat_lt_toNat.trans (iff_of_eq Nat.blt_eq.symm))

theorem toNat_div (x y : U256) : (x / y).toNat = x.toNat / y.toNat := by
  by_cases h : y = 0
  · subst h
    change (U256.divMod x 0).1.toNat = x.toNat / 0
    rw [U256.divMod, ite_eq_left rfl, Nat.div_zero]
    rfl
  · exact U256.toNat_div h

theorem isZero_sound : Sound isZero (.plain .iszero) :=
  .of (fun _ _ => rfl) fun a k _ h => by
    obtain ⟨v, a, rfl, h⟩ := pop_true h
    cases v with
    | const c =>
      refine ⟨.const (U256.eqCheck c 0) :: a, rfl, .inl ⟨fun _ => rfl, ?_⟩⟩
      rw [← h]
      change k (.const (U256.eqCheck c 0).toNat :: frame a) = _
      rw [toNat_eqCheck]
      rfl
    | ret => exact ⟨.unk :: a, rfl, .inl ⟨fun _ => rfl, h⟩⟩
    | unk => exact ⟨.unk :: a, rfl, .inl ⟨fun _ => rfl, h⟩⟩
    | nonzero => exact ⟨.const 0 :: a, rfl, .inl ⟨fun _ => rfl, h⟩⟩

theorem dup_byte (i : Fin 16) (x : UInt8) (bs : Bytes) :
    decodeAt (UInt8.ofNat (Nat.add 0x80 i.val)) x bs = some (.next (.plain (.dup i))) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | ⟨n + 16, h⟩ => exact absurd h (by omega)

theorem swap_byte (i : Fin 16) (x : UInt8) (bs : Bytes) :
    decodeAt (UInt8.ofNat (Nat.add 0x90 i.val)) x bs = some (.next (.plain (.swap i))) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | ⟨n + 16, h⟩ => exact absurd h (by omega)

theorem log_byte (i : Fin 5) (x : UInt8) (bs : Bytes) :
    decodeAt (UInt8.ofNat (Nat.add 0xa0 i.val)) x bs = some (.next (.plain (.log i))) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

theorem dup_sound (i : Fin 16) : Sound (dup i) (.plain (.dup i)) :=
  .of (dup_byte i) fun a k z h => by
    have next (v : AVal) (hv : a[i.val]? = some v) : absNext (.plain (.dup i)) a = some (v :: a) := by
      change (a[i.val]?.map (· :: a)).bind (fun b => some b) = _
      rw [hv]
      rfl
    obtain ⟨_ | i, hi⟩ := i
    · obtain ⟨v, a, rfl, h⟩ := pop_true h
      refine ⟨_, next v rfl, ?_⟩
      cases v with
      | unk => exact .inr ⟨rfl, a, rfl, h⟩
      | _ => exact .inl ⟨fun f => by unfold nextFrames; split <;> first | rfl | (rename_i h; cases h), h⟩
    · obtain ⟨v, hv, h⟩ := nth_true (k := fun v => k (v :: frame a)) h
      exact ⟨_, next v hv, .inl ⟨fun _ => rfl, h⟩⟩

theorem swap_sound (i : Fin 16) : Sound (swap i) (.plain (.swap i)) :=
  .of (swap_byte i) fun a k z h => by
    obtain ⟨v, a, rfl, h⟩ := pop_true h
    obtain ⟨u, hu, h⟩ := exchange_true (k := fun u a => k (u :: a)) h
    refine ⟨u :: a.set i v, ?_, .inl ⟨fun _ => rfl, h⟩⟩
    change ((a[i.val]?).bind fun y => some (y :: a.set i v)).bind (fun b => some b) = _
    rw [hu]
    rfl

theorem plainRow_sound {p : PlainOp} (hp : p ≠ .pc) : Sound (plainRow p) (.plain p) := by
  cases p with
  | pc => exact absurd rfl hp
  | dup i => exact dup_sound i
  | swap i => exact swap_sound i
  | log i => exact takes_sound (log_byte i) rfl (fun _ => rfl) nofun fun _ _ => rfl
  | iszero => exact isZero_sound
  | add => exact folds_sound (· + ·) (fun _ _ => rfl) U256.toNat_add (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | mul => exact folds_sound (· * ·) (fun _ _ => rfl) U256.toNat_mul (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | sub => exact folds_sound (· - ·) (fun _ _ => rfl) U256.toNat_sub (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | div => exact folds_sound (· / ·) (fun _ _ => rfl) toNat_div (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | lt => exact folds_sound .ltCheck (fun _ _ => rfl) toNat_ltCheck (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | gt =>
    exact folds_sound .gtCheck (fun _ _ => rfl) (fun x y => toNat_ltCheck y x) (by rintro ⟨⟩ ⟨⟩ _ <;> rfl)
      fun _ _ => rfl
  | eq => exact folds_sound .eqCheck (fun _ _ => rfl) toNat_eqCheck (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | and => exact folds_sound .and (fun _ _ => rfl) U256.toNat_and (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | or => exact folds_sound .or (fun _ _ => rfl) U256.toNat_or (by rintro ⟨⟩ ⟨⟩ _ <;> rfl) fun _ _ => rfl
  | _ => first
    | exact makes_sound (fun _ _ => rfl) rfl (fun _ => rfl) nofun fun _ _ => rfl
    | exact takes_sound (fun _ _ => rfl) rfl (fun _ => rfl) nofun fun _ _ => rfl

theorem messageRow_sound (x : MessageOp) : Sound (messageRow x) (.message x) := by
  cases x <;> exact makes_sound (fun _ _ => rfl) rfl (fun _ => rfl) nofun fun _ _ => rfl

/-! ### Nodes -/

/-- What is left to check of the tree `f` implies its `checkNode`. -/
def Implies (code : ByteArray) (es : List Entry) (m : Nat) (s : Step) (f : SFunc) : Prop :=
  ∀ pc a, s pc (frame a) = true → checkNode code es m pc a f = true

variable {code : ByteArray} {N : Nat} {es : List Entry} {m : Nat}

theorem checkNode_next {n : NextOp} {f : SFunc} {pc : Nat} {a b : List AVal} (op : code.getOp pc = some (.next n))
    (free : nextPcFree n = true) (next : absNext n a = some b)
    (rest : ∀ c ∈ nextFrames n f b, checkNode code es m (pc + n.size) c f = true) :
    checkNode code es m pc a (.next n f) = true := by
  have op : nextAt code pc n = true := by
    unfold nextAt
    rw [op]
    exact decide_eq_true rfl
  change (nextAt code pc n && nextPcFree n && match absNext n a with
    | some b => (nextFrames n f b).all fun c => checkNode code es m (pc + n.size) c f
    | none => false) = true
  rw [next]
  exact and_true (and_true op free) (List.all_eq_true.mpr rest)

theorem free_of_plain {p : PlainOp} (hp : p ≠ .pc) : nextPcFree (.plain p) = true := by
  cases p with
  | pc => exact absurd rfl hp
  | _ => rfl

theorem decodeAt_push {x : UInt8} (h : 95 ≤ x.toNat) (h' : x.toNat ≤ 127) (i : UInt8) (l : Bytes) :
    ∃ hl, decodeAt x i l = some (.next (.push (l.take (x.toNat - 95)) hl)) := by
  have all : ∀ n : Fin 33, (UInt8.ofNat (95 + n)).toOpClass = .push := by decide
  have hx := all ⟨x.toNat - 95, by omega⟩
  rw [show 95 + (x.toNat - 95) = x.toNat by omega, UInt8.ofNat_toNat] at hx
  refine ⟨by rw [List.length_take]; omega, ?_⟩
  unfold decodeAt
  split <;> rename_i hc <;> first | rfl | (rw [hx] at hc; cases hc)

theorem push_true (hN : Holds code N) {pc w : Nat} (hw : Window N pc w) {bs : Bytes} (hbs : bs.length ≤ 32) {x : Bool}
    (h : push bs w x = true) :
    code.getOp pc = some (.next (.push bs hbs)) ∧ Nat.add pc (Nat.sub (Nat.mod w 256) 94) = pc + (bs.length + 1) ∧
      x = true := by
  obtain ⟨hle, h⟩ := ands_iff.mp h
  obtain ⟨hm, hx⟩ := ands_iff.mp h
  have hle : 95 ≤ w % 256 := Nat.le_of_ble_eq_true hle
  have hm : marked bs = (w >>> 8) % (1 <<< (8 * (w % 256 - 95))) + 1 <<< (8 * (w % 256 - 95)) :=
    Nat.eq_of_beq_eq_true hm
  rw [Nat.one_shiftLeft] at hm
  have hbytes := marked_inj bs _ _ hm
  have hlen : bs.length = w % 256 - 95 := by
    rw [hbytes, List.length_map, List.length_range]
  have hb := hw.byte hN (Nat.zero_le _)
  rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at hb
  have hslice : (code.sliceD (pc + 1) 32 0).take ((code.byteD pc).toNat - 95) = bs := by
    rw [← hb, ← hlen]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbs
    rw [hk, sliceD_take, sliceD_eq_map_byteD, hbytes, List.length_map, List.length_range]
    apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', Nat.add_assoc, ← hw.byte hN (i := 1 + i) (by omega), Nat.mul_add,
      Nat.shiftRight_add]
  obtain ⟨_, op⟩ :=
    decodeAt_push (x := code.byteD pc) (by omega) (by omega) (code.byteD (pc + 1)) (code.sliceD (pc + 1) 32 0)
  refine ⟨?_, ?_, hx⟩
  · rw [getOp_eq, op]
    simp only [hslice]
  · change pc + (w % 256 - 94) = _
    omega

theorem onNext_sound (hN : Holds code N) (n : NextOp) {f : SFunc} {ih : Step} (hf : Implies code es m ih f) :
    Implies code es m (onNext N n f ih) (.next n f) := by
  intro pc a h
  obtain ⟨w, hw, h⟩ := readAt_true h
  have hb := hw.byte hN (Nat.zero_le _)
  rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at hb
  cases n with
  | plain p =>
    have hp : p ≠ .pc := by rintro rfl; cases h
    replace h : plainRow p (w % 256) (frame a) (ih (pc + 1)) _ = true := h
    rw [hb] at h
    obtain ⟨byte, b, next, hk⟩ := plainRow_sound hp _ _ _ _ h
    refine checkNode_next ((getOp_eq _ _).trans (byte _ _)) (free_of_plain hp) next ?_
    rcases hk with ⟨one, hk⟩ | ⟨hd, r, rfl, hk⟩
    · rw [one]
      exact fun c hc => List.mem_singleton.mp hc ▸ hf _ _ hk
    · cases hd
      unfold nextFrames
      cases hz : zeroTest (.plain (.dup 0)) f with
      | false =>
        rw [hz] at hk
        exact fun c hc => List.mem_singleton.mp hc ▸ hf _ _ hk
      | true =>
        rw [hz] at hk
        obtain ⟨h0, h1⟩ := ands_iff.mp hk
        intro c hc
        rcases List.mem_pair.mp hc with rfl | rfl
        · exact hf _ _ h0
        · exact hf _ _ h1
  | message x =>
    replace h : messageRow x (w % 256) (frame a) (ih (pc + 1)) _ = true := h
    rw [hb] at h
    obtain ⟨byte, b, next, h⟩ := messageRow_sound x _ _ _ _ h
    rcases h with ⟨one, h⟩ | ⟨hd, _⟩
    · refine checkNode_next ((getOp_eq _ _).trans (byte _ _)) rfl next ?_
      rw [one]
      exact fun c hc => List.mem_singleton.mp hc ▸ hf _ _ h
    · cases hd
  | push bs hbs =>
    obtain ⟨op, hpc, h⟩ := push_true hN hw hbs h
    refine checkNode_next op rfl rfl fun c hc => List.mem_singleton.mp hc ▸ hf _ _ ?_
    change ih (pc + (bs.length + 1)) (.const bs.toU256.toNat :: frame a) = true
    rw [toNat_toU256 hbs, ← hpc]
    exact h
  | _ => cases h

theorem jumpAt_of {pc : Nat} {j : JumpOp} {x : Bool} (hN : Holds code N) (h : opAt N pc j.toUInt8.toNat x = true) :
    jumpAt code pc j = true ∧ x = true := by
  obtain ⟨op, hx⟩ := opAt_true hN h
  refine ⟨?_, hx⟩
  rw [UInt8.ofNat_toNat] at op
  have : code.getOp pc = some (.jump j) := by rw [op]; cases j <;> rfl
  unfold jumpAt
  rw [this]
  exact decide_eq_true rfl

theorem onLast_sound (hN : Holds code N) (l : HaltOp) : Implies code es m (onLast N l) (.last l) := by
  intro pc a h
  have : code.getOp pc = some (.halt l) := by rw [(opAt_true hN h).1]; cases l <;> rfl
  change haltAt code pc l = true
  unfold haltAt
  rw [this]
  exact decide_eq_true rfl

theorem onDest_sound (hN : Holds code N) {f : SFunc} {ih : Step} (hf : Implies code es m ih f) :
    Implies code es m (onDest N ih) (.dest f) := by
  intro pc a h
  obtain ⟨op, h⟩ := jumpAt_of (j := .jumpdest) hN h
  exact and_true op (hf _ _ h)

theorem onPc_sound (hN : Holds code N) (p : Nat) {f : SFunc} {ih : Step} (hf : Implies code es m ih f) :
    Implies code es m (onPc N p ih) (.pcAt p f) := by
  intro pc a h
  obtain ⟨op, h⟩ := opAt_true hN h
  obtain ⟨hp, h⟩ := ands_iff.mp h
  have op : nextAt code pc (.plain .pc) = true := by
    unfold nextAt
    rw [op]
    rfl
  obtain rfl := Nat.eq_of_beq_eq_true hp
  refine and_true (and_true op (beq_self_eq_true p)) (hf (p + 1) (.const p.toU256 :: a) ?_)
  rw [← h]
  change ih (p + 1) (.const p.toU256.toNat :: frame a) = _
  rw [U256.toNat_toU256]
  rfl

theorem decodeAt_isNone (x : UInt8) (h : (decodeAt x 0 []).isNone = true) (i : UInt8) (bs : Bytes) :
    (decodeAt x i bs).isNone = true := by
  unfold decodeAt at h ⊢
  split <;> rename_i hc
  · split at h <;> rename_i hc' <;> rw [hc] at hc' <;> cases hc'
    split at h <;> first | cases h | exact h
  all_goals
    split at h <;> rename_i hc' <;> first | exact h | (rw [hc] at hc'; cases hc')

theorem onUndefined_sound (hN : Holds code N) : Implies code es m (onUndefined N) .undefined := by
  intro pc a h
  obtain ⟨w, hw, h⟩ := readAt_true h
  have hb := hw.byte hN (Nat.zero_le _)
  rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at hb
  change (code.getOp pc).isNone = true
  rw [getOp_eq]
  apply decodeAt_isNone
  replace h : Bool.rec (decodeAt (UInt8.ofNat (w % 256)) 0 []).isNone true (Nat.beq (w % 256) 0xfe) = true := h
  cases hc : Nat.beq (w % 256) 0xfe with
  | false =>
    rw [hc, hb, UInt8.ofNat_toNat] at h
    exact h
  | true =>
    rw [← UInt8.ofNat_toNat (x := code.byteD pc), ← hb, Nat.eq_of_beq_eq_true hc]
    rfl

/-- A side that `checkNode` looks at was accepted. -/
theorem sides_true {v : AVal} {jump fall : Bool} (h : sides (.of v) jump fall = true) :
    (v.jumps? == some true || fall) = true ∧ (v.jumps? == some false || jump) = true := by
  cases v with
  | const c =>
    by_cases hc : c = 0
    · subst hc
      exact ⟨h, rfl⟩
    · have hn : c.toNat ≠ 0 := fun h0 => hc (U256.toNat_inj c 0 h0)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn
      replace h : Nat.rec (motive := fun _ => Bool) fall (fun _ _ => jump) c.toNat = true := h
      rw [hn] at h
      have hj : AVal.jumps? (.const c) = some true := congrArg some (bne_iff_ne.mpr hc)
      rw [hj]
      exact ⟨rfl, h⟩
  | nonzero => exact ⟨rfl, h⟩
  | _ => exact (ands_iff.mp h).symm

theorem onBranch_sound (hN : Holds code N) {f g : SFunc} {ihf ihg : Step} (hf : Implies code es m ihf f)
    (hg : Implies code es m ihg g) : Implies code es m (onBranch N ihf ihg) (.branch f g) := by
  intro pc a h
  obtain ⟨op, h⟩ := jumpAt_of (j := .jumpi) hN h
  obtain ⟨t, a, rfl, h1⟩ := pop_true h
  obtain ⟨t, rfl, h2⟩ := ifConst_true h1
  obtain ⟨v, a, rfl, h3⟩ := pop_true h2
  obtain ⟨fall, jump⟩ := sides_true h3
  have fall : (v.jumps? == some true || checkNode code es m (pc + 1) a f) = true := by
    rw [Bool.or_eq_true] at fall ⊢
    exact fall.imp_right (hf _ _)
  have jump : (v.jumps? == some false || checkNode code es m t.toNat a g) = true := by
    rw [Bool.or_eq_true] at jump ⊢
    exact jump.imp_right (hg _ _)
  exact and_true (and_true op fall) jump

theorem height_eq (a : List AVal) : height (frame a) = a.length := by
  induction a with
  | nil => rfl
  | cons v a ih => exact congrArg Nat.succ ih

theorem onRet_sound (hN : Holds code N) : Implies code es m (onRet N m) .ret := by
  intro pc a h
  obtain ⟨op, h⟩ := jumpAt_of (j := .jump) hN h
  obtain ⟨t, a, rfl, h1⟩ := pop_true h
  obtain ⟨ht, h2⟩ := ands_iff.mp h1
  obtain rfl := isRet_true ht
  have : a.length = m := (height_eq a).symm.trans (Nat.eq_of_beq_eq_true h2)
  exact and_true op (beq_iff_eq.mpr this)

/-! ### Jumps to entries -/

theorem after_eq (es : List Entry) (k : Nat) : after es k = es.drop k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have tail (l : List Entry) : (List.rec [] (fun _ r _ => r) l : List Entry) = l.tail := by cases l <;> rfl
    exact (tail _).trans ((congrArg List.tail ih).trans List.tail_drop)

theorem entryAt_true {k t : Nat} {g : List AVal → Nat → Bool} (h : entryAt es k t g = true) :
    ∃ e, es[k]? = some e ∧ e.pc = t ∧ g e.frame e.rets = true := by
  unfold entryAt at h
  rw [after_eq] at h
  rw [← List.head?_drop]
  cases hd : es.drop k with
  | nil => rw [hd] at h; cases h
  | cons e r =>
    rw [hd] at h
    exact ⟨e, rfl, Nat.eq_of_beq_eq_true (ands_iff.mp h).1, (ands_iff.mp h).2⟩

theorem fits_true {e a : List AVal} (h : fits e (frame a) = true) : gotoCompat a e = true := by
  induction e generalizing a with
  | nil => cases a with
    | nil => rfl
    | cons v a => cases h
  | cons x e ih =>
    obtain ⟨v, a, rfl, h1⟩ := pop_true h
    cases x with
    | const c =>
      obtain ⟨d, rfl, h2⟩ := ifConst_true h1
      obtain ⟨hc, h3⟩ := ands_iff.mp h2
      obtain rfl := U256.toNat_inj _ _ (Nat.eq_of_beq_eq_true hc)
      exact and_true (beq_self_eq_true d) (ih h3)
    | ret =>
      obtain ⟨hv, h2⟩ := ands_iff.mp h1
      obtain rfl := isRet_true hv
      exact ih h2
    | unk => cases v <;> exact ih h1
    | nonzero => cases h1

theorem goes_true {k : Nat} {t : U256} {a : List AVal} (h : goes es m k t.toNat (frame a) = true) :
    ∃ e, es[k]? = some e ∧ (e.pc == t.toNat && e.rets == m && gotoCompat a e.frame) = true := by
  obtain ⟨e, he, hpc, h⟩ := entryAt_true h
  obtain ⟨hm, h⟩ := ands_iff.mp h
  exact ⟨e, he, and_true (and_true (beq_iff_eq.mpr hpc) (beq_iff_eq.mpr (Nat.eq_of_beq_eq_true hm))) (fits_true h)⟩

theorem onJump_sound (hN : Holds code N) (k : Nat) : Implies code es m (onJump N es m k) (.jump k) := by
  intro pc a h
  obtain ⟨op, h⟩ := jumpAt_of (j := .jump) hN h
  obtain ⟨t, a, rfl, h1⟩ := pop_true h
  obtain ⟨t, rfl, h2⟩ := ifConst_true h1
  obtain ⟨e, he, h3⟩ := goes_true h2
  rw [checkNode, op]
  · exact h3
  · exact he

theorem onBranchTo_sound (hN : Holds code N) (k : Nat) {f : SFunc} {ih : Step} (hf : Implies code es m ih f) :
    Implies code es m (onBranchTo N es m k ih) (.branchTo f k) := by
  intro pc a h
  obtain ⟨op, h⟩ := jumpAt_of (j := .jumpi) hN h
  obtain ⟨t, a, rfl, h1⟩ := pop_true h
  obtain ⟨t, rfl, h2⟩ := ifConst_true h1
  obtain ⟨v, a, rfl, h3⟩ := pop_true h2
  obtain ⟨known, h4⟩ := ands_iff.mp h3
  obtain ⟨fall, jump⟩ := sides_true h4
  have fall : (v.jumps? == some true || checkNode code es m (pc + 1) a f) = true := by
    rw [Bool.or_eq_true] at fall ⊢
    exact fall.imp_right (hf _ _)
  have jump : ∃ e, es[k]? = some e ∧
      (v.jumps? == some false || (e.pc == t.toNat && e.rets == m && gotoCompat a e.frame)) = true := by
    rw [Bool.or_eq_true] at jump
    rcases jump with jump | jump
    · rw [after_eq] at known
      cases hd : es.drop k with
      | nil => rw [hd] at known; cases known
      | cons e r => exact ⟨e, by rw [← List.head?_drop, hd]; rfl, by rw [jump, Bool.true_or]⟩
    · obtain ⟨e, he, h⟩ := goes_true jump
      exact ⟨e, he, by rw [h, Bool.or_true]⟩
  obtain ⟨e, he, jump⟩ := jump
  rw [checkNode]
  · exact and_true (and_true op jump) fall
  · exact he

theorem called_some {e a : List AVal} {q : U256} {k : Option Nat → Frame → Bool}
    (h : called e (frame a) (some q.toNat) k = true) :
    e.length ≤ a.length ∧ callCompat q a e = true ∧ k (some q.toNat) (frame (a.drop e.length)) = true := by
  induction e generalizing a with
  | nil => exact ⟨Nat.zero_le _, by cases a <;> rfl, h⟩
  | cons x e ih =>
    obtain ⟨v, a, rfl, h1⟩ := pop_true h
    cases x with
    | const c =>
      obtain ⟨d, rfl, h2⟩ := ifConst_true h1
      obtain ⟨hc, h3⟩ := ands_iff.mp h2
      obtain rfl := U256.toNat_inj _ _ (Nat.eq_of_beq_eq_true hc)
      obtain ⟨hl, hr, hk⟩ := ih h3
      exact ⟨Nat.succ_le_succ hl, and_true (beq_self_eq_true _) hr, hk⟩
    | ret =>
      obtain ⟨d, rfl, h2⟩ := ifConst_true h1
      obtain ⟨hc, h3⟩ := ands_iff.mp h2
      obtain rfl := U256.toNat_inj _ _ (Nat.eq_of_beq_eq_true hc)
      obtain ⟨hl, hr, hk⟩ := ih h3
      exact ⟨Nat.succ_le_succ hl, and_true (beq_self_eq_true _) hr, hk⟩
    | unk =>
      obtain ⟨hl, hr, hk⟩ := ih h1
      exact ⟨Nat.succ_le_succ hl, by cases v <;> exact hr, hk⟩
    | nonzero => cases h1

/-- Without a return address so far, the first `ret` of the declared frame decides it. -/
theorem called_none {e a : List AVal} {k : Option Nat → Frame → Bool} (h : called e (frame a) none k = true) :
    e.length ≤ a.length ∧ match e.findIdx? (· == .ret) with
      | some i => ∃ q, a[i]? = some (.const q) ∧ callCompat q a e = true ∧
          k (some q.toNat) (frame (a.drop e.length)) = true
      | none => ∀ t, callCompat t a e = true := by
  induction e generalizing a with
  | nil => exact ⟨Nat.zero_le _, fun t => by cases a <;> rfl⟩
  | cons x e ih =>
    obtain ⟨v, a, rfl, h1⟩ := pop_true h
    have skip (hx : (x == AVal.ret) = false) (step : ∀ t, callCompat t (v :: a) (x :: e) = callCompat t a e)
        (h : called e (frame a) none k = true) : (x :: e).length ≤ (v :: a).length ∧
        match (x :: e).findIdx? (· == .ret) with
        | some i => ∃ q, (v :: a)[i]? = some (.const q) ∧ callCompat q (v :: a) (x :: e) = true ∧
            k (some q.toNat) (frame ((v :: a).drop (x :: e).length)) = true
        | none => ∀ t, callCompat t (v :: a) (x :: e) = true := by
      obtain ⟨hl, hr⟩ := ih h
      refine ⟨Nat.succ_le_succ hl, ?_⟩
      rw [List.findIdx?_cons, hx]
      cases hi : e.findIdx? (· == .ret) with
      | none =>
        rw [hi] at hr
        exact fun t => (step t).trans (hr t)
      | some i =>
        rw [hi] at hr
        obtain ⟨q, hq, hc, hk⟩ := hr
        exact ⟨q, hq, (step q).trans hc, hk⟩
    cases x with
    | const c =>
      obtain ⟨d, rfl, h2⟩ := ifConst_true h1
      obtain ⟨hc, h3⟩ := ands_iff.mp h2
      obtain rfl := U256.toNat_inj _ _ (Nat.eq_of_beq_eq_true hc)
      exact skip rfl (fun t => congrArg (· && callCompat t a e) (beq_self_eq_true d)) h3
    | ret =>
      obtain ⟨q, rfl, h2⟩ := ifConst_true h1
      obtain ⟨hl, hr, hk⟩ := called_some h2
      exact ⟨Nat.succ_le_succ hl, q, rfl, and_true (beq_self_eq_true q) hr, hk⟩
    | unk => exact skip rfl (fun t => by cases v <;> rfl) h1
    | nonzero => cases h1

theorem unks_eq (n : Nat) (a : List AVal) : unks n (frame a) = frame (List.replicate n .unk ++ a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons .unk) ih

theorem onCall_sound (hN : Holds code N) (k : Nat) {f : SFunc} {ih : Step} (hf : Implies code es m ih f) :
    Implies code es m (onCall N es k f ih) (.callNext k f) := by
  intro pc a h
  obtain ⟨op, h⟩ := jumpAt_of (j := .jump) hN h
  obtain ⟨t, a, rfl, h1⟩ := pop_true h
  obtain ⟨t, rfl, h2⟩ := ifConst_true h1
  obtain ⟨hd, h3⟩ := ands_iff.mp h2
  obtain ⟨g, rfl⟩ : ∃ g, f = .dest g := by
    cases f with
    | dest g => exact ⟨g, rfl⟩
    | _ => cases hd
  obtain ⟨e, he, hpc, h4⟩ := entryAt_true h3
  obtain ⟨hl, h5⟩ := called_none h4
  rw [checkNode]
  case h_2 => exact he
  refine and_true (and_true (and_true op (beq_iff_eq.mpr hpc)) (decide_eq_true hl)) ?_
  revert h5
  cases e.frame.findIdx? (· == .ret) with
  | none => exact fun h5 => h5 0
  | some i =>
    rintro ⟨q, hq, hc, hk⟩
    dsimp only
    rw [hq]
    exact and_true hc (hf _ _ (by rw [← unks_eq]; exact hk))

/-! ### The walk -/

theorem node_sound (hN : Holds code N) (f : SFunc) : Implies code es m (node N es m f) f := by
  induction f with
  | branch f g hf hg => exact onBranch_sound hN hf hg
  | branchTo f k hf => exact onBranchTo_sound hN k hf
  | last l => exact onLast_sound hN l
  | next n f hf => exact onNext_sound hN n hf
  | dest f hf => exact onDest_sound hN hf
  | jump k => exact onJump_sound hN k
  | callNext k f hf => exact onCall_sound hN k hf
  | ret => exact onRet_sound hN
  | pcAt p f hf => exact onPc_sound hN p hf
  | undefined => exact onUndefined_sound hN

theorem all_sound (hN : Holds code N) {c : Cert} (h : all N es c = true) :
    (c.all fun (e, f) => checkNode code es e.rets e.pc e.frame f) = true := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨h, hc⟩ := ands_iff.mp h
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨node_sound hN _ _ _ h, ih hc⟩

end Blanc.Lift.CheckNat

/-- A certificate that `checkNat` accepts is one that `Cert.check` accepts. -/
theorem Blanc.Lift.Cert.check_of_checkNat {code : ByteArray} {c : Cert} (h : Cert.checkNat code c = true) :
    Cert.check code c = true := by
  obtain ⟨head, h⟩ := CheckNat.ands_iff.mp h
  rw [CheckNat.pack_eq] at h
  obtain ⟨rest, h⟩ := CheckNat.ands_iff.mp h
  have whole := List.take_append_drop (2 ^ 20) code.data.toList
  rw [List.isEmpty_iff.mp rest, List.append_nil] at whole
  rw [whole] at h
  exact Bool.and_eq_true_iff.mpr ⟨head, CheckNat.all_sound (CheckNat.holds_num code) h⟩
