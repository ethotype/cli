/- A small model of an account whose owner can replace its implementation: five storage slots, 23 instructions
   and 64 steps for each call. What it does not cover gives `none`, and a rule must say what that means. -/
namespace Exit

abbrev Word := BitVec 256

structure State where
  owner : Word
  active : Word
  pending : Word := 0
  since : Word := 0
  vendor : Word := 0

structure Call where
  sender : Word
  time : Word
  value : Word := 0
  size : Word := 20
  data : Word := 0  -- CALLDATALOAD(0), including any padding

def Call.target (c : Call) : Word := c.data >>> 96

-- Reverts roll back. Unsupported instructions or exhausted fuel yield none.
-- We observe storage, so the getter's memory output can be discarded.
namespace VM

def load (s : State) : Nat → Option Word
  | 0 => some s.owner
  | 1 => some s.active
  | 2 => some s.pending
  | 3 => some s.since
  | 4 => some s.vendor
  | _ => none

def store (s : State) (x : Word) : Nat → Option State
  | 1 => some {s with active := x}
  | 2 => some {s with pending := x}
  | 3 => some {s with since := x}
  | _ => none

def flag (b : Prop) [Decidable b] : Word := if b then 1 else 0

/-- The next `width` bytes as one number after `value`, and the code behind them. -/
def operand : (width : Nat) → (value : Nat) → (code : List UInt8) → Option (Nat × List UInt8)
  | 0, value, code => some (value, code)
  | _ + 1, _, [] => none
  | width + 1, value, byte :: code => operand width (value * 256 + byte.toNat) code

/-- The code from byte `target` on, if a jump may lead there: to a JUMPDEST (5b) that is no data of a PUSH.
    The first `skip` bytes are such data. -/
def jump : (code : List UInt8) → (target skip : Nat) → Option (List UInt8)
  | [], _, _ => none
  | byte :: rest, 0, 0 => if byte.toNat = 0x5b then some (byte :: rest) else none
  | _ :: _, 0, _ + 1 => none
  | byte :: rest, target + 1, 0 =>
    jump rest target (if 0x60 ≤ byte.toNat ∧ byte.toNat ≤ 0x7f then byte.toNat - 0x5f else 0)
  | _ :: rest, target + 1, skip + 1 => jump rest target skip

/-- Run at most `fuel` instructions. `code` is the whole contract, for jumps, and the list after `fuel` is what
    is left of it from the next instruction on. `orig` is the state before the call. -/
def exec (code : List UInt8) (orig : State) (c : Call) :
    (fuel : Nat) → List UInt8 → List Word → State → Option State
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, byte :: rest, stack, s =>
    let next := exec code orig c fuel rest
    let push := fun width => match operand width 0 rest with
      | some (value, after) => exec code orig c fuel after (BitVec.ofNat 256 value :: stack) s
      | none => none
    match byte.toNat, stack with
    | 0x00, _ => some s
    | 0x03, x :: y :: t => next ((x - y) :: t) s
    | 0x10, x :: y :: t => next (flag (x < y) :: t) s
    | 0x14, x :: y :: t => next (flag (x = y) :: t) s
    | 0x15, x :: t => next (flag (x = 0) :: t) s
    | 0x1c, x :: y :: t => next ((y >>> x.toNat) :: t) s
    | 0x33, t => next (c.sender :: t) s
    | 0x34, t => next (c.value :: t) s
    | 0x35, x :: t => if x = 0 then next (c.data :: t) s else none
    | 0x36, t => next (c.size :: t) s
    | 0x42, t => next (c.time :: t) s
    | 0x52, _ :: _ :: t => next t s
    | 0x54, x :: t => (load s x.toNat).bind fun v => next (v :: t) s
    | 0x55, x :: y :: t => (store s y x.toNat).bind fun updated => next t updated
    | 0x57, dst :: cond :: t =>
      if cond ≠ 0 then match jump code dst.toNat 0 with
        | some there => exec code orig c fuel there t s
        | none => none
      else next t s
    | 0x5b, t => next t s
    | 0x5f, _ => push 0
    | 0x60, _ => push 1
    | 0x62, _ => push 3
    | 0x80, x :: t => next (x :: x :: t) s
    | 0x81, x :: y :: t => next (y :: x :: y :: t) s
    | 0xf3, _ :: _ :: _ => some s
    | 0xfd, _ :: _ :: _ => some orig
    | _, _ => none

end VM

def run (code : ByteArray) (s : State) (c : Call) := VM.exec code.data.toList s c 64 code.data.toList [] s

def request (owner dest time : Word) : Call :=
  { sender := owner, time := time, data := dest <<< 96 }

def Address (a : Word) := a.toNat < 2^160

def trace (code : ByteArray) (s : State) : List Call → Option State
  | [] => some s
  | c :: tail => (run code s c).bind fun next => trace code next tail

def NoOutsiderWrites (code : ByteArray) : Prop :=
  ∀ s c, c.sender ≠ s.owner → run code s c = some s

def finished (s : State) (owner target : Word) : Prop :=
  s.owner = owner ∧ s.active = target

/-- A wallet's exit requirement. The owner picks any nonzero replacement.
    Either one call switches the pointer, or one more call suffices after
    the wait, despite any finite sequence of calls by other parties. -/
def ExitWithin (code : ByteArray) (budget : Word) : Prop :=
  ∀ (s : State) (now dest : Word), s.since ≤ now →
    now.toNat + budget.toNat < 2^256 →
    Address dest → dest ≠ 0 → dest ≠ s.active →
    ∃ mid, run code s (request s.owner dest now) = some mid ∧
      (finished mid s.owner dest ∨
       ∀ (other : List Call) (later : Word),
         (∀ c ∈ other, c.sender ≠ s.owner) →
         now.toNat + budget.toNat ≤ later.toNat →
         ∃ last, ((trace code mid other).bind fun u =>
           run code u (request s.owner dest later)) = some last ∧ finished last s.owner dest)

-- The timestamp premise holds initially (slot 3 is zero) and survives
-- every call as long as chain time never moves backwards.
def PreservesTime (code : ByteArray) : Prop :=
  ∀ (s : State) (c : Call) (next : State), s.since ≤ c.time →
    run code s c = some next → next.since ≤ c.time

def Policy (code : ByteArray) (budget : Word) : Prop :=
  ExitWithin code budget ∧ NoOutsiderWrites code ∧ PreservesTime code

end Exit
