import Blanc.Lift.SpinePrefixRun

/-!
# A region of the lifted program

A certificate gives the bytes as trees that refer to each other by the number of their entry.
Many questions about a walk have the same answer in a whole region: it starts no message, or it
cannot end the frame with success. `Region.admits` decides such a question for one tree from the
instructions in it, and `Region.closed` for a set of entries that refer only to each other.
Lean's kernel computes both.

`Region.walk` is the one induction over a walk that all these questions share. It takes a
property of a point in the execution backwards over every instruction that `ok` admits.

Nothing here mentions a contract.
-/

open Jaune Blanc.Lift

namespace Region

/-- The instruction that the machine runs next at a point of the execution. -/
abbrev op (nd : Frame.Run.Node) : Option Op := nd.start.context.code.getOp nd.start.pc

/-- Every instruction of the tree is admitted by `ok`, and the tree refers only to `entries`. -/
def admits (ok : Option Op → Bool) (entries : List Nat) (f : SFunc) : Bool :=
  ok f.headOp && match f with
    | .next _ f | .pcAt _ f | .dest f => admits ok entries f
    | .branch f g => admits ok entries f && admits ok entries g
    | .branchTo f k | .callNext k f => entries.contains k && admits ok entries f
    | .jump k => entries.contains k
    | .last _ | .ret | .undefined => true

/-- Each of the entries exists, and its tree is admitted. -/
def closed (ok : Option Op → Bool) (c : Cert) (entries : List Nat) : Bool :=
  entries.all fun k => (c.prog[k]?).any (admits ok entries)

variable {ok : Option Op → Bool} {c : Cert} {entries : List Nat}

/-- The tree of an entry of the set is admitted. -/
theorem entry {k : Nat} {f : SFunc} (all : closed ok c entries = true)
    (member : entries.contains k = true) (found : c.prog[k]? = some f) :
    admits ok entries f = true := by
  have here := List.all_eq_true.mp all k (List.contains_iff_mem.mp member)
  rwa [found] at here

/-- **A property on a region.** `R` holds at the last point of the frame, and it goes from a
point to the one before it, wherever the instruction is one that `ok` admits. Then `R` holds
from the start of a walk through an admitted tree, if it holds where the walk comes out. -/
theorem walk {R : Frame.Run.Node → Prop} (all : closed ok c entries = true)
    (step : ∀ x y, ok (op x) = true → x.parentNext = some y → R y → R x)
    (last : ∀ x, ok (op x) = true → x.parentNext = none → R x)
    {nd : Frame.Run.Node} {f : SFunc} {out : Option Frame.Run.Node}
    (run : SFunc.RunPrefix c nd f out) (free : admits ok entries f = true)
    (back : ∀ mid, out = some mid → R mid) : R nd := by
  induction run with
  | zero _ here next _ _ ih | toZero _ here next _ _ ih =>
    simp only [admits, Bool.and_eq_true] at free
    exact step _ _ (by rw [op, here]; exact free.1) next (ih (by simp only [free]) back)
  | succ _ _ _ here next _ _ ih =>
    simp only [admits, Bool.and_eq_true] at free
    exact step _ _ (by rw [op, here]; exact free.1) next (ih free.2.2 back)
  | toSucc _ _ _ found here next _ _ ih | jump _ found here next _ _ ih =>
    simp only [admits, Bool.and_eq_true] at free
    exact step _ _ (by rw [op, here]; exact free.1) next
      (ih (entry all (by simp only [free]) found) back)
  | last here _ next _ =>
    simp only [admits, Bool.and_eq_true] at free
    exact last _ (by rw [op, here]; exact free.1) next
  | next here _ next _ _ ih | dest here next _ _ ih | pcAt here _ next _ _ _ ih =>
    simp only [admits, Bool.and_eq_true] at free
    exact step _ _ (by rw [op, here]; exact free.1) next (ih free.2 back)
  | ret _ here next _ =>
    simp only [admits, Bool.and_eq_true] at free
    exact step _ _ (by rw [op, here]; exact free.1) next (back _ rfl)
  | callHalt _ found here next _ _ ih =>
    simp only [admits, Bool.and_eq_true] at free
    exact step _ _ (by rw [op, here]; exact free.1) next
      (ih (entry all free.2.1 found) fun _ h => by cases h)
  | callRet _ _ found here next _ _ _ _ callee rest =>
    simp only [admits, Bool.and_eq_true] at free
    exact step _ _ (by rw [op, here]; exact free.1) next
      (callee (entry all free.2.1 found) fun _ h => by cases h; exact rest free.2.2 back)
  | cut here next =>
    unfold admits at free
    exact last _ (by rw [op, here]; exact (Bool.and_eq_true _ _ ▸ free).1) next

#print axioms walk

end Region
