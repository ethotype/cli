import Jaune.WordFacts
import Blanc.Lift.SpinePrefixStep

/-!
# Where a dispatcher sends a selector

After the selector word is on the stack, a dispatcher compiled by old solc compares it with
one selector after the other: `DUP1 PUSH4 <selector> EQ PUSH2 <destination> JUMPI`. In a
lifted program each comparison is a tree that ends in a branch to an entry.

`Selector.route sel i tree` follows such a chain in a tree of the certificate and answers
whether it sends the selector `sel` to entry `i`. Lean's kernel computes the answer.
`Selector.Sends.enter` then takes a walk through the chain to the walk of that entry: with
the same context, memory and world, and with the stack as it was, the selector word on top.

A dispatcher can end its chain with a comparison of another form. `Selector.pass sel tree`
gives the first tree of the chain that is not such a comparison and answers whether every
comparison before it is with another selector than `sel`. `Selector.Passes.enter` then
takes the walk to that tree.
Nothing here mentions a contract. Blanc's `BinaryDispatch` does the same for the search trees
of newer solc.
-/

open Jaune Blanc.Lift

namespace Selector

/-- A chain of comparisons sends the selector `sel` to entry `i`. -/
inductive Sends (sel : U256) (i : Nat) : SFunc → Prop where
  | hit {bs ds : Bytes} {hb : bs.length ≤ 32} {hd : ds.length ≤ 32} {f : SFunc}
      (same : Bytes.toU256 bs = sel) :
      Sends sel i (.next (.plain (.dup 0)) (.next (.push bs hb) (.next (.plain .eq)
        (.next (.push ds hd) (.branchTo f i)))))
  | miss {bs ds : Bytes} {hb : bs.length ≤ 32} {hd : ds.length ≤ 32} {f : SFunc} {j : Nat}
      (other : Bytes.toU256 bs ≠ sel) (rest : Sends sel i f) :
      Sends sel i (.next (.plain (.dup 0)) (.next (.push bs hb) (.next (.plain .eq)
        (.next (.push ds hd) (.branchTo f j)))))

/-- Follow the chain. No answer means that the tree is not such a chain up to `sel`, or that
it sends `sel` to another entry. -/
def route (sel : U256) (i : Nat) : (t : SFunc) → Option (PLift (Sends sel i t))
  | .next (.plain (.dup 0)) (.next (.push bs _) (.next (.plain .eq)
      (.next (.push _ _) (.branchTo f j)))) =>
      if same : Bytes.toU256 bs = sel then
        if here : j = i then some ⟨here ▸ .hit same⟩ else none
      else (route sel i f).map fun r => ⟨.miss same r.down⟩
  | _ => none

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
  {c : Cert} {t : SFunc} {ctx : CallContext} {sel : U256} {i : Nat} {M : Memory} {W : World}
  {nd : Frame.Run.Node} {below : List U256}

/-- A walk through the chain goes on in entry `i`, with the selector on top of the stack as
it was. -/
theorem Sends.enter (sends : Sends sel i t)
    (hs : SFunc.RunPrefix c nd t none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: below) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (body : ∀ f x, c.prog[i]? = some f → SFunc.RunPrefix c x f none → x.start.context = ctx →
      x.start.state.stack = sel :: below → x.start.state.memory.ByteEq M → x.start.state.world = W →
      R x none) : R nd none := by
  induction sends generalizing nd with
  | hit same =>
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx zero _ _ _ _ _
      exact absurd same (U256.eqCheck_eq_zero_iff.mp zero)
    · intro nx f _ found run cx st mem w
      exact body f nx found run cx st mem w
  | miss other _ ih =>
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx _ run cx st mem w
      exact ih run cx st mem w
    · intro nx f nonzero _ _ _ _ _ _
      exact absurd (U256.eqCheck_ne_zero_iff.mp nonzero) other

#print axioms Sends.enter

/-- A chain of comparisons with other selectors than `sel` leads from a tree to the tree `g`
behind them. -/
inductive Passes (sel : U256) : SFunc → SFunc → Prop where
  | here {g : SFunc} : Passes sel g g
  | miss {bs ds : Bytes} {hb : bs.length ≤ 32} {hd : ds.length ≤ 32} {f g : SFunc} {j : Nat}
      (other : Bytes.toU256 bs ≠ sel) (rest : Passes sel f g) :
      Passes sel (.next (.plain (.dup 0)) (.next (.push bs hb) (.next (.plain .eq)
        (.next (.push ds hd) (.branchTo f j))))) g

/-- Follow the chain to the first tree that is not a comparison of this form. The first part
of the answer is that tree, whatever the selectors are. The second part is there when every
comparison on the way is with another selector than `sel`. -/
def pass (sel : U256) : (t : SFunc) → (g : SFunc) ×' Option (PLift (Passes sel t g))
  | .next (.plain (.dup 0)) (.next (.push bs _) (.next (.plain .eq)
      (.next (.push _ _) (.branchTo f _)))) =>
      ⟨(pass sel f).1,
        if other : Bytes.toU256 bs ≠ sel then
          (pass sel f).2.map fun r => ⟨.miss other r.down⟩
        else none⟩
  | t => ⟨t, some ⟨.here⟩⟩

/-- A walk through comparisons that all miss goes on in the tree behind them, with the stack
as it was. -/
theorem Passes.enter {g : SFunc} (passes : Passes sel t g)
    (hs : SFunc.RunPrefix c nd t none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: below) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (body : ∀ x, SFunc.RunPrefix c x g none → x.start.context = ctx →
      x.start.state.stack = sel :: below → x.start.state.memory.ByteEq M →
      x.start.state.world = W → R x none) : R nd none := by
  induction passes generalizing nd with
  | here => exact body nd hs hc hst hm hw
  | miss other _ ih =>
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx _ run cx st mem w
      exact ih run cx st mem w body
    · intro nx f nonzero _ _ _ _ _ _
      exact absurd (U256.eqCheck_ne_zero_iff.mp nonzero) other

#print axioms Passes.enter

end Selector
