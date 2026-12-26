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
the same context, memory and world, and with the selector word as the whole stack.

The chain must reach the selector: a tree that falls through to a fallback is not followed.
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
  {nd : Frame.Run.Node}

/-- A walk through the chain goes on in entry `i`, with the selector as the whole stack. -/
theorem Sends.enter (sends : Sends sel i t)
    (hs : SFunc.RunPrefix c nd t none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (body : ∀ f x, c.prog[i]? = some f → SFunc.RunPrefix c x f none → x.start.context = ctx →
      x.start.state.stack = [sel] → x.start.state.memory.ByteEq M → x.start.state.world = W →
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

end Selector
