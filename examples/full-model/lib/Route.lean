import Jaune.WordFacts
import Blanc.Lift.SpinePrefixStep

/-!
# Where a dispatcher sends a selector

After the selector word is on the stack, a dispatcher compiled by solc compares it with the
selectors it knows. In a lifted program each comparison is a tree that ends in a branch:

* `DUP1 PUSH4 <selector> EQ PUSH2 <destination> JUMPI`: a branch to an entry;
* `DUP1 PUSH4 <selector> GT PUSH2 <destination> JUMPI`: solc since 0.5 splits a long list in
  two halves with this comparison and starts the second half with a JUMPDEST.

`Selector.follow c sel tree` follows the comparisons for the selector word `sel` and gives the
tree where they end: the tree of an entry, or the first tree that is not such a comparison.
Lean's kernel computes it. `Selector.arrive` takes a walk that starts at the comparisons to
that tree, with the same context, stack, memory and world.

Nothing here mentions a contract.
-/

open Jaune Blanc.Lift

namespace Selector

/-- The rest of a tree behind its first `n` instructions: the comparisons behind the
instructions that compute the selector word. -/
def skip : Nat → SFunc → SFunc
  | n + 1, .next _ f => skip n f
  | _, f => f

/-- The tree where the comparisons with the selector word `sel` end. -/
def follow (c : Cert) (sel : U256) : SFunc → SFunc
  | .dest f => follow c sel f
  | .next (.plain (.dup 0)) (.next (.push bs _) (.next (.plain .eq)
      (.next (.push _ _) (.branchTo f k)))) =>
      if Bytes.toU256 bs = sel then (c.prog[k]?).getD .undefined else follow c sel f
  | .next (.plain (.dup 0)) (.next (.push bs _) (.next (.plain .gt)
      (.next (.push _ _) (.branch f g)))) =>
      if sel < Bytes.toU256 bs then follow c sel g else follow c sel f
  | f => f

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R] [SpineCut R]
  {c : Cert} {ctx : CallContext} {sel : U256} {M : Memory} {W : World}
  {nd : Frame.Run.Node} {below : List U256}

/-- A walk through the comparisons goes on in the tree where they end, with the selector word
on top of the stack as it was. -/
theorem arrive {t : SFunc} (hs : SFunc.RunPrefix c nd t none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: below) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (body : ∀ x, SFunc.RunPrefix c x (follow c sel t) none → x.start.context = ctx →
      x.start.state.stack = sel :: below → x.start.state.memory.ByteEq M →
      x.start.state.world = W → R x none) : R nd none := by
  fun_induction follow c sel t generalizing nd with
  | case1 f ih =>
    step_spine
    exact ih hs hc hst hm hw body
  | case2 bs hb ds hd f k same =>
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx zero _ _ _ _ _
      exact absurd same (U256.eqCheck_eq_zero_iff.mp zero)
    · intro nx g _ found run cx st mem w
      exact body nx (by rw [found]; exact run) cx st mem w
  | case3 bs hb ds hd f k other ih =>
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx _ run cx st mem w
      exact ih run cx st mem w body
    · intro nx g nonzero _ _ _ _ _ _
      exact absurd (U256.eqCheck_ne_zero_iff.mp nonzero) other
  | case4 bs hb ds hd f g less ih =>
    step_spine_all
    apply cpsPre_branch hs hc hst hm hw
    · intro nx zero _ _ _ _ _
      exact absurd less (U256.gtCheck_eq_zero_iff.mp zero)
    · intro nx _ run cx st mem w
      exact ih run cx st mem w body
  | case5 bs hb ds hd f g above ih =>
    step_spine_all
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ run cx st mem w
      exact ih run cx st mem w body
    · intro nx nonzero _ _ _ _ _
      exact absurd (U256.gtCheck_ne_zero_iff.mp nonzero) above
  | case6 f => exact body nd hs hc hst hm hw

#print axioms arrive

end Selector
