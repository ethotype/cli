import rules.ExactTransfer
import kit.Stored

/-!
# From two writes to exact-transfer

The step from a walk to the rule. A walk of a `transfer` ends in a world that `Moved` describes
in the terms of `kit/Stored.lean`: the word of the caller covers the amount, one write lowers it
by the amount, and one write raises the word of the recipient by the amount. `paid_of_moved`
turns that into what the rule says about the frame, for the case that the two words differ and
for the case that they are one word.

Nothing here mentions a contract.
-/

open Jaune

namespace ExactTransfer

open Storage

/-- `W'` is `W` after two writes in the storage of `owner`: the word at `source` is lower by
the amount, which it covers, then the word at `target` is higher by the amount, modulo 2^256.
The word at `target` is read after the first write. -/
def Moved (owner : Address) (source target amount : U256) (W W' : World) : Prop :=
  amount ≤ word W owner source ∧
    ∃ mid, Stored owner source (word W owner source - amount) W mid ∧
      Stored owner target (word mid owner target + amount) mid W'

/-- A frame that ends in such a world has paid and has left the rest untouched. That it has
marked no account for removal is not a fact about the world, and is asked for on its own. -/
theorem paid_of_moved {base : U256} {start : Frame.Running} {post : Frame.State}
    (moved : Moved start.context.recipient (sender base start) (receiver base start)
      (argument start.context.calldata 36) start.state.world post.world)
    (deletions : post.selfDestructs = start.state.selfDestructs) :
    Paid base start post ∧ Untouched base start post := by
  obtain ⟨enough, mid, debit, credit⟩ := moved
  have covers := U256.toNat_le_toNat enough
  refine ⟨⟨fun apart => ⟨?_, fun room => ?_⟩, fun same => ⟨covers, ?_⟩⟩,
    ⟨fun key notSender notReceiver => ?_, fun owner key other => ?_, fun a => ?_, ?_, deletions⟩⟩
  · show (word post.world start.context.recipient (sender base start)).toNat +
      (argument start.context.calldata 36).toNat = _
    rw [credit.there _ apart, debit.here, U256.toNat_sub_eq_of_le _ _ enough]
    exact Nat.sub_add_cancel covers
  · show (word post.world start.context.recipient (receiver base start)).toNat = _
    rw [credit.here, debit.there _ (Ne.symm apart)]
    exact U256.toNat_add_eq_of_add_no_overflow _ _ room
  · show (word post.world start.context.recipient (sender base start)).toNat = _
    rw [same] at debit ⊢
    rw [credit.here, debit.here, U256.sub_add_cancel]
    rfl
  · exact (credit.there key notReceiver).trans (debit.there key notSender)
  · show ((post.world.state.get owner).storage).get key = _
    rw [credit.elsewhere owner other, debit.elsewhere owner other]
  · obtain ⟨nonce, balance, code⟩ := debit.accounts a
    obtain ⟨nonce', balance', code'⟩ := credit.accounts a
    exact ⟨nonce'.trans nonce, balance'.trans balance, code'.trans code⟩
  · exact credit.transient.trans debit.transient

#print axioms paid_of_moved

end ExactTransfer
