import rules.ExactTransfer

/-!
# exact-transfer as one term

A published rule is one Lean term over the model. It can use the definitions of the model and
of Lean, and its own definitions are written out in it. It cannot declare a type.
`rules/ExactTransfer.lean` names its two groups of conditions with the structures `Paid` and
`Untouched`, and a structure is a type.

`ExactTransferTerm` is the same rule with the conditions joined by `∧`, in the same order.
`exactTransferTerm_iff` proves that the two say the same of every code. The term is what gets
published. The statement to read is the one in `rules/ExactTransfer.lean`.
-/

open Jaune ExactTransfer

/-- **exact-transfer**, with the fields of `Paid` and `Untouched` written out. -/
def ExactTransferTerm (code : ByteArray) : Prop :=
  ∃ base : U256, Reads code base ∧
    ∀ (frame : Frame) (start : Frame.Running) (output : Bytes) (post : Frame.State)
      (_ : Frame.Run start (.exit (.ok (.finished output post)))),
      enter frame = .run start →
      start.context.code = code → Covered start.context.block.fork →
      start.context.calldata.length < 2 ^ 256 → start.context.calldata.take 4 = transfer →
      -- Paid: apart, same
      ((sender base start ≠ receiver base start →
          after start post (sender base start) + amount start.context.calldata =
            before start (sender base start) ∧
          (before start (receiver base start) + amount start.context.calldata < 2 ^ 256 →
            after start post (receiver base start) =
              before start (receiver base start) + amount start.context.calldata)) ∧
        (sender base start = receiver base start →
          amount start.context.calldata ≤ before start (sender base start) ∧
          after start post (sender base start) = before start (sender base start))) ∧
      -- Untouched: rest, foreign, accounts, transient, deletions
      ((∀ key, key ≠ sender base start → key ≠ receiver base start →
          post.storageValue start.context.recipient key =
            start.state.storageValue start.context.recipient key) ∧
        (∀ owner key, owner ≠ start.context.recipient →
          post.storageValue owner key = start.state.storageValue owner key) ∧
        (∀ a, (post.account a).nonce = (start.state.account a).nonce ∧
          (post.account a).balance = (start.state.account a).balance ∧
          (post.account a).code = (start.state.account a).code) ∧
        post.world.transientStorage = start.state.world.transientStorage ∧
        post.selfDestructs = start.state.selfDestructs)

/-- The term and the rule say the same of every code. -/
theorem exactTransferTerm_iff (code : ByteArray) : ExactTransferTerm code ↔ ExactTransfer code := by
  constructor
  · rintro ⟨base, reads, moves⟩
    refine ⟨base, reads, fun frame start output post run entered code fork size selected => ?_⟩
    obtain ⟨⟨apart, same⟩, rest, foreign, accounts, transient, deletions⟩ :=
      moves frame start output post run entered code fork size selected
    exact ⟨⟨apart, same⟩, ⟨rest, foreign, accounts, transient, deletions⟩⟩
  · rintro ⟨base, reads, moves⟩
    refine ⟨base, reads, fun frame start output post run entered code fork size selected => ?_⟩
    obtain ⟨paid, untouched⟩ := moves frame start output post run entered code fork size selected
    exact ⟨⟨paid.apart, paid.same⟩, untouched.rest, untouched.foreign, untouched.accounts,
      untouched.transient, untouched.deletions⟩

#print axioms exactTransferTerm_iff
