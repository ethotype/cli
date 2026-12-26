import rules.QuietTransfer

/-!
# The frame's own chain

An execution of a frame holds the frame's own steps and, after each step that starts a
message, the whole execution of the frame below. `Frame.Run.spine` lists the frame's own
steps. `Frame.Run.rawNodes` lists all of them, the frames below included.

When none of the frame's own steps starts a message, there is no frame below, and the two
lists hold the same points. So quiet-transfer follows from a fact about the own steps alone.

Nothing here mentions a contract, a certificate or a proof library.
-/

open Jaune

namespace QuietTransfer

open Frame.Run in
/-- When no step of the frame's own chain starts a message, every point of the execution is
on that chain. -/
theorem visits_on_spine {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept frameStart : Bool)
    (enclosing : List CallContext) (counter : Nat)
    (quiet : ∀ x ∈ spine t, ¬ Calls x) :
    ∀ v ∈ (eventsFrom t path kept frameStart enclosing counter).filterMap Event.visit?,
      v.node ∈ spine t := by
  intro v hv
  cases t with
  | halt h =>
    rw [eventsFrom] at hv
    simp only [List.filterMap_cons, Event.visit?, List.filterMap_nil, List.mem_singleton] at hv
    subst hv
    simp only [spine, List.mem_singleton]
  | next h rest =>
    rw [eventsFrom] at hv
    simp only [List.filterMap_cons, Event.visit?, List.mem_cons] at hv
    simp only [spine, List.mem_cons] at quiet ⊢
    rcases hv with rfl | hv
    · exact .inl rfl
    · exact .inr (visits_on_spine rest _ _ _ _ _ (fun x hx => quiet x (.inr hx)) v hv)
  | callDone hs he hr rest =>
    exact absurd ⟨_, _, _, hs⟩ (quiet ⟨r, _, .callDone hs he hr rest⟩
      (by simp only [spine, List.mem_cons, true_or]))
  | callRan hs he child hr rest =>
    exact absurd ⟨_, _, _, hs⟩ (quiet ⟨r, _, .callRan hs he child hr rest⟩
      (by simp only [spine, List.mem_cons, true_or]))
  | callDoneEnd hs he hr =>
    exact absurd ⟨_, _, _, hs⟩ (quiet ⟨r, _, .callDoneEnd hs he hr⟩
      (by simp only [spine, List.mem_singleton]))
  | callRanEnd hs he child hr =>
    exact absurd ⟨_, _, _, hs⟩ (quiet ⟨r, _, .callRanEnd hs he child hr⟩
      (by simp only [spine, List.mem_singleton]))
termination_by sizeOf t

/-- If no step of the frame's own chain starts a message, no point of the execution does. -/
theorem quiet_of_own_chain {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (quiet : ∀ x ∈ Frame.Run.spine t, ¬ Calls x) :
    ∀ n ∈ Frame.Run.rawNodes t, ¬ Calls n := by
  intro n hn
  simp only [Frame.Run.rawNodes, Frame.Run.visits, Frame.Run.events, List.mem_map] at hn
  obtain ⟨v, hv, rfl⟩ := hn
  exact quiet _ (visits_on_spine t [] true true [] 0 quiet v hv)

#print axioms quiet_of_own_chain

end QuietTransfer
