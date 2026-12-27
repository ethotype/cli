import Blanc.Lift.SpinePrefixStep

/-!
# Walking many instructions

`steps n` walks `n` instructions of a tree with Blanc's `step_spine_input`. After each one it
drops the facts about the point before it, so that a long walk costs no more for each step than
a short one. The names are the ones of Blanc's walking tactics: `nx` is the point, `hs` the walk
from it, `hc` its context, `hst` its stack, `hm` its memory and `hw` its world.
-/

open Lean Elab Tactic Meta

namespace Walk

/-- Drop the facts about earlier points: those that a later fact of the same name hides. -/
elab "drop_hidden" : tactic => liftMetaTactic1 fun goal => goal.withContext do
  let mut seen : NameSet := {}
  let mut goal := goal
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    unless [`nx, `hs, `hc, `hst, `hm, `hw].contains decl.userName do continue
    if seen.contains decl.userName then goal ← goal.tryClear decl.fvarId
    seen := seen.insert decl.userName
  return goal

/-- Take the note off the goal that `have` and `refine` leave there. With the note, `apply` finds
the property that the walk carries in a form for which Lean finds no instances. -/
elab "plain_goal" : tactic => liftMetaTactic1 fun goal => do
  goal.replaceTargetDefEq (← instantiateMVars (← goal.getType)).consumeMData

/-- Walk `n` instructions. -/
macro "steps " n:num : tactic =>
  `(tactic| (plain_goal; iterate $n (step_spine_input; drop_hidden)))

end Walk
