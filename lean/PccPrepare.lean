import Predicate

/- `ethotype prepare` writes the test of a proof as a program for a wallet, which `ethotype evaluate` runs without
   Lean. Only a proof with the claim IFF and without a library and premises can be prepared. Everything about
   this is in this file and in src/predicate.rs. -/
open Lean
namespace PCC

-- Tiny postfix language for wallet builds. The extractor is only a hint.
-- Reconstruct the evaluator from the exact string being shipped, then
-- require the original certificate to prove that evaluator correct too.
private def operand (arity : Nat) (e : Expr) : IO String := do
  if let .bvar i := e then
    if i < arity then return toString (arity - 1 - i)
  if e.rawNatLit? == some 0 ||
      (e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[1]!.rawNatLit? == some 0) then
    return "z"
  throw <| IO.userError "expected an input or zero"

private def emitGuard (arity : Nat) (e : Expr) : Nat → IO String
  | 0 => throw <| IO.userError "guard too deep"
  | fuel + 1 => do
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
      let left ← emitGuard arity e.appFn!.appArg! fuel
      let right ← emitGuard arity e.appArg! fuel
      return left ++ right ++ (if e.isAppOf ``And then "&" else "|")
    if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then
      let x ← operand arity e.appFn!.appArg!
      let y ← operand arity e.appArg!
      return x ++ y ++ (if e.isAppOf ``Eq then "=" else "!")
    throw <| IO.userError "expected equality, inequality, conjunction or disjunction"

private def programFor (arity : Nat) (evaluator : Expr) : IO String := do
  let mut body := evaluator
  for _ in [:arity] do
    let .lam _ _ next _ := body | throw <| IO.userError "expected scalar arguments"
    body := next
  unless body.isAppOfArity ``Decidable.decide 2 do
    throw <| IO.userError "expected decide"
  emitGuard arity body.appFn!.appArg! 6

private inductive Item where
  | word (value : Expr)
  | test (prop inst : Expr)

private def readProgram (arity : Nat) (program : String) : IO Expr := do
  let mut stack : List Item := []
  for op in program.toList do
    if op == 'z' then
      stack := .word (mkRawNatLit 0) :: stack
    else if op.isDigit && op.toNat - 48 < arity then
      stack := .word (mkBVar (arity - 1 - (op.toNat - 48))) :: stack
    else if op == '=' || op == '!' then
      let .word y :: .word x :: rest := stack | throw <| IO.userError "expected two words"
      let eq := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat) x y
      let inst := mkApp2 (mkConst `instDecidableEqNat) x y
      if op == '=' then
        stack := .test eq inst :: rest
      else
        let ne := mkApp3 (mkConst `Ne [.succ .zero]) (mkConst `Nat) x y
        stack := .test ne (mkApp2 (mkConst `instDecidableNot) eq inst) :: rest
    else if op == '&' || op == '|' then
      let .test q j :: .test p i :: rest := stack | throw <| IO.userError "expected two tests"
      let prop := mkApp2 (mkConst (if op == '&' then `And else `Or)) p q
      let dec := if op == '&' then `instDecidableAnd else `instDecidableOr
      stack := .test prop (mkApp4 (mkConst dec) p q i j) :: rest
    else throw <| IO.userError "unknown instruction"
  let [.test prop inst] := stack | throw <| IO.userError "expected one result"
  let body := mkApp2 (mkConst `Decidable.decide) prop inst
  return (List.range arity).foldl (fun t _ => mkLambda .anonymous .default (mkConst `Nat) t) body

/-- The program of an evaluator. `statement` is what the proof says about an evaluator, and the proof has to prove it
    about the one that this program stands for, too. -/
def prepare (env : Kernel.Environment) (statement : Expr → Expr) (count : Nat) (evaluator proof : Expr) : IO String := do
  let program ← programFor count evaluator
  discard <| prove env "program" `_pcc.program (statement (← readProgram count program)) proof
  return program

end PCC
