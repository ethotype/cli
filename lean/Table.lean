import Std
import Lean.Elab.BuiltinTerm
import Lean.Meta.Constructions.RecOn

/- Written by ethotype. The files beside this one have published rules and contracts in them as data, and this one is how
   Lean reads that data. Nobody has to trust it: a check gets the rule and the contract from their own blocks, and
   compares a proof with those. -/
open Lean Meta Elab
namespace Ethotype

/-- What a published table says, as a term. It is a list of rows, and a row names earlier ones by their numbers. The
    types that a rule brings are declared under the name `main`, as `T1`, `T2` and so on, with the constructors `c0`,
    `c1` and so on. The table has them under the names of their shapes. -/
private def published (main : Name) (rows : List String) : MetaM Expr := do
  let types := rows.flatMap fun row => match row.splitOn " " with
    | "t" :: _ :: first => (first.splitOn "/").map fun type => Name.str `Rule ("t" ++ type.headD "")
    | _ => []
  let rec named : Name → Name
    | .anonymous => .anonymous
    | .num p i => .num (named p) i
    | n@(.str p s) => match types.idxOf? n with
      | some i => main.str s!"T{i + 1}"
      | none => .str (named p) s
  -- A constructor takes the parameters of its type as implicit arguments, like one that is written in Lean.
  let rec implicit : Nat → Expr → Expr
    | n + 1, .forallE x type body _ => .forallE x type (implicit n body) .implicit
    | _, type => type
  let mut terms : Array Expr := #[]
  for row in rows do
    let known := terms
    let ref := fun (i : String) => match i.toNat?.bind (known[·]?) with
      | some term => pure term
      | none => throwError "This is no table of a rule: {row}"
    let term ← match row.splitOn " " with
      | ["a", f, x] => pure <| mkApp (← ref f) (← ref x)
      | ["l", t, b] => pure <| mkLambda `x .default (← ref t) (← ref b)
      | ["p", t, b] => pure <| mkForall `x .default (← ref t) (← ref b)
      | ["d", t, v, b] => pure <| mkLet `x (← ref t) (← ref v) (← ref b)
      | ["b", i] => pure (mkBVar i.toNat!)
      | ["n", n] => pure (mkRawNatLit n.toNat!)
      | ["s", i] => pure (mkSort (.ofNat i.toNat!))
      | ["j", n, i, x] => pure <| mkProj (named n.toName) i.toNat! (← ref x)
      | "c" :: n :: us => pure (mkConst (named n.toName) (us.map fun u => .ofNat u.toNat!))
      | "t" :: params :: first =>
        let family ← (first.splitOn "/").mapM fun
          | digits :: type :: ctors => do
            let name := named (.str `Rule ("t" ++ digits))
            let ctors ← ctors.zipIdx.mapM fun (ctor, k) => 
              return Constructor.mk (name.str s!"c{k}") (implicit params.toNat! (← ref ctor))
            return InductiveType.mk name (← ref type) ctors
          | _ => throwError "This is no table of a rule: {row}"
        addDecl (.inductDecl [] params.toNat! family false)
        for type in family do
          mkCasesOn type.name
          mkRecOn type.name
        pure (mkConst ((family.head?.map (·.name)).getD main))
      | _ => throwError "This is no table of a rule: {row}"
    terms := terms.push term
  let some last := terms.back? | throwError "This table is empty"
  return last

/-- A rule by its table. -/
elab "published% " rows:str : term => do
  let some main ← Term.getDeclName? | throwError "Expected the definition of a rule"
  published main ((rows.getString.splitOn "\n").filter (!·.isEmpty))

/-- A contract by its bytes in hex, as the term that a check has for it. -/
elab "contract% " hex:str : term => do
  let byte := mkConst ``UInt8
  let literal := fun (n : Nat) =>
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) byte (mkRawNatLit n) (mkApp (mkConst ``UInt8.instOfNat) (mkRawNatLit n))
  let digit := fun (c : Char) => if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
  let rec list : List Char → Expr → Expr
    | low :: high :: more, rest =>
      list more (mkApp3 (mkConst ``List.cons [.zero]) byte (literal (16 * digit high + digit low)) rest)
    | _, rest => rest
  let bytes := list hex.getString.toList.reverse (mkApp (mkConst ``List.nil [.zero]) byte)
  return mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [.zero]) byte bytes)

end Ethotype
