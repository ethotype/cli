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
    `c1` and so on. The table has them under the names of their shapes.

    With `names` these rows are a block of names. It says what the publisher calls his definitions, types, constructors
    and variables, and all of that is declared under the name `main` as well. -/
private def published (main : Name) (names : Bool) (rows : List String) : MetaM Expr := do
  -- The shape of each type, its own name or `-`, its row, and for each constructor its own name or `-` and its row.
  let family := fun (fields : List String) => (fields.splitOn "/").map fun type =>
    let (own, type) := if names then (type.headD "-", type.drop 1) else ("-", type)
    let rec ctors : List String → List (String × String)
      | name :: row :: more => (name, row) :: ctors more
      | _ => []
    (Name.str `Rule ("t" ++ type.headD ""), own, (type.drop 1).headD "",
      if names then ctors (type.drop 2) else (type.drop 2).map ("-", ·))
  let types := rows.flatMap fun row => match row.splitOn " " with
    | "t" :: _ :: fields => family fields
    | _ => []
  let below := fun (own : String) =>
    let own := own.toName
    if main.isPrefixOf own && own != main then own else main ++ own
  let shapes : List (Name × Name) := (types.zipIdx.flatMap fun ((shape, own, _, ctors), i) =>
    let name := if own == "-" then main.str s!"T{i + 1}" else below own
    (shape, name) :: ctors.zipIdx.map fun ((ctor, _), k) =>
      (shape.str s!"c{k}", name.str (if ctor == "-" then s!"c{k}" else ctor)))
  let rec named : Name → Name
    | .anonymous => .anonymous
    | .num p i => .num (named p) i
    | n@(.str p s) => (shapes.lookup n).getD (.str (named p) s)
  let variable? := fun (n : String) => if n == "-" then `x else .mkSimple n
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
      | ["l", n, t, b] => pure <| mkLambda (variable? n) .default (← ref t) (← ref b)
      | ["p", n, t, b] => pure <| mkForall (variable? n) .default (← ref t) (← ref b)
      | ["d", n, t, v, b] => pure <| mkLet (variable? n) (← ref t) (← ref v) (← ref b)
      | ["e", n, v] =>
        let (name, value) := (below n, ← ref v)
        -- Lean makes some definitions for a type by itself, such as `casesOn`.
        if (← getEnv).contains name then pure value else
          -- Only the kernel knows every recursor of a type that uses itself inside of another one.
          let type ← ofExceptKernelException (Kernel.check (← getEnv) {} value)
          addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
          pure (mkConst name)
      | ["b", i] => pure (mkBVar i.toNat!)
      | ["n", n] => pure (mkRawNatLit n.toNat!)
      | ["s", i] => pure (mkSort (.ofNat i.toNat!))
      | ["j", n, i, x] => pure <| mkProj (named n.toName) i.toNat! (← ref x)
      | "c" :: n :: us => pure (mkConst (named n.toName) (us.map fun u => .ofNat u.toNat!))
      | "t" :: params :: fields =>
        let family ← (family fields).mapM fun (shape, _, type, ctors) => do
          let ctors ← ctors.zipIdx.mapM fun ((_, ctor), k) =>
            return Constructor.mk (named (shape.str s!"c{k}")) (implicit params.toNat! (← ref ctor))
          return InductiveType.mk (named shape) (← ref type) ctors
        addDecl (.inductDecl [] params.toNat! family false)
        for type in family do
          mkCasesOn type.name
          mkRecOn type.name
        pure (mkConst ((family.head?.map (·.name)).getD main))
      | _ => throwError "This is no table of a rule: {row}"
    terms := terms.push term
  let some last := terms.back? | throwError "This table is empty"
  return last

private def rule (names : Bool) (rows : TSyntax `str) : TermElabM Expr := do
  let some main ← Term.getDeclName? | throwError "Expected the definition of a rule"
  published main names ((rows.getString.splitOn "\n").filter (!·.isEmpty))

/-- A rule by its table. -/
elab "published% " rows:str : term => rule false rows

/-- A rule by its table with the names of its publisher. -/
elab "named% " rows:str : term => rule true rows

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
