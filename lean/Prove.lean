import PccPack
import Predicate
import PccModel
open Lean PCC PCC.Producer

/- Offline producer. Write the table of a rule or of a proof from the author's compiled files. -/

/-- The author's one closed theorem in the module Proof, and what it claims about the rule. -/
private def certificate (env : Environment) (inputs : Inputs) (premises : List Premise) : IO Claim := do
  let some (.thmInfo info) := env.find? `certificate | throw <| IO.userError "expected theorem certificate"
  let equal := fun (a b : Expr) => (Kernel.isDefEq env {} a b).toOption == some true
  if inputs.scalars > 0 then
    let some (.defnInfo f) := env.find? `evaluate | throw <| IO.userError "expected def evaluate"
    unless f.levelParams.isEmpty && equal f.type inputs.evaluator do
      throw <| IO.userError "evaluate must take each scalar input and return Bool"
  -- The equivalence, or only the direction that a PASS needs. Without values, the rule or its negation.
  let claims := if inputs.scalars > 0 then [Claim.iff, .if] else
    if info.type.getForallBody.isAppOf `Not then [.fail, .pass] else [.pass]
  for claim in claims do
    let goal ← statement claim (mkConst `Target.property) (mkConst `Target.runtime) inputs premises
    if info.levelParams.isEmpty && equal info.type (withTest goal (some (mkConst `evaluate))) then return claim
  if inputs.scalars == 0 then throw <| IO.userError "certificate does not prove the selected goal"
  let values := String.join ((List.range inputs.scalars).map (s!" x{·}"))
  let codes := String.join ((List.range inputs.codes).map (s!" c{·}"))
  let (rule, test) := (s!"Target.property Target.runtime{codes}{values}", s!"evaluate{values} = true")
  let first := if inputs.codes == 0 && premises.isEmpty then "" else ", after the code inputs and the premises"
  throw <| IO.userError <| "certificate has neither of the two forms for a rule with inputs. " ++
    s!"For all inputs{first}, prove\n  {rule} ↔ {test}\n" ++
    s!"or, for a one-way proof that covers only the inputs with {test},\n  {test} → {rule}"

/-- What a rule or a proof can name: the base, and what the checker gets from the author's model and libraries. The
    packer spells out everything else.

    `brought` are the types that the rules of a proof bring. The checker has them under the names of their shapes,
    and a library can declare more such types, which are returned. The author's sources have all of them under
    the author's names. -/
private def installed (source : Model.Source) (base producer : Environment) (brought : Array Brought := #[]) :
    IO (Environment × Array Brought) := do
  let own := fun loaded found => renamed (ownTypes producer loaded (brought ++ found)).1
  let (env, found) ← source.stack base.toKernelEnv producer.toKernelEnv own
  return (Environment.ofKernelEnv env, found)

/-- Write the table of the definition `name` in the module Question. -/
private def author (source : Model.Source) (name : Name) (header path : String) : IO Unit := do
  let inputs ← Inputs.read header
  let env ← importModules #[{module := `Question}] {}
  let plain ← Model.base
  let (base, _) ← installed source plain env
  let some (.defnInfo info) := env.find? name | throw <| IO.userError s!"expected def {name}"
  unless info.levelParams.isEmpty && (Kernel.isDefEq env {} info.type inputs.rule).toOption == some true do
    throw <| IO.userError <| "rule arguments must match the declared inputs: a ByteArray for the contract and for each " ++
      "code:SLOT, then a Nat for each other input, returning Prop"
  -- A rule with a structure or an inductive type of its own brings that type. Its table declares it before the
  -- term, under the name of its shape. What the author called the types, their constructors and their fields goes
  -- to a file beside the table and is no part of the rule.
  let (shapes, body) ← closed base env name
  let mut kernel := base.toKernelEnv
  for types in shapes.brought do
    match bring kernel types with
    | .ok (next, _) => kernel := next
    | .error reason => throw <| IO.userError s!"The checker would refuse a type of this rule: {reason}"
  let rows ← IO.ofExcept <| (table shapes.brought body).mapError IO.userError
  IO.FS.writeFile path ("\n".intercalate (header :: rows.toList) ++ "\n")
  unless shapes.brought.isEmpty do IO.FS.writeFile (path ++ ".names") ((Json.arr shapes.display).compress ++ "\n")
  -- A rule that needs nothing from the author's model is a rule on the empty one.
  let terms := body :: shapes.brought.toList.flatMap fun row =>
    row.types.flatMap fun type => type.type :: type.ctors.map (·.type)
  let foreign := fun (e : Expr) => (reference? e).any fun n => (shapeType? n).isNone && !plain.contains n
  if terms.any fun e => (e.find? foreign).isSome then IO.println "MODEL"

/-- Write the table of the theorem in the module Proof. `refs` are the premises as the first line names them. -/
private def proof (source : Model.Source) (digest path : String) (refs : List String) : IO Unit := do
  let read := fun (file : String) => do
    let (header, rows) ← readTable file
    let some (_, brought) := decode rows | throw <| IO.userError "invalid rule table"
    return (← Inputs.read header, brought)
  let (inputs, brought) ← read "predicate.expr"
  let ids ← premiseIndices refs inputs.codes
  let more ← (List.range refs.length).mapM fun i => return (← read s!"p{i}.expr").2
  let brought := more.foldl (· ++ ·) brought
  let code ← readContract "runtime.hex"
  let env ← importModules #[{module := `Proof}] {}
  let (base, lower) ← installed source (← Model.base) env brought
  let premises := ids.zipIdx.map fun (contracts, i) => { rule := mkConst (.str `Target s!"p{i}"), contracts : Premise }
  let claim ← certificate env inputs premises
  -- The checker has the types that the rules bring under the names of their shapes, from a library or from the
  -- rules themselves. The proof is written with the author's types that have these shapes, and its table names them
  -- as the checker does.
  let mut (kernel, known) := (base.toKernelEnv, ({} : NameSet))
  for types in brought do
    if (types.types.head?.bind (kernel.find? ·.name)).isNone then
      match bring kernel types with
      | .ok (next, infos) => (kernel, known) := (next, infos.foldl (·.insert ·.name) known)
      | .error reason => throw <| IO.userError s!"invalid type of the rule: {reason}"
  let start := { shaped := (ownTypes env base.toKernelEnv (brought ++ lower)).1, known }
  let write : Pack String := do
    let index ← if claim.tests then toString <$> pack base env (contractTerm code) (mkConst `evaluate) else pure "-"
    let last ← pack base env (contractTerm code) (mkConst `certificate)
    -- The last row is the proof, also if the evaluator has that term in it.
    modify fun t => if last + 1 == t.rows.size then t else { t with rows := t.rows.push t.rows[last]! }
    return index
  let (index, rows) ← write.run start
  let library := ((source.libraries.getLast?).bind (·.cid)).getD "-"
  let header := " ".intercalate (["pcc-proof-v1", claim.name, toString code.size, digest, library, index] ++ refs)
  IO.FS.writeFile path ("\n".intercalate (header :: rows.rows.toList) ++ "\n")

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (source, args) ← Model.Source.take args
  match args with
  | ["author", name, header, path] =>
    -- A library belongs to a proof. A rule uses its model and nothing else.
    unless source.libraries.isEmpty do throw <| IO.userError "A rule is written without a library"
    author source name.toName header path
  | "proof" :: digest :: path :: refs => proof source digest path refs
  | _ => throw <| IO.userError "expected author or proof"
