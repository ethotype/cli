import PccPack
import Predicate
import PccModel
import PccStated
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
  let seen ← source.stack base.toKernelEnv producer.toKernelEnv own
  return (Environment.ofKernelEnv seen.top, seen.shapes)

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
  | ["author", name, header, path] => Stated.rule source `Question name.toName header path
  | "proof" :: digest :: path :: refs => proof source digest path refs
  | _ => throw <| IO.userError "expected author or proof"
