import EthotypeModel
import EthotypeExport
import Lean.Meta.Constructions.RecOn

/- For the tools of an author: the text of a model or a library as a Lean module that a file can import.

   The text has the declarations and no more. Lean keeps other things beside them, which its elaborator needs to
   read a file: what is a structure and which functions are its fields, what is a class, which definitions are instances,
   what `cases` goes by. All of that is made again here from the declarations alone, so that one text gives one
   module. What a text cannot say is gone: notation, macros, attributes such as `simp`, and the priority of an
   instance. A file that needs these is refused by Lean. Where Lean reads a file otherwise for the lack of them,
   `Ethotype.Checker.Stated.agrees` finds that. The checker never sees such a module. -/
open Lean Meta
namespace Ethotype.Checker.Text

/-- What the text declares, each after what it uses. A type stands for its constructors and recursors. -/
private partial def ordered (env : Kernel.Environment) (own : NameSet) : Array ConstantInfo :=
  (own.foldl (fun state n => visit n state) (({} : NameSet), #[])).2
where
  visit (n : Name) (state : NameSet × Array ConstantInfo) : NameSet × Array ConstantInfo := Id.run do
    if state.1.contains n || !own.contains n then return state
    let some info := env.find? n | return state
    match info with
    | .ctorInfo v => return visit v.induct state
    | .recInfo v => return visit (v.all.headD .anonymous) state
    | .inductInfo v =>
      let types := v.all.filterMap env.find?
      let ctors := types.flatMap fun type => match type with | .inductInfo v => v.ctors | _ => []
      let mut state := ((v.all ++ ctors).foldl (·.insert ·) state.1, state.2)
      for info in types ++ ctors.filterMap env.find? do
        for used in info.type.getUsedConstants do state := visit used state
      return (state.1, state.2.push info)
    | _ =>
      let mut state := (state.1.insert n, state.2)
      for used in info.getUsedConstantsAsSet do state := visit used state
      return (state.1, state.2.push info)

private def declaration (env : Kernel.Environment) : ConstantInfo → Option Declaration
  | .defnInfo v => some (.defnDecl v)
  | .thmInfo v => some (.thmDecl v)
  | .inductInfo v => some <| .inductDecl v.levelParams v.numParams (v.all.filterMap fun n => do
      let some (.inductInfo type) := env.find? n | none
      let ctors := type.ctors.filterMap fun ctor => return Constructor.mk ctor (← env.find? ctor).type
      return InductiveType.mk n type.type ctors) false
  | _ => none

/-- What stands in an instance argument somewhere is a class. -/
private def classes (infos : Array ConstantInfo) : NameSet := Id.run do
  let mut found : NameSet := {}
  for info in infos do
    let mut type := info.type
    while type.isForall do
      let .forallE _ arg body kind := type | break
      if kind == .instImplicit then
        if let some n := arg.getForallBody.getAppFn.constName? then found := found.insert n
      type := body
  return found

/-- A type is written like a structure if it has one constructor, and the text has a function for each of its fields. -/
private def structured (env : Kernel.Environment) (own : NameSet) (type : InductiveVal) : MetaM Unit := do
  unless type.ctors.length == 1 && !type.isRec && type.numIndices == 0 && type.all.length == 1 do return
  let some ctor := (type.ctors.head?).bind env.find? | return
  let mut (rest, fields) := (ctor.type, #[])
  for i in [0:ctor.type.getForallBinderNames.length] do
    let .forallE name _ body kind := rest | break
    if i ≥ type.numParams then fields := fields.push (name, kind)
    rest := body
  unless fields.all fun (field, _) => field.isAtomic && !field.hasMacroScopes && own.contains (type.name ++ field) do return
  modifyEnv (registerStructure · { structName := type.name, fields := fields.map fun (field, kind) =>
    { fieldName := field, projFn := type.name ++ field, subobject? := none, binderInfo := kind } })
  -- What Lean writes `{ x := …, y := … }` with.
  let flat := mkFlatCtorOfStructCtorName ctor.name
  if own.contains flat then return
  let value ← forallTelescope ctor.type fun xs _ =>
    mkLambdaFVars xs (mkAppN (mkConst ctor.name (ctor.levelParams.map mkLevelParam)) xs)
  addDecl <| .defnDecl (← mkDefinitionValInferringUnsafe flat ctor.levelParams ctor.type value .abbrev)

/-- The place of the field that this function reads, if it does nothing else. Lean and `simp` then compute it for a
    value whose fields are written down. -/
private def projected (env : Kernel.Environment) (info : DefinitionVal) : Option (InductiveVal × Nat) := do
  let .proj type i (.bvar 0) := info.value.getLambdaBody | none
  let some (.inductInfo v) := env.find? type | none
  guard (info.name.getPrefix == type && info.value.getNumHeadLambdas == v.numParams + 1)
  return (v, i)

/-- Whether Lean can find this by its class: every argument that a reader has to give is in the type of the result. -/
private def findable (type : Expr) : Bool := Id.run do
  let mut (rest, depth) := (type, 0)
  while rest.isForall do (rest, depth) := (rest.bindingBody!, depth + 1)
  let mut (args, at_) := (type, 0)
  while args.isForall do
    let .forallE _ _ body kind := args | break
    at_ := at_ + 1
    unless kind == .instImplicit || rest.hasLooseBVar (depth - at_) || laterClass body do return false
    args := body
  return true
where
  /-- Whether a later instance argument names this one. -/
  laterClass (body : Expr) : Bool := Id.run do
    let mut (rest, i) := (body, 0)
    while rest.isForall do
      let .forallE _ type body kind := rest | break
      if kind == .instImplicit && type.hasLooseBVar i then return true
      (rest, i) := (body, i + 1)
    return false

/-- Add the declarations of a text, and what Lean needs to know of them. -/
private def rebuild (env : Kernel.Environment) (own : NameSet) : MetaM Unit := do
  let infos := ordered env own
  let marks := classes infos
  -- The text of a type has its `casesOn` only if something there uses it. For the module of that text Lean made the
  -- missing one. A library whose proofs take such a type apart declares it, and that is the same definition. So the
  -- module below has it already, with all that Lean needs to know of it.
  let lean := (← getEnv).toKernelEnv
  let made : NameSet := infos.foldl (fun made info => if (lean.find? info.name).isSome then made.insert info.name else made) {}
  if let some n := Model.differs lean env made then
    throwError "{n} is declared otherwise than Lean makes it for the texts below"
  for info in infos do
    if made.contains info.name then continue
    let some decl := declaration env info | continue
    addDecl decl
    if let .inductInfo v := info then
      structured env own v
      for n in v.all do
        if marks.contains n then setEnv (← ofExcept (addClass (← getEnv) n))
  for info in infos do
    let .inductInfo v := info | continue
    for n in v.all do
      -- What the text has of these is marked, and the rest is made.
      if own.contains (mkCasesOnName n) then modifyEnv (markAuxRecursor · (mkCasesOnName n)) else mkCasesOn n
      if own.contains (mkRecOnName n) then modifyEnv (markAuxRecursor · (mkRecOnName n)) else mkRecOn n
  for info in infos do
    let .defnInfo v := info | continue
    if made.contains v.name then continue
    -- No file on a text runs a program from it.
    modifyEnv (addNoncomputable · v.name)
    let short := v.hints matches .abbrev
    if short then setReducibilityStatus v.name .reducible
    if let some (type, i) := projected env v then
      modifyEnv (addProjectionFnInfo · v.name (type.ctors.headD .anonymous) type.numParams i (marks.contains type.name))
    let given := v.type.getForallBody.getAppFn.constName?.any (isClass (← getEnv))
    if given && findable v.type then
      unless short do setReducibilityStatus v.name .instanceReducible
      addInstance v.name .global 1000

/-- Write the module `name` with these texts, each resting on the one before, on top of the module `below` or of Lean's
    own Init and Std. `source` has the layers that the module `below` was written from, as a check gets them.

    A text is read on the texts below it, like in a check. The module below is more than its text, because Lean made
    definitions for it that a text above can declare itself, see `rebuild`. -/
def write (source : Model.Source) (below : Option Name) (name : Name) (library : Bool) (texts : List String) (out : String) : IO Unit := do
  let env ← Export.project ((below.map ([·])).getD (Model.baseModules.toList.map (·.module))) true
  let mut (kernel, own) := (env.toKernelEnv, ({} : NameSet))
  unless source.model.isNone && source.libraries.isEmpty do
    kernel := (← source.stack (← Export.base).toKernelEnv env.toKernelEnv (fun _ _ => id) (Export.project [·])).top
  for text in texts, i in [0:texts.length] do
    let loaded ← Model.load kernel text (Model.Place.next library i)
    (kernel, own) := (loaded.env, loaded.declared.foldl (·.insert ·) own)
  let context : Core.Context := {
    fileName := name.toString, fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000
    options := ({} : Options).setBool `Elab.async false }
  let run : CoreM Unit := (rebuild kernel own).run'
  let (_, state) ← run.toIO context { env := env.setMainModule name }
  writeModule state.env out

end Ethotype.Checker.Text
