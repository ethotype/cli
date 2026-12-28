import EthotypePack
import EthotypeModel
import Predicate
import Verify
import Lean.Data.Json
import Lean.Meta.Instances

/- Offline producer. Write what the Lean modules of an author define, and what that needs, as data: the rows of
   lean4export 3.1 that Ethotype.Checker.Model.load reads. Everything that the base declares is left out, because the checker has
   the same base.

   A library is written the same way, with theorems and their proofs. It also leaves out what the model and the
   libraries below it declare.

   A library for the proofs of a rule that brings types declares those types as the rule does: under the names of
   their shapes and with exactly the terms of the rule. The author's own types that have these shapes are
   written as them everywhere, with their constructors and their recursors. Everything else that Lean made for
   such a type of the author, like `casesOn` and the functions for its fields, is a definition like any other
   and keeps its name. -/
open Lean Ethotype.Checker.Producer
namespace Ethotype.Checker.Export

/-- Import modules of an author. Lean cannot map a file of a module a second time, and would read all of it again. So
    what this program has imported itself is taken from there, see `keepImports%`. It takes the same modules as
    `importModules`, and none of this program beside them. -/
def project (modules : List Name) (exts : Bool := false) : IO Environment := do
  let imports := modules.toArray.map fun module => ({ module } : Import)
  let some own ← imported.get | importModules imports {} (loadExts := exts)
  let some region := own.header.regions[0]? | throw <| IO.userError "Lean has imported nothing"
  let mut known := {}
  for module in own.header.modules, data in own.header.moduleData do
    let part := (data, region)
    known := known.insert module.module ((private% Lean.ImportedModule.mk) module #[part, part, part] #[part] true)
  let state := (private% Lean.ImportState.mk) known own.header.moduleNames
  withImporting do
    let (_, read) ← (importModulesCore imports).run state
    let found := (private% Lean.ImportState.moduleNameMap) read
    let names := (private% Lean.ImportState.moduleNames) read
    -- A module comes after everything that it imports.
    let mut needed : NameSet := modules.foldl (·.insert ·) {}
    for name in names.reverse do
      if needed.contains name then
        if let some data := found[name]?.bind (private% Lean.ImportedModule.mainModule?) then
          needed := data.imports.foldl (·.insert ·.module) needed
    finalizeImport ((private% Lean.ImportState.mk) found (names.filter needed.contains)) imports {}
      (leakEnv := false) (loadExts := exts)

/-- The base of every model, in the same way. -/
def base : IO Environment := do
  let some own ← imported.get | Model.base
  return Environment.ofKernelEnv (← Model.Stack.base (← Model.shareBase own)).env

structure Context where
  env : Environment
  base : Environment
  /-- The base, with the model and the libraries that a library rests on. -/
  below : Kernel.Environment
  /-- What is written, for messages: a model or a library. -/
  kind : String
  out : IO.FS.Handle
  /-- The recursors of each inductive type. Lean derives them, and the rows of a type list them. -/
  recursors : NameMap NameSet
  /-- For the author's types that rules bring, their constructors and recursors: the names of their shapes. -/
  shaped : NameMap Name := {}
  /-- `below` with the types that the rules bring, as the kernel derives them from the tables of the rules. -/
  shapes : Environment

/-- A term that is written once. Two terms that differ in the names of their variables or in which arguments are implicit
    are the same for the kernel and not for the author of a rule, whose file Lean reads on this text. -/
structure Exact where
  term : Expr

instance : BEq Exact := ⟨fun a b => a.term.equal b.term⟩
instance : Hashable Exact := ⟨fun e => hash e.term⟩

structure State where
  names : Std.HashMap Name Nat := {(.anonymous, 0)}
  levels : Std.HashMap Level Nat := {(.zero, 0)}
  exprs : Std.HashMap Exact Nat := {}
  done : NameSet := {}

abbrev Export := ReaderT Context <| StateT State IO

private def emit (row : Json) : Export Unit := do (← read).out.putStrLn row.compress

partial def name (n : Name) : Export Nat := do
  if let some i := (← get).names[n]? then return i
  let part ← match n with
    | .str pre s => pure ("str", Json.mkObj [("pre", ← name pre), ("str", s)])
    | .num pre i => pure ("num", Json.mkObj [("pre", ← name pre), ("i", i)])
    | .anonymous => throw <| IO.userError "unexpected name"
  let i := (← get).names.size
  emit <| Json.mkObj [("in", i), part]
  modify fun s => { s with names := s.names.insert n i }
  return i

partial def level (l : Level) : Export Nat := do
  if let some i := (← get).levels[l]? then return i
  let part ← match l with
    | .succ l => pure ("succ", toJson (← level l))
    | .max a b => pure ("max", toJson [← level a, ← level b])
    | .imax a b => pure ("imax", toJson [← level a, ← level b])
    | .param n => pure ("param", toJson (← name n))
    | _ => throw <| IO.userError "unresolved universe"
  let i := (← get).levels.size
  emit <| Json.mkObj [("il", i), part]
  modify fun s => { s with levels := s.levels.insert l i }
  return i

private def binder : BinderInfo → Json
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

/-- A term without metadata, see Ethotype.Checker.Model.bare. -/
partial def expr (e : Expr) : Export Nat := do
  if let some i := (← get).exprs[(⟨e⟩ : Exact)]? then return i
  let binding := fun key n type body info => do
    -- Lean numbers a variable that nobody can name, and the numbers change with the rest of the author's file.
    pure (key, Json.mkObj [("name", ← name n.eraseMacroScopes), ("type", ← expr type), ("body", ← expr body), ("binderInfo", binder info)])
  let part ← match e with
    | .bvar i => pure ("bvar", toJson i)
    | .sort l => pure ("sort", toJson (← level l))
    | .const n us => pure ("const", Json.mkObj [("name", ← name n), ("us", toJson (← us.mapM level))])
    | .app f x => pure ("app", Json.mkObj [("fn", ← expr f), ("arg", ← expr x)])
    | .lam n type body info => binding "lam" n type body info
    | .forallE n type body info => binding "forallE" n type body info
    | .letE n type value body _ => pure ("letE", Json.mkObj [("name", ← name n.eraseMacroScopes), ("type", ← expr type),
        ("value", ← expr value), ("body", ← expr body), ("nondep", false)])
    | .proj n i x => pure ("proj", Json.mkObj [("typeName", ← name n), ("idx", i), ("struct", ← expr x)])
    | .lit (.natVal n) => pure ("natVal", toJson (toString n))
    | .lit (.strVal s) => pure ("strVal", toJson s)
    | _ => throw <| IO.userError s!"unsupported term {e}"
  let i := (← get).exprs.size
  emit <| Json.mkObj [("ie", i), part]
  modify fun s => { s with exprs := s.exprs.insert ⟨e⟩ i }
  return i

private def names (ns : List Name) : Export Json := return toJson (← ns.mapM name)

private def levelParams (ns : List Name) : Export Json := do
  let found ← names ns
  -- Other readers of the format expect the universe of each parameter as a row.
  ns.forM fun n => discard <| level (.param n)
  return found

/-- A term as it is written: without metadata, and with the names of their shapes for the types that rules bring. -/
def tidy (ctx : Context) (e : Expr) : Expr :=
  let e := Ethotype.Checker.Model.bare e
  if ctx.shaped.isEmpty then e else Ethotype.Checker.renamed ctx.shaped e

mutual

/-- Everything that a term needs comes before the row that uses it. -/
partial def needs (e : Expr) : Export Unit := do
  e.getUsedConstants.forM constant

partial def constant (c : Name) : Export Unit := do
  if (← get).done.contains c then return
  let ctx ← read
  -- A type that a rule brings is written as the rule has it, not as the author declared it.
  if let some shape := ctx.shaped.find? c then return ← constant shape
  if (Ethotype.Checker.shapeType? c).isSome then
    if (ctx.below.find? c).isSome then return
    match ctx.shapes.find? c with
    | some (.inductInfo v) => return ← family v ctx.shapes
    | some (.ctorInfo v) => return ← constant v.induct
    | some (.recInfo v) => return ← v.all.forM constant
    | _ => throw <| IO.userError s!"missing {c}"
  let some info := ctx.env.find? c | throw <| IO.userError s!"missing {c}"
  if ctx.base.contains c then
    -- The checker has this one. One of the author's with the same name must never turn into it.
    unless origin ctx.base c == origin ctx.env c do
      throw <| IO.userError s!"{c} already exists in Lean. Rename your definition"
    return
  -- The checker has this one from the model or from a library below, and it is the same there. See Source.stack.
  if (ctx.below.find? c).isSome then return
  if info.isUnsafe || info.isPartial then
    throw <| IO.userError s!"{c} is unsafe or partial. A {ctx.kind} cannot use it"
  match info with
  | .ctorInfo v => constant v.induct
  | .recInfo v => v.all.forM constant
  | .inductInfo v => family v ctx.env
  | .defnInfo v =>
    modify fun s => { s with done := s.done.insert c }
    let (type, value) := (tidy ctx v.type, tidy ctx v.value)
    needs type
    needs value
    let hints : Json := match v.hints with
      | .opaque => "opaque"
      | .abbrev => "abbrev"
      | .regular n => Json.mkObj [("regular", n.toNat)]
    emit <| Json.mkObj [("def", Json.mkObj [("name", ← name c), ("levelParams", ← levelParams v.levelParams),
      ("type", ← expr type), ("value", ← expr value), ("hints", hints), ("safety", "safe"), ("all", ← names v.all)])]
  | .thmInfo v =>
    modify fun s => { s with done := s.done.insert c }
    let (type, value) := (tidy ctx v.type, tidy ctx v.value)
    needs type
    needs value
    emit <| Json.mkObj [("thm", Json.mkObj [("name", ← name c), ("levelParams", ← levelParams v.levelParams),
      ("type", ← expr type), ("value", ← expr value), ("all", ← names v.all)])]
  -- The checker refuses these, so say it here already.
  | .axiomInfo _ => throw <| IO.userError s!"{c} is an axiom. A {ctx.kind} cannot add one"
  | .opaqueInfo _ => throw <| IO.userError s!"{c} is opaque. A {ctx.kind} cannot add such a constant"
  | .quotInfo _ => throw <| IO.userError s!"{c} is not in Lean. A {ctx.kind} cannot add it"

/-- The types that are defined together, their constructors and their recursors, as one row. -/
partial def family (first : InductiveVal) (env : Environment) : Export Unit := do
  let ctx ← read
  let (recursors, kind) := (ctx.recursors, ctx.kind)
  let find := fun (n : Name) => match env.find? n with
    | some info => pure info
    | none => throw <| IO.userError s!"missing {n}"
  let types ← first.all.mapM fun n => do
    let .inductInfo v ← find n | throw <| IO.userError s!"expected an inductive type {n}"
    return v
  let ctors ← (types.flatMap (·.ctors)).mapM fun n => do
    let .ctorInfo v ← find n | throw <| IO.userError s!"expected a constructor {n}"
    return v
  let listed := first.all.foldl (fun all n => ((recursors.find? n).getD {}).foldl .insert all) ({} : NameSet)
  let recs ← listed.toList.mapM fun n => do
    let .recInfo v ← find n | throw <| IO.userError s!"expected a recursor {n}"
    return v
  for n in first.all ++ ctors.map (·.name) ++ recs.map (·.name) do
    let some info := env.find? n | continue
    if info.isUnsafe then throw <| IO.userError s!"{n} is unsafe. A {kind} cannot use it"
    modify fun s => { s with done := s.done.insert n }
  let bare := tidy ctx
  for type in types.map (·.type) ++ ctors.map (·.type) ++ recs.map (·.type) do needs (bare type)
  for rule in recs.flatMap (·.rules) do needs (bare rule.rhs)
  let types ← types.mapM fun v => return Json.mkObj [("name", ← name v.name),
    ("levelParams", ← levelParams v.levelParams), ("type", ← expr (bare v.type)), ("numParams", v.numParams),
    ("numIndices", v.numIndices), ("all", ← names v.all), ("ctors", ← names v.ctors), ("numNested", v.numNested),
    ("isRec", v.isRec), ("isUnsafe", false), ("isReflexive", v.isReflexive)]
  let ctors ← ctors.mapM fun v => return Json.mkObj [("name", ← name v.name),
    ("levelParams", ← levelParams v.levelParams), ("type", ← expr (bare v.type)), ("induct", ← name v.induct),
    ("cidx", v.cidx), ("numParams", v.numParams), ("numFields", v.numFields), ("isUnsafe", false)]
  let recs ← recs.mapM fun v => do
    let rules ← v.rules.mapM fun rule =>
      return Json.mkObj [("ctor", ← name rule.ctor), ("nfields", rule.nfields), ("rhs", ← expr (bare rule.rhs))]
    return Json.mkObj [("name", ← name v.name), ("levelParams", ← levelParams v.levelParams),
      ("type", ← expr (bare v.type)), ("all", ← names v.all), ("numParams", v.numParams),
      ("numIndices", v.numIndices), ("numMotives", v.numMotives), ("numMinors", v.numMinors),
      ("rules", toJson rules), ("k", v.k), ("isUnsafe", false)]
  emit <| Json.mkObj [("inductive", Json.mkObj [("types", toJson types), ("ctors", toJson ctors), ("recs", toJson recs)])]

end

/-- What this constant names, as far as an export writes it. A type stands for its constructors and recursors. -/
private def parts (env : Environment) (n : Name) : List Name :=
  let types := match env.find? n with
    | some (.inductInfo v) => v.all
    | some (.ctorInfo v) => [v.induct]
    | some (.recInfo v) => v.all
    | _ => []
  let ctors := types.flatMap fun type => match env.find? type with
    | some (.inductInfo v) => v.ctors
    | _ => []
  (if types.isEmpty then [n] else types ++ ctors).flatMap fun n => match env.find? n with
    | some info => (info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).toList
    | none => []

/-- Everything that these need above `below`, on top of what is `known`. None if an export would refuse a part of
    that, or if it includes something from `Lean`, as a tactic of the author does. Tactics and notation have no place in
    the meaning of a rule and in a proof. -/
private partial def closure (env : Environment) (below : Kernel.Environment) (known : NameSet) (names : List Name) : Option NameSet := Id.run do
  let mut (seen, todo) := (known, names)
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || (below.find? n).isSome then continue
    if (origin env n).any (`Lean).isPrefixOf then return none
    let some info := env.find? n | return none
    if info.isUnsafe || info.isPartial || info matches .axiomInfo _ | .opaqueInfo _ | .quotInfo _ then return none
    seen := seen.insert n
    todo := parts env n ++ todo
  return some seen

/-- What an export of these modules starts from: every definition, type and instance that an author wrote there, and
    for a library every theorem. What Lean made beside them comes along where something uses it. Private names are
    for their own file, and come along in the same way. Returns the names that cannot be a part of an export too.

    The order is that of the alphabet, so the text depends on what the modules say and not on who lists them. -/
def starts (env : Environment) (below : Kernel.Environment) (modules : List Name) (theorems : Bool) : IO (List Name × List Name) := do
  let instances := (Meta.instanceExtension.getState env).instanceNames
  let mut (names, left, known) := (#[], #[], ({} : NameSet))
  for module in modules do
    let some i := env.getModuleIdx? module | throw <| IO.userError s!"missing module {module}"
    for info in env.header.moduleData[i]!.constants do
      let n := info.name
      unless info matches .defnInfo _ | .inductInfo _ || theorems && info matches .thmInfo _ do continue
      if isPrivateName n || (n.toString false).toName != n || (below.find? n).isSome then continue
      unless (declRangeExt.find? env n).isSome || instances.contains n do continue
      match closure env below known [n] with
      | some more => (names, known) := (names.push n, more)
      | none => left := left.push n
  let sorted := fun (names : Array Name) => (names.qsort fun a b => a.toString false < b.toString false).toList
  return (sorted names, sorted left)

/-- Write what these names need to a file, on top of `below`. `brought` are the types of the rules that a library is for,
    and of the libraries below it. Returns the names that are written. -/
def write (env base : Environment) (below : Kernel.Environment) (brought : Array Ethotype.Checker.Brought) (kind path : String)
    (start : List Name) : IO NameSet := do
  -- The types that the rules bring, as the kernel has them on what the library rests on.
  let mut shapes := below
  for types in brought do
    if (types.types.head?.bind (shapes.find? ·.name)).isNone then
      match Ethotype.Checker.bring shapes types with
      | .ok (next, _) => shapes := next
      | .error reason => throw <| IO.userError s!"invalid type of a rule that this library is for: {reason}"
  let shaped := (Ethotype.Checker.ownTypes env below brought).1
  let listed := fun (found : NameMap NameSet) (n : Name) (info : ConstantInfo) => match info with
    | .recInfo v => v.all.foldl (fun found type => found.insert type ((found.find? type).getD {} |>.insert n)) found
    | _ => found
  let recursors := (Ethotype.Checker.added below shapes).foldl (fun found info => listed found info.name info) (env.constants.fold (init := {}) listed)
  IO.FS.withFile path .write fun out => do
    out.putStrLn <| Json.compress <| Json.mkObj [("meta", Json.mkObj [
      ("exporter", Json.mkObj [("name", "ethotype"), ("version", "1")]),
      ("format", Json.mkObj [("version", "3.1.0")]),
      ("lean", Json.mkObj [("githash", Lean.githash), ("version", Lean.versionString)])])]
    let context := { env, base, below, kind, out, recursors, shaped, shapes := Environment.ofKernelEnv shapes }
    return (← ((start.forM constant).run context).run {}).2.done

/-- The tables of the rules that a library is for, each after `--for`. -/
private def takeRules : List String → List String × List String
  | "--for" :: rule :: rest => let (rules, rest) := takeRules rest; (rule :: rules, rest)
  | args => ([], args)

/-- `model PATH MODULE…` writes the definitions of these modules. After the model and the libraries that it rests on, as
    the checker gets them, `library PATH MODULE…` writes a library with their definitions and theorems. Before
    `library`, `--for predicate.expr` names the table of a rule whose proofs the library is for. The library then has
    the types that this rule brings as the rule has them.

    Prints how many names the text starts from, and those that cannot be in one. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (rests, args) ← Ethotype.Checker.Model.Source.take args
  let (rules, args) := takeRules args
  let kind :: path :: modules@(_ :: _) := args |
    throw <| IO.userError "expected a model or a library, an output path and modules"
  let theorems := kind == "library"
  unless theorems || kind == "model" do throw <| IO.userError "expected a model or a library"
  let modules := modules.map (·.toName)
  let env ← project modules true
  let base ← base
  let mut brought := #[]
  for rule in rules do
    let some (_, found) := Ethotype.Checker.decode (← Ethotype.Checker.readTable rule).2 | throw <| IO.userError s!"invalid rule table {rule}"
    brought := brought ++ found
  -- A library below can declare types under the names of their shapes too, for these rules or for others. The
  -- author's types with those shapes are written as them as well.
  let own := fun loaded found => Ethotype.Checker.renamed (Ethotype.Checker.ownTypes env loaded (brought ++ found)).1
  let lower ← rests.stack base.toKernelEnv env.toKernelEnv own (project [·])
  let (start, left) ← starts env lower.top modules theorems
  let done ← write env base lower.top (brought ++ lower.shapes) kind path start
  -- Modules whose definitions are all Lean's own would give a model without a single row.
  if done.isEmpty then
    let what := if theorems then "has nothing that the layers below do not have" else "defines nothing that Lean does not have"
    let more := match left with
      | n :: _ => s!". {n.toString false} cannot be in a {kind}, because it is a tactic or notation, or rests on another axiom"
      | [] => ""
    throw <| IO.userError s!"{", ".intercalate (modules.map toString)} {what}{more}"
  IO.println (Json.mkObj [("names", start.length), ("left", toJson (left.map (·.toString false)))]).compress

end Ethotype.Checker.Export
