import EthotypeCodec
import Lean.Data.Json

/- Load the Lean definitions that a rule pins by its CID, and the libraries that a proof names. They arrive as data
   in the lean4export 3.1 format. The kernel checks every declaration, and nothing may add an axiom.

   All of them are layers. The lowest layer is the base: the modules Init and Std of the one Lean that every model
   names. A model rests on the base, a library rests on the model or on another library, and each layer declares
   only names that nothing below it has. A rule uses its model and the base and nothing else. So a rule means
   exactly what its pinned definitions say, whoever wrote them and whatever a library adds. -/
open Lean
namespace Ethotype.Checker.Model

structure Tables where
  names : Std.HashMap Nat Name := {(0, .anonymous)}
  levels : Std.HashMap Nat Level := {(0, .zero)}
  exprs : Std.HashMap Nat Expr := {}
  /-- What the kernel may spend on the whole layer. -/
  budget : Nat

abbrev Parse := Except String

private def nat (j : Json) (key : String) : Parse Nat := do (← j.getObjVal? key).getNat?

private def list (j : Json) (key : String) : Parse (List Json) := do
  return (← (← j.getObjVal? key).getArr?).toList

variable (t : Tables)

private def Tables.name (j : Json) : Parse Name := do
  let some n := t.names[← j.getNat?]? | throw "unknown name"
  return n

private def Tables.level (j : Json) : Parse Level := do
  let some l := t.levels[← j.getNat?]? | throw "unknown level"
  return l

private def Tables.expr (j : Json) (key : String) : Parse Expr := do
  let some e := t.exprs[← nat j key]? | throw "unknown expression"
  return e

private def Tables.namesOf (j : Json) (key : String) : Parse (List Name) := do (← list j key).mapM t.name

/-- No part of a name has a control character or a line separator. Lean takes such a name between `«` and `»`, and
    whoever prints it would print a line that the author of the text made up, such as a notice of a publisher. -/
def isPrinted (part : String) : Bool :=
  part.all fun c => !(c.val < 0x20 || (0x7F ≤ c.val && c.val ≤ 0x9F) || c.val == 0x2028 || c.val == 0x2029)

private def Tables.newName (row : Json) : Parse Name := do
  if let .ok s := row.getObjVal? "str" then
    let part ← (← s.getObjVal? "str").getStr?
    unless isPrinted part do throw "a name has a line break or another control character"
    return .str (← t.name (← s.getObjVal? "pre")) part
  let n ← row.getObjVal? "num"
  return .num (← t.name (← n.getObjVal? "pre")) (← nat n "i")

private def Tables.newLevel (row : Json) : Parse Level := do
  if let .ok l := row.getObjVal? "succ" then return .succ (← t.level l)
  if let .ok n := row.getObjVal? "param" then return .param (← t.name n)
  let (make, args) ← match row.getObjVal? "max" with
    | .ok args => pure (Level.max, args)
    | _ => pure (Level.imax, ← row.getObjVal? "imax")
  let #[a, b] ← args.getArr? | throw "expected two levels"
  return make (← t.level a) (← t.level b)

private def binder : String → Parse BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | _ => throw "unknown binder"

private def Tables.newExpr (row : Json) : Parse Expr := do
  if let .ok e := row.getObjVal? "app" then return .app (← t.expr e "fn") (← t.expr e "arg")
  if let .ok i := row.getObjVal? "bvar" then return .bvar (← i.getNat?)
  if let .ok e := row.getObjVal? "const" then
    return .const (← t.name (← e.getObjVal? "name")) (← (← list e "us").mapM t.level)
  for (key, make) in [("lam", Expr.lam), ("forallE", Expr.forallE)] do
    if let .ok e := row.getObjVal? key then
      return make (← t.name (← e.getObjVal? "name")) (← t.expr e "type") (← t.expr e "body")
        (← binder (← (← e.getObjVal? "binderInfo").getStr?))
  if let .ok l := row.getObjVal? "sort" then return .sort (← t.level l)
  if let .ok e := row.getObjVal? "proj" then
    return .proj (← t.name (← e.getObjVal? "typeName")) (← nat e "idx") (← t.expr e "struct")
  if let .ok e := row.getObjVal? "letE" then
    return .letE (← t.name (← e.getObjVal? "name")) (← t.expr e "type") (← t.expr e "value") (← t.expr e "body") false
  if let .ok n := row.getObjVal? "natVal" then
    let some n := (← n.getStr?).toNat? | throw "invalid number"
    return .lit (.natVal n)
  return .lit (.strVal (← (← row.getObjVal? "strVal").getStr?))

private def Tables.constant (j : Json) : Parse ConstantVal := do
  return { name := ← t.name (← j.getObjVal? "name"), levelParams := ← t.namesOf j "levelParams", type := ← t.expr j "type" }

private def hints (j : Json) : Parse ReducibilityHints := do
  if let .ok n := nat j "regular" then return .regular n.toUInt32
  match ← j.getStr? with
  | "abbrev" => return .abbrev
  | "opaque" => return .opaque
  | _ => throw "unknown hint"

-- The kernel ignores metadata and the difference between have and let. Exports leave both out.
partial def bare (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ e => some (bare e)
    | .letE n t v b true => some (.letE n (bare t) (bare v) (bare b) false)
    | _ => none

private def Tables.add (env : Kernel.Environment) (decl : Declaration) (name : Name) : Parse Kernel.Environment :=
  match env.addDeclCore t.budget.toUSize Limits.depth.toUSize decl none with
  | .ok env => return env
  | .error e => throw <| match unfinished? e with
    | some why => s!"the kernel did not finish {name}: {why}"
    | none => s!"the kernel rejected {name}"

private def Tables.inductive (env : Kernel.Environment) (j : Json) : Parse Kernel.Environment := do
  let (types, ctors, recs) := (← list j "types", ← list j "ctors", ← list j "recs")
  let first :: _ := types | throw "missing inductive type"
  for part in types ++ ctors ++ recs do
    if ← (← part.getObjVal? "isUnsafe").getBool? then throw "unsafe inductive type"
  let constructors ← ctors.mapM t.constant
  let declared ← types.mapM fun j => do
    let val ← t.constant j
    let ctors ← (← t.namesOf j "ctors").mapM fun n => do
      let some c := constructors.find? (·.name == n) | throw "missing constructor"
      return Constructor.mk n c.type
    return InductiveType.mk val.name val.type ctors
  let val ← t.constant first
  let result ← t.add env (.inductDecl val.levelParams (← nat first "numParams") declared false) val.name
  -- The kernel derived the constructors and the recursors itself. The text must describe the same ones.
  let describes := fun (part : Json) (kind : ConstantInfo → Parse Bool) => do
    let want ← t.constant part
    let some found := result.find? want.name | throw "incomplete inductive type"
    unless found.levelParams == want.levelParams && bare found.type == want.type && (← kind found) do
      throw s!"{want.name} differs from what the kernel derives"
    return want.name
  for part in types do
    let (params, ctors) := (← nat part "numParams", ← t.namesOf part "ctors")
    discard <| describes part fun
      | .inductInfo d => pure (d.numParams == params && d.ctors == ctors)
      | _ => pure false
  for part in ctors do discard <| describes part (pure <| · matches .ctorInfo _)
  let recursors ← recs.mapM fun part => describes part (pure <| · matches .recInfo _)
  -- And it must describe all of them. So the names that a text declares are the names that the kernel added.
  let some (.inductInfo d) := result.find? val.name | throw "incomplete inductive type"
  let nested := (List.range d.numNested).map fun i => Name.str val.name s!"rec_{i + 1}"
  for name in d.all.map (.str · "rec") ++ nested do
    unless recursors.contains name do throw s!"{name} is missing from its type"
  for name in d.all do
    let some (.inductInfo type) := result.find? name | throw "incomplete inductive type"
    unless type.ctors.all fun n => constructors.any (·.name == n) do throw s!"a constructor of {name} is missing"
  unless d.all.length == types.length do throw s!"{val.name} is declared with other types than the text lists"
  return result

private def Tables.declare (env : Kernel.Environment) (row : Json) : Parse Kernel.Environment := do
  if let .ok d := row.getObjVal? "def" then
    unless (← (← d.getObjVal? "safety").getStr?) == "safe" do throw "unsafe definition"
    let val ← t.constant d
    let value ← t.expr d "value"
    return ← t.add env (.defnDecl { val with value, hints := ← hints (← d.getObjVal? "hints"), safety := .safe }) val.name
  if let .ok d := row.getObjVal? "thm" then
    let val ← t.constant d
    return ← t.add env (.thmDecl { val with value := ← t.expr d "value" }) val.name
  if let .ok d := row.getObjVal? "inductive" then return ← t.inductive env d
  for key in ["axiom", "quot", "opaque"] do
    if let .ok d := row.getObjVal? key then throw s!"{(← t.constant d).name} is a new {key}"
  throw "unsupported declaration"

private structure State where
  tables : Tables
  env : Kernel.Environment
  declared : NameSet := {}
  used : NameSet := {}
  /-- What the layer rests on. It adds names and declares none of these again. -/
  below : Kernel.Environment
  library : Bool

private def State.declare (state : State) (row : Json) : Parse State := do
  let t := state.tables
  let mut declared := state.declared
  let (parts, types) ← match row.getObjVal? "inductive" with
    | .ok d => pure ((← list d "types") ++ (← list d "ctors") ++ (← list d "recs"), ← list d "types")
    | _ => pure (["def", "thm", "axiom", "quot", "opaque"].filterMap fun key => (row.getObjVal? key).toOption, [])
  let mut shaped := false
  for part in parts do
    let name := (← t.constant part).name
    -- The checker names its own declarations like this, such as _ethotype.predicate and _ethotype.proof.
    if name.getRoot == `_ethotype then throw s!"{name} is a name of the checker"
    if name.isAnonymous then throw "a declaration has no name"
    if declared.contains name then throw s!"{name} is declared twice"
    if (state.below.find? name).isSome then throw s!"{name} is declared below this layer already"
    shaped := shaped || (shapeType? name).isSome
    declared := declared.insert name
  -- A type that a rule brings has the name of its shape, and a library can declare the same type for its
  -- theorems. Such a name is good for nothing else. A library declares under it only types that have exactly
  -- that shape, with their constructors, and the kernel derives the recursors. A model declares no such name.
  if shaped && (types.isEmpty || !state.library) then
    throw <| "a name of a type by its shape is declared, and only a library declares such a name, for exactly that type"
  let env ← t.declare state.env row
  if shaped then
    let first := (← t.constant types.head!).name
    match (Family.find env first).map (·.certified) with
    | some (Except.ok _) => pure ()
    | some (Except.error reason) => throw reason
    | none => throw s!"{first} is no type without universe parameters"
  return { state with declared, env }

private def step (state : State) (line : String) : Parse State := do
  let t := state.tables
  let row ← Json.parse line
  if let .ok i := nat row "ie" then
    let e ← t.newExpr row
    let used := (reference? e).elim state.used state.used.insert
    return { state with used, tables.exprs := t.exprs.insert i e }
  if let .ok i := nat row "in" then return { state with tables.names := t.names.insert i (← t.newName row) }
  if let .ok i := nat row "il" then return { state with tables.levels := t.levels.insert i (← t.newLevel row) }
  state.declare row

/-- The steps that the kernel has counted on this thread: the least budget with which it accepts one more small
    theorem. It says nothing about any declaration, and the environment that it asks with is dropped. -/
def spent (env : Kernel.Environment) : Nat := Id.run do
  let one := mkRawNatLit 1
  let type := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat) one one
  let value := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) one
  let decl := Declaration.thmDecl { name := `_ethotype.spent, levelParams := [], type, value }
  let mut (low, high) := (0, 2 ^ 40)
  while high - low > 1 do
    let middle := (low + high) / 2
    match env.addDeclCore middle.toUSize Limits.depth.toUSize decl none with
    | .ok _ => high := middle
    | .error _ => low := middle
  return high

/-- What a text comes to on the layers below it. -/
structure Loaded where
  env : Kernel.Environment
  /-- The names that the text declares, which are exactly those that the kernel added. -/
  declared : NameSet
  /-- What the kernel spent of the budget of the text. An author sees this. -/
  steps : Nat

/-- What a text is. Its place decides how long it may be and what the kernel may spend on it. -/
inductive Place where
  | model
  /-- The library on the model. -/
  | library
  /-- A library on another library, such as the one for a single contract. -/
  | upper

def Place.text : Place → Nat
  | .model | .library => Limits.text
  | .upper => Limits.upperText

def Place.steps : Place → Nat
  | .model => Limits.modelSteps
  | .library => Limits.librarySteps
  | .upper => Limits.upperSteps

/-- The place of the next text, which is a library or not, after so many libraries. -/
def Place.next (library : Bool) (libraries : Nat) : Place :=
  if !library then .model else if libraries == 0 then .library else .upper

/-- Add the text of a layer to what it rests on. The budget is for the whole text, on a thread of its own. An author
    can ask for another budget, to see how much a text needs. The checker never does. -/
def load (below : Kernel.Environment) (path : String) (place : Place) (budget := place.steps) : IO Loaded := alone fun _ => do
  let data ← IO.FS.withFile path .read fun handle => handle.read (place.text + 1).toUSize
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 definitions"
  unless data.size ≤ place.text && text.endsWith "\n" do throw <| IO.userError "invalid size or end of definitions"
  let first :: rows := (text.dropEnd 1).toString.splitOn "\n" | throw <| IO.userError "empty definitions"
  let version := do
    let info ← (← Json.parse first).getObjVal? "meta"
    (← (← info.getObjVal? "format").getObjVal? "version").getStr?
  unless version matches .ok "3.1.0" do throw <| IO.userError "unknown format of definitions"
  let mut state : State := { tables := { budget }, env := below, below, library := !(place matches .model) }
  for row in rows do
    match step state row with
    | .ok next => state := next
    | .error reason => throw <| IO.userError s!"invalid definitions: {reason}"
  if let some n := state.used.toList.find? fun n => !state.declared.contains n && (below.find? n).isNone then
    throw <| IO.userError s!"invalid definitions: {n} is used but not declared"
  -- What declares nothing is the base itself, and that has a name already: the model without parts.
  if state.declared.isEmpty then throw <| IO.userError "invalid definitions: nothing is declared"
  return { env := state.env, declared := state.declared, steps := spent state.env }

/-- The modules of the base. The exporter leaves out what they declare, and the checker loads a model on them and on
    nothing else that it has imported. -/
def baseModules : Array Import := #[{module := `Init}, {module := `Std}]

/-- The base, read from the files of Lean. -/
def base : IO Environment := importModules baseModules {}

/-- A declaration that Lean keeps to its file `Lean.Environment`. -/
elab "private% " n:ident : term => return mkConst (mkPrivateNameCore `Lean.Environment n.getId)

/-- The modules of the base, taken from an environment that has them already. Every checker imports Init and Std for
    itself. Lean cannot map a file of a module a second time, so it would read all of them again, which takes longer
    than most checks. The data is the one that Lean has read for each module, and `importModules` would come to the
    same environment, which tests/lean/test-own-names compares. -/
def shareBase (env : Environment) : IO ImportState := do
  let header := env.header
  let count := header.moduleNames.size
  let mut needed : NameSet := baseModules.foldl (·.insert ·.module) {}
  -- A module comes after everything that it imports.
  for i in [0:count] do
    let i := count - 1 - i
    if needed.contains header.moduleNames[i]! then
      needed := header.moduleData[i]!.imports.foldl (·.insert ·.module) needed
  let some region := header.regions[0]? | throw <| IO.userError "Lean has imported nothing"
  let mut modules := {}
  let mut names := #[]
  for module in header.modules, data in header.moduleData do
    if needed.contains module.module then
      -- The three parts of a module are its public data, that for the editor and all of it. A part is a pair of the data
      -- and of the memory that it is in, which only a program that frees modules looks at.
      let part := (data, region)
      modules := modules.insert module.module
        ((private% Lean.ImportedModule.mk) module #[part, part, part] #[part] true)
      names := names.push module.module
  unless names.size == needed.toList.length do throw <| IO.userError "A module of Init or Std is missing"
  return (private% Lean.ImportState.mk) modules names

/-- Whether two environments mean the same by a constant, as far as the two texts say it. `own` rewrites the
    terms of the first one before that, see `differs`. -/
private def agree (a b : ConstantInfo) (own : Expr → Expr := id) : Bool :=
  a.levelParams == b.levelParams && bare (own a.type) == bare b.type && match a, b with
    | .defnInfo x, .defnInfo y => x.safety == y.safety && bare (own x.value) == bare y.value
    | .opaqueInfo x, .opaqueInfo y => x.isUnsafe == y.isUnsafe && bare (own x.value) == bare y.value
    | .inductInfo x, .inductInfo y => x.numParams == y.numParams && x.ctors == y.ctors
    | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _ | .quotInfo _, .quotInfo _ | .ctorInfo _, .ctorInfo _
    | .recInfo _, .recInfo _ => true
    | _, _ => false

/-- The first name that a layer declares otherwise than `ours` does. The checker has more than the base, which is Lean
    itself. A layer must not give one of those names another meaning. The checker writes some terms by name, and
    whoever reads a rule may know these names from Lean.

    The checker gives no `own`. The tools of an author do: a library has the types that a rule brings under the
    names of their shapes, and the author's sources have them under the author's names. `own` writes the names
    of the shapes into a term of the author, and a declaration may agree with or without that. -/
def differs (ours loaded : Kernel.Environment) (declared : NameSet) (own : Option (Expr → Expr) := none) : Option Name :=
  declared.toList.find? fun n => match ours.find? n, loaded.find? n with
    | some a, some b => !(agree a b || own.any (agree a b ·))
    | _, _ => false

/-- The types by their shapes among these names, each as a row `t` of a rule would bring it, and like those rows
    each after the types that it uses. `ownTypes` needs them in this order, and the hashes have another one. -/
partial def shapesOf (env : Kernel.Environment) (declared : NameSet) : Array Brought :=
  (declared.foldl visit ({}, #[])).2
where
  visit (state : NameSet × Array Brought) (n : Name) : NameSet × Array Brought := Id.run do
    unless declared.contains n && !state.1.contains n && shapeType? n == some n do return state
    let some family := Family.find env n | return state
    let types := family.types.map fun (name, _, type, ctors) =>
      InductiveType.mk name type (ctors.map fun (ctor, type) => ⟨ctor, type⟩)
    -- Types that are declared together are one row, whichever of them comes first here.
    let mut state := (types.foldl (·.insert ·.name) state.1, state.2)
    for term in types.flatMap fun type => type.type :: type.ctors.map (·.type) do
      for used in term.getUsedConstants do
        if let some type := shapeType? used then state := visit state type
    return (state.1, state.2.push ⟨family.params, types⟩)

/- A layer that the kernel has checked can be kept as a compiled Lean module, so that a later check imports it and
   does not replay its text. The module of a layer imports the module of the layer below it, or Init and Std, and
   holds what the layer adds. Lean trusts a module that it imports: the kernel does not see its declarations again.
   So the program keeps these modules where it keeps the compiled modules of the checker itself, in a folder that
   only the user can change, and compares each one with its SHA-256 before it hands it to Lean. -/
structure Module where
  name : Name
  /-- The file to write after the replay of the text. Without one, an earlier check wrote the module, and this
      check imports it in place of the text. -/
  out : Option String := none

/-- The model of a rule, or a library, which the program names by its CID. The program has compared the text with that
    CID. A layer whose module was kept has no text. -/
structure Layer where
  cid : Option String := none
  path : String := ""
  module : Option Module := none

def Layer.title (layer : Layer) : String := (layer.cid.map (s!"library {·}")).getD "model"

/-- The layers of a check, from the lowest one upwards, as the program says them on the command line: first
    `--model FILE`, unless it is the model without parts, and then `--library CID FILE` for each library.

    `--keep MODULE FILE` after a text says where to write the module of that layer. `--kept-model MODULE` and
    `--kept-library CID MODULE` stand for a layer whose module is there. -/
structure Source where
  model : Option Layer := none
  libraries : List Layer := []

private def takeKeep : List String → Option Module × List String
  | "--keep" :: name :: out :: rest => (some { name := .mkSimple name, out := some out }, rest)
  | args => (none, args)

private partial def takeLibraries (args : List String) : List Layer × List String :=
  match args with
  | "--library" :: cid :: path :: rest =>
    let (module, rest) := takeKeep rest
    let (more, rest) := takeLibraries rest
    ({ cid := some cid, path, module } :: more, rest)
  | "--kept-library" :: cid :: name :: rest =>
    let (more, rest) := takeLibraries rest
    ({ cid := some cid, module := some { name := .mkSimple name } } :: more, rest)
  | _ => ([], args)

def Source.take (args : List String) : IO (Source × List String) := do
  let (model, rest) := match args with
    | "--model" :: path :: rest =>
      let (module, rest) := takeKeep rest
      (some { path, module }, rest)
    | "--kept-model" :: name :: rest => (some { module := some { name := .mkSimple name } }, rest)
    | _ => ((none : Option Layer), args)
  let (libraries, rest) := takeLibraries rest
  unless libraries.length ≤ Limits.libraries do throw <| IO.userError s!"more than {Limits.libraries} libraries"
  return ({ model, libraries }, rest)

/-- Write a layer as a module that imports the layer below it. Lean writes a file of another name and renames it,
    so no part of a module is ever at `out`. Returns whether the module is there. A check does not fail because
    the module of a layer could not be written: the layer is replayed again next time. -/
private def keep (module : Module) (imports : Array Import) (constants : Array ConstantInfo) : IO Bool := do
  let some out := module.out | return false
  try
    -- Not `saveModuleData`: only this one adds the trees of names that an import needs.
    saveModuleDataParts module.name #[(out,
      { isModule := false, imports, constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] })]
    return true
  catch _ => return false

/-- What `importModules` does, in its two steps. `read` has the modules that Lean has read already, so it reads none
    twice: a model is the same data in memory with and without the libraries on it. -/
private def finish (imports : Array Import) (read : ImportState) : IO (Environment × ImportState) := withImporting do
  let (_, read) ← (importModulesCore imports).run read
  return (← finalizeImport read imports {} (leakEnv := false) (loadExts := false), read)

/-- The layers that are loaded so far. -/
structure Stack where
  env : Kernel.Environment
  /-- What the uppermost layer declares. -/
  own : Array ConstantInfo := #[]
  /-- How many of the layers are libraries. -/
  libraries : Nat := 0
  /-- The modules of these layers, if each of them has one. Only then the next layer can be kept as a module, because its
      module imports the one below. -/
  modules : Option (Array Name) := some #[]
  /-- What Lean read, if it imported all of these layers. Only then the next one can be imported too. -/
  read : Option ImportState := none
  /-- The steps of each layer that this check replayed, see `Loaded.steps`. -/
  steps : Array (Option Nat) := #[]

/-- What the module of the layer above these modules imports. -/
private def lowest (modules : Array Name) : Array Import :=
  (modules.back?.map fun module => #[{ module }]).getD baseModules

/-- The lowest layer. -/
def Stack.base (read : ImportState) : IO Stack := do
  let (env, read) ← finish baseModules read
  return { env := env.toKernelEnv, read }

/-- Put a layer on the ones below it, for the checker. The kernel replays its text, and what it declares of the
    names in `ours` must be the same there, see `differs`.

    A module is written only after all of that, and the program keeps it only if the check then ends with an answer.
    It holds what the kernel added and nothing else, and the program keeps it apart for every checker, Lean and
    set of limits. So a check that imports the module does none of this again. It would find what the check that
    wrote the module found. -/
def Stack.add (ours : Kernel.Environment) (below : Stack) (layer : Layer) : IO Stack := do
  let place := Place.next layer.cid.isSome below.libraries
  let libraries := below.libraries + if layer.cid.isSome then 1 else 0
  if let some { name, out := none } := layer.module then
    let (some read, some modules) := (below.read, below.modules)
      | throw <| IO.userError s!"The {layer.title} is a module, and a layer below it is not"
    let (env, read) ← finish #[{ module := name }] read
    -- Lean read this module last, and it rests on the layer below and on nothing else.
    let some data := env.header.moduleData.back? | throw <| IO.userError "Lean has imported nothing"
    unless env.header.moduleNames.back? == some name && data.imports == lowest modules do
      throw <| IO.userError s!"The module {name} does not rest on the layers below it"
    return { env := env.toKernelEnv, own := data.constants, libraries, modules := modules.push name, read, steps := below.steps.push none }
  let { env, declared, steps } ← load below.env layer.path place
  if let some n := differs ours env declared then
    throw <| IO.userError s!"invalid definitions: {n} differs from the installed Lean"
  let own := added below.env env
  let modules ← match layer.module, below.modules with
    | some module, some modules => do
      let kept ← keep module (lowest modules) own
      pure (if kept then some (modules.push module.name) else none)
    | _, _ => pure none
  return { env, own, libraries, modules, steps := below.steps.push (some steps) }

/-- What the tools of an author know of the layers. -/
structure Seen where
  /-- What a check has with all of them. -/
  top : Kernel.Environment
  /-- What it has with fewer: on the base alone, then with the model, then with each library. The last is `top`. -/
  levels : Array Kernel.Environment
  /-- The types by their shapes that the libraries declare. -/
  shapes : Array Brought := #[]

/-- The layers as the tools of an author load them, to see what a rule, a proof or a further library can name.
    `producer` has the author's compiled sources. Each layer must agree with them, or the author would prove
    something about other definitions than the checker has.

    A library can declare types by their shapes, which the author's sources have under names of their own.
    `own` gets such types and writes their names into a term of the author, see `differs`. It also gets what the
    checker has once the library is loaded: a type that is there under the author's name is not one of them, even
    if it has the shape of one.

    A layer that a check has kept is imported here as well. Only the checker writes such a module, because the
    program of an author has modules in it that could have changed anything. -/
def Source.stack (source : Source) (base producer : Kernel.Environment)
    (own : Kernel.Environment → Array Brought → Expr → Expr)
    (read : Name → IO Environment := fun name => importModules #[{ module := name }] {}) : IO Seen := do
  let mut seen : Seen := { top := base, levels := #[base] }
  let mut libraries := 0
  for layer in source.model.toList ++ source.libraries do
    let place := Place.next layer.cid.isSome libraries
    if layer.cid.isSome then libraries := libraries + 1
    let (env, declared) ← match layer.module with
      | some { name, out := none } => do
        let env ← read name
        let some data := env.header.moduleData.back? | throw <| IO.userError "Lean has imported nothing"
        pure (env.toKernelEnv, data.constNames.foldl (·.insert ·) ({} : NameSet))
      | _ => do
        let { env, declared, .. } ← load seen.top layer.path place
        pure (env, declared)
    let shapes := seen.shapes ++ shapesOf env declared
    if let some n := differs producer env declared (own env shapes) then
      throw <| IO.userError <| match layer.cid with
        | none => s!"The Lean source of the model differs from the definitions that the rule pins. See {n}"
        | some cid => s!"The Lean source of the library differs from the text of the library {cid}. See {n}"
    seen := { top := env, levels := seen.levels.push env, shapes }
  return seen

end Ethotype.Checker.Model
