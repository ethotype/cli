import EthotypeCodec
import Lean.Environment
import Lean.Util.Sorry

open Lean
namespace Ethotype.Checker

/- A proof is written with types that its author declared, under names that the author chose, and the checker has the
   types of the rule under the names of their shapes. These functions find the author's types for those of a rule. -/

/-- Whether a constant comes with Lean or with the tools, and not from a file of the author. -/
private def shipped (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]?).any fun module =>
      [`Init, `Std, `Lean].contains module.getRoot ||
        (verifierModules ++ [`EthotypePack, `EthotypeExport, `EthotypeText, `EthotypeStated]).contains module
  | none => false

/-- A term of the author with other names for some of its constants, like `renamed`, also inside the author's own
    definitions: one that uses such a name is written out, because it has the old names in it. Nothing in a module
    before `first` uses them. The state has the definitions that were seen, and the body of those that change. -/
private partial def rewritten (env : Environment) (names : NameMap Name) (first : Nat) (e : Expr) :
    StateM (NameMap (Option Expr) × Std.HashMap Expr Expr) Expr := do
  if let some found := (← get).2[e]? then return found
  let sub := rewritten env names first
  let found ← match e with
    | .const n us => do
      if let some name := names.find? n then return .const name us
      if (env.getModuleIdxFor? n).any (·.toNat < first) then return e
      let some info := env.find? n | return e
      let body ← match (← get).1.find? n with
        | some known => pure known
        | none => do
          let some body := info.value? (allowOpaque := true) | return e
          let changed ← sub body
          let changed := if changed == body then none else some changed
          modify fun s => (s.1.insert n changed, s.2)
          pure changed
      pure <| (body.map (·.instantiateLevelParams info.levelParams us)).getD e
    | .proj n i x => return .proj ((names.find? n).getD n) i (← sub x)
    | .app f x => pure <| e.updateApp! (← sub f) (← sub x)
    | .lam _ t b _ => pure <| e.updateLambdaE! (← sub t) (← sub b)
    | .forallE _ t b _ => pure <| e.updateForallE! (← sub t) (← sub b)
    | .letE _ t v b _ => pure <| e.updateLetE! (← sub t) (← sub v) (← sub b)
    | .mdata _ x => sub x
    | _ => pure e
  modify fun s => (s.1, s.2.insert e found)
  return found

/-- A term of the author with other names for these types, their constructors and their recursors, also where a
    definition of the author uses them. -/
def respelled (env : Environment) (names : NameMap Name) (e : Expr) : Expr :=
  let file := fun (n : Name) => ((env.getModuleIdxFor? n).map (·.toNat)).getD env.header.moduleNames.size
  let first := names.foldl (fun least n _ => min least (file n)) env.header.moduleNames.size
  Id.run <| (rewritten env names first e).run' ({}, {})

/-- The author's types that are the types which a rule brings: those with the same parameters and with types
    and constructor types that the kernel finds equal, once the author's definitions are unfolded. `checker` has
    what the checker declares. A type that is there under the author's name is never the type of a rule, and what
    comes with Lean or with the tools is none either. `brought` has each type after the types that it uses.

    Two types of the author can have one shape, and they are one type of the rule. So a third type may use both,
    where the rule has the one twice. To compare it, the second of the two is written as the first.

    Returns the name of the shape for every such type of the author, its constructors and its recursors, and for
    each name of a shape the first such type of the author: the one from the last file, as the uppermost library
    is where a proof finds the types of its rule, and of two in one file the first in the alphabet. -/
def ownTypes (env : Environment) (checker : Kernel.Environment) (brought : Array Brought) :
    NameMap Name × NameMap Name := Id.run do
  if brought.isEmpty then return ({}, {})
  let families := env.constants.fold (init := #[]) fun found n info => match info with
    | .inductInfo v =>
      if v.levelParams.isEmpty && v.all.head? == some n && (shapeType? n).isNone && (checker.find? n).isNone &&
          !shipped env n then
        found.push v
      else found
    | _ => found
  let file := fun (n : Name) => ((env.getModuleIdxFor? n).map (·.toNat)).getD env.header.moduleNames.size
  let families := families.qsort fun a b =>
    file a.name > file b.name || file a.name == file b.name && a.name.toString < b.name.toString
  let mut (shapes, authors) := (({} : NameMap Name), ({} : NameMap Name))
  -- For each further type of the author with the shape of an earlier one, the names of the earlier one.
  let mut twins : NameMap Name := {}
  for types in brought do
    let some named := types.types.head? | continue
    for first in families do
      unless first.numParams == types.params && first.all.length == types.types.length do continue
      -- The names of a shape and the author's names for the same things, type by type.
      let mut pairs := (List.range first.numNested).map fun i =>
        (Name.str named.name s!"rec_{i + 1}", Name.str first.name s!"rec_{i + 1}")
      let mut counted := true
      for type in types.types, member in first.all do
        let ctors := match env.find? member with
          | some (.inductInfo v) => v.ctors
          | _ => []
        counted := counted && ctors.length == type.ctors.length
        pairs := (type.name, member) :: (type.name ++ `rec, member ++ `rec) :: (type.ctors.map (·.name)).zip ctors ++ pairs
      let own := renamed (pairs.foldl (fun map (shape, author) => map.insert shape author) authors)
      let others := pairs.foldl (fun map (_, author) => map.erase author) twins
      let same := fun (shape : Expr) (name : Name) => match pairs.find? (·.1 == name) with
        | some (_, author) => (env.find? author).any fun info =>
            let type := if others.isEmpty then info.type else respelled env others info.type
            (Kernel.isDefEq env {} (own shape) type).toOption == some true
        | none => false
      let fits := counted && types.types.all fun type =>
        same type.type type.name && type.ctors.all fun ctor => same ctor.type ctor.name
      if fits then
        for (shape, author) in pairs do
          shapes := shapes.insert author shape
          match authors.find? shape with
          | some earlier => if earlier != author then twins := twins.insert author earlier
          | none => authors := authors.insert shape author
  return (shapes, authors)

end Ethotype.Checker

namespace Ethotype.Checker.Producer
/- Offline producer. Close the rule or proof, inline every
   producer-only definition and lemma, and preserve sharing via back references.
   Binder names and pretty-printing metadata have no kernel significance. -/

structure Table where
  ids : Std.HashMap Expr Nat := {}
  rows : Array String := #[]
  encoded : Std.HashMap String Nat := {}
  /-- The author's types that a rule brings, with their constructors and recursors, and for each the name that
      the checker has for it: the name of its shape. -/
  shaped : NameMap Name := {}
  /-- Such names of shapes that the checker has from the rule itself. A table can use them like names of the model. -/
  known : NameSet := {}

abbrev Pack := StateT Table IO

/-- The Lean file that a constant comes from. None if it came as data: as a text, or as a layer that the checker has kept
    as a module, which holds a text and has the name `Layer_CID`. -/
def origin (env : Environment) (n : Name) : Option Name := do
  let module ← env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]?
  guard !(module.toString.startsWith "Layer_")
  return module

/-- Whether a table can name this constant, because the checker has the same one. An author's own
    constant must never turn into an installed one that happens to share its name. -/
def shared (base producer : Environment) (n : Name) : IO Bool := do
  unless base.contains n do return false
  unless (n.toString false).toName == n do
    throw <| IO.userError s!"rename {n}, because a rule cannot spell this name"
  -- The definition of a constant that came as data was compared then.
  if let some installed := origin base n then
    unless origin producer n == some installed do
      throw <| IO.userError s!"{n} already exists in the installed {installed}. Rename your definition"
  return true

/-- The name that a table has for a constant of the author, if it has one: the constant's own name if the
    checker has the same constant, and the name of the shape for a type that a rule brings. None for a
    definition, which a table writes out. -/
def spelled (base producer : Environment) (n : Name) : Pack (Option Name) := do
  if (← get).known.contains n || (← shared base producer n) then return some n
  let some info := producer.find? n | throw <| IO.userError s!"missing {n}"
  unless info matches .inductInfo _ | .ctorInfo _ | .recInfo _ do return none
  let some name := (← get).shaped.find? n
    | throw <| IO.userError s!"{n} belongs to a type that the model lacks and that the rule does not bring"
  return some name

/-- Write a term of a proof. A table names the contract with the row `r` and does not spell it out. -/
partial def pack (base producer : Environment) (contract : Expr) (e : Expr) : Pack Nat := do
  if let some i := (← get).ids[e]? then return i
  let sub := pack base producer contract
  let row ← match e with
    | .app f x => if e == contract then pure "r" else pure s!"a {← sub f} {← sub x}"
    | .lam _ t b _ => pure s!"l {← sub t} {← sub b}"
    | .forallE _ t b _ => pure s!"p {← sub t} {← sub b}"
    | .letE _ t v b _ => pure s!"d {← sub t} {← sub v} {← sub b}"
    | .bvar i => pure s!"b {i}"
    | .lit (.natVal n) => pure s!"n {n}"
    | .proj n i x =>
      let some n ← spelled base producer n | throw <| IO.userError s!"missing {n}"
      pure s!"j {n.toString false} {i} {← sub x}"
    | .mdata _ x => return ← sub x
    | .sort u =>
      let some i := u.toNat | throw <| IO.userError "unresolved universe"
      pure s!"s {i}"
    | .const n us =>
      let name ← spelled base producer n
      if name.isNone then
        let some info := producer.find? n | throw <| IO.userError s!"missing {n}"
        if info.isUnsafe || info.isPartial || info matches .axiomInfo .. then
          throw <| IO.userError s!"unsafe, partial or axiomatic declaration {n}"
        let some body := info.value? (allowOpaque := true) | throw <| IO.userError s!"missing body {n}"
        if body.hasSorry then throw <| IO.userError s!"unfinished proof in {n}: sorry is forbidden"
        let body := body.instantiateLevelParams info.levelParams us
        -- Keep the statement of a lemma in a proof. Without it the kernel has to infer it again,
        -- which can take longer than its limit.
        let body := if info matches .thmInfo .. then
          mkApp2 (mkConst ``id [.zero]) (info.type.instantiateLevelParams info.levelParams us) body else body
        let i ← sub body
        modify fun t => {t with ids := t.ids.insert e i}
        return i
      let mut row := s!"c {(name.getD n).toString false}"
      for u in us do
        let some i := u.toNat | throw <| IO.userError "unresolved universe"
        row := row ++ s!" {i}"
      pure row
    | _ => throw <| IO.userError s!"unsupported term {e}"
  let t ← get
  if let some i := t.encoded[row]? then
    set {t with ids := t.ids.insert e i}
    return i
  let i := t.rows.size
  set { t with ids := t.ids.insert e i, rows := t.rows.push row, encoded := t.encoded.insert row i }
  return i

/- The types that a rule brings. A type has no body that a table could write out, so the table declares it, and
   under a name that its author did not choose: `Ethotype.Checker.Family.names` gives it the name of its shape. The shape is
   the type as the checker gets it. A definition of the author is written out in it, as in the term of a rule,
   another type of the author has the name of its own shape, and a constant of the model keeps its name. -/
structure Shapes where
  shaped : NameMap Name := {}
  /-- The rows `t` of the rule, each after the types that it uses. -/
  brought : Array Ethotype.Checker.Brought := #[]
  /-- For each of them the types of the author, by the names that he gave them. -/
  authors : Array (List Name) := #[]
  /-- Definitions of the author, written out. -/
  bodies : NameMap Expr := {}

abbrev Shape := StateT Shapes IO

mutual

/-- A term of the author as the checker gets it. The types in `members` are being named and stay. -/
partial def canon (base producer : Environment) (members : List Name) (e : Expr) :
    StateT (Std.HashMap Expr Expr) Shape Expr := do
  if let some found := (← get)[e]? then return found
  let sub := canon base producer members
  let found ← match e with
    | .const n us =>
      if members.contains n || (← shared base producer n) then pure e else
      let some info := producer.find? n | throw <| IO.userError s!"missing {n}"
      if info matches .inductInfo _ | .ctorInfo _ | .recInfo _ then
        pure <| .const (← canonical base producer n) us
      else
        if info.isUnsafe || info.isPartial || info matches .axiomInfo .. then
          throw <| IO.userError s!"unsafe, partial or axiomatic declaration {n}"
        let body ← match (← getThe Shapes).bodies.find? n with
          | some body => pure body
          | none =>
            let some body := info.value? (allowOpaque := true) | throw <| IO.userError s!"missing body {n}"
            if body.hasSorry then throw <| IO.userError s!"unfinished proof in {n}: sorry is forbidden"
            let body ← sub body
            modifyThe Shapes fun s => { s with bodies := s.bodies.insert n body }
            pure body
        pure <| body.instantiateLevelParams info.levelParams us
    | .proj n i x =>
      let name ← if members.contains n || (← shared base producer n) then pure n else canonical base producer n
      pure <| .proj name i (← sub x)
    -- A tactic or a default value of a field is a hint for those who write a term. It is not in the shape, and the
    -- tactic is in Lean under the name of its field.
    | .app (.app (.const ``autoParam _) x) _ | .app (.app (.const ``optParam _) x) _ => sub x
    | .app f x => pure <| e.updateApp! (← sub f) (← sub x)
    | .lam _ t b _ => pure <| e.updateLambdaE! (← sub t) (← sub b)
    | .forallE _ t b _ => pure <| e.updateForallE! (← sub t) (← sub b)
    | .letE _ t v b _ => pure <| e.updateLetE! (← sub t) (← sub v) (← sub b)
    | .mdata _ x => sub x
    | _ => pure e
  modify (·.insert e found)
  return found

/-- The name of the shape of a type of the author, or of one of its constructors or recursors. The first time,
    this names all the types that are defined together with it and adds them to the rows `t` of the rule. -/
partial def canonical (base producer : Environment) (n : Name) : Shape Name := do
  if let some name := (← get).shaped.find? n then return name
  let find := fun (name : Name) => match producer.find? name with
    | some info => pure info
    | none => throw <| IO.userError s!"missing {name}"
  let type ← match ← find n with
    | .inductInfo v => pure v.name
    | .ctorInfo v => pure v.induct
    | .recInfo v => pure (v.all.headD n)
    | _ => throw <| IO.userError s!"{n} is no type"
  let .inductInfo first ← find type | throw <| IO.userError s!"expected an inductive type {type}"
  let refused := fun (reason : String) => IO.userError s!"A rule cannot bring the type {first.name} yet: {reason}"
  unless first.levelParams.isEmpty do throw <| refused "it has universe parameters"
  if first.isUnsafe then throw <| refused "it is unsafe"
  let members := first.all
  let write : StateT (Std.HashMap Expr Expr) Shape _ := members.mapM fun member => do
    let .inductInfo v ← find member | throw <| IO.userError s!"expected an inductive type {member}"
    let ctors ← v.ctors.mapM fun ctor => do
      let info ← find ctor
      return (ctor, ← canon base producer members info.type)
    return (member, v.numIndices, ← canon base producer members v.type, ctors)
  let (types, _) ← write.run {}
  let names ← match Ethotype.Checker.Family.names { params := first.numParams, types } with
    | .ok names => pure names
    | .error reason => throw <| refused s!"it uses {reason}"
  let named := (members.zip names).foldl (fun map (member, name) => map.insert member name) ({} : NameMap Name)
  let mut shaped := (← get).shaped
  let mut rows := #[]
  for (member, _, type, ctors) in types, name in names do
    shaped := shaped.insert member name |>.insert (member ++ `rec) (name ++ `rec)
    let mut written := #[]
    for (ctor, type) in ctors, k in List.range ctors.length do
      shaped := shaped.insert ctor (.str name s!"c{k}")
      written := written.push (Constructor.mk (.str name s!"c{k}") (Ethotype.Checker.renamed named type))
    rows := rows.push (InductiveType.mk name (Ethotype.Checker.renamed named type) written.toList)
  -- A type that uses itself inside another type has further recursors, which the kernel names after the first type.
  for i in [1:first.numNested + 1] do
    shaped := shaped.insert (.str first.name s!"rec_{i}") (.str (names.headD first.name) s!"rec_{i}")
  -- Two types of the author with one shape are one type of the rule, which brings it once.
  let mut (brought, authors) := ((← get).brought, (← get).authors)
  unless brought.any (·.types.head?.map (·.name) == names.head?) do
    brought := brought.push { params := first.numParams, types := rows.toList }
    authors := authors.push members
  modify fun s => { s with shaped, brought, authors }
  let some name := shaped.find? n | throw <| IO.userError s!"{n} is no part of the type {first.name} that a rule can name"
  return name

end

/-- What a rule of the author is for the checker: the types that it brings, and its term. Definitions of the author are
    written out in both, and nothing of them is in the table but what they say. -/
def closed (base producer : Environment) (rule : Name) : IO (Shapes × Expr) := do
  let ((body, _), shapes) ← ((canon base producer [] (mkConst rule)).run {}).run {}
  return (shapes, body)

end Ethotype.Checker.Producer
