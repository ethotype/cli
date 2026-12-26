import PccCodec
import Lean.Data.Json
import Lean.Environment
import Lean.Util.Sorry

namespace PCC.Producer
/- Offline producer. Close the predicate or proof, inline every
   producer-only definition and lemma, and preserve sharing via back references.
   Binder names and pretty-printing metadata have no kernel significance. -/
open Lean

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

/-- The Lean file that a constant comes from. None if it came as data. -/
def origin (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?)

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

/-- What a model file defines, apart from its theorems. Its export starts from these. -/
def defined (env : Environment) (model : Name) : IO (List ConstantInfo) := do
  let some i := env.getModuleIdx? model | throw <| IO.userError "missing model"
  let own := env.header.moduleData[i]!.constants.toList.filter fun info =>
    -- Notation and tactics of the author have no place in the meaning of a rule.
    let syntactic := info.type.getUsedConstants.any (`Lean).isPrefixOf
    (info matches .defnInfo _ | .inductInfo _) && !info.isUnsafe && !info.isPartial && !syntactic
  if own.isEmpty then throw <| IO.userError s!"{model}.lean defines nothing"
  return own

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

/-- `runtime` is the contract of a proof: the number that holds its bytes, or the ByteArray of a rule about
    plain bytes. A table names it with the row `r` and does not spell it out. -/
partial def pack (base producer : Environment) (runtime : Option Expr) (e : Expr) : Pack Nat := do
  if let some i := (← get).ids[e]? then return i
  let sub := pack base producer runtime
  let row ← match e with
    | .app f x => if runtime == some e then pure "r" else pure s!"a {← sub f} {← sub x}"
    | .lam _ t b _ => pure s!"l {← sub t} {← sub b}"
    | .forallE _ t b _ => pure s!"p {← sub t} {← sub b}"
    | .letE _ t v b _ => pure s!"d {← sub t} {← sub v} {← sub b}"
    | .bvar i => pure s!"b {i}"
    | .lit (.natVal n) =>
      -- Keep small constants literal even if they coincide with the runtime.
      if n > 255 && runtime == some e then pure "r" else pure s!"n {n}"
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
        let body := if runtime.isSome && info matches .thmInfo .. then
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
   under a name that its author did not choose: `PCC.Family.names` gives it the name of its shape. The shape is
   the type as the checker gets it. A definition of the author is written out in it, as in the term of a rule,
   another type of the author has the name of its own shape, and a constant of the model keeps its name. -/
structure Shapes where
  shaped : NameMap Name := {}
  /-- The rows `t` of the rule, each after the types that it uses. -/
  brought : Array PCC.Brought := #[]
  /-- For each type the name of its shape and the names that its author gave: no part of the rule. -/
  display : Array Json := #[]
  /-- Definitions of the author, written out. -/
  bodies : NameMap Expr := {}

abbrev Shape := StateT Shapes IO

/-- The names of the fields of a constructor, after the parameters of its type. -/
private def fields (type : Expr) (params : Nat) : List String := Id.run do
  let mut (type, names) := (type, #[])
  for i in [0:type.getForallBinderNames.length] do
    let .forallE name _ body _ := type | break
    if i ≥ params then names := names.push (name.toString false)
    type := body
  return names.toList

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
  let names ← match PCC.Family.names { params := first.numParams, types } with
    | .ok names => pure names
    | .error reason => throw <| refused s!"it uses {reason}"
  let named := (members.zip names).foldl (fun map (member, name) => map.insert member name) ({} : NameMap Name)
  let mut shaped := (← get).shaped
  let mut (rows, display) := (#[], (← get).display)
  for (member, _, type, ctors) in types, name in names do
    shaped := shaped.insert member name |>.insert (member ++ `rec) (name ++ `rec)
    let mut written := #[]
    for (ctor, type) in ctors, k in List.range ctors.length do
      shaped := shaped.insert ctor (.str name s!"c{k}")
      written := written.push (Constructor.mk (.str name s!"c{k}") (PCC.renamed named type))
    rows := rows.push (InductiveType.mk name (PCC.renamed named type) written.toList)
    display := display.push <| Json.mkObj [("name", name.toString false), ("type", member.toString false),
      ("constructors", toJson (ctors.map (·.1.toString false))),
      ("fields", toJson (← ctors.mapM fun (ctor, _) => return fields (← find ctor).type first.numParams))]
  -- A type that uses itself inside another type has further recursors, which the kernel names after the first type.
  for i in [1:first.numNested + 1] do
    shaped := shaped.insert (.str first.name s!"rec_{i}") (.str (names.headD first.name) s!"rec_{i}")
  -- Two types of the author with one shape are one type of the rule, which brings it once.
  let mut brought := (← get).brought
  unless brought.any (·.types.head?.map (·.name) == names.head?) do
    brought := brought.push { params := first.numParams, types := rows.toList }
  modify fun s => { s with shaped, brought, display }
  let some name := shaped.find? n | throw <| IO.userError s!"{n} is no part of the type {first.name} that a rule can name"
  return name

end

/-- The rows `t` of a rule that brings these types, and the names of everything that the checker then has
    from them. `kernel` says whether the checker's kernel accepts them on the model. -/
def bringRows (base producer : Environment) (kernel : Kernel.Environment) (shapes : Shapes) : Pack Unit := do
  let mut kernel := kernel
  for types in shapes.brought do
    let (next, infos) ← match PCC.bring kernel types with
      | .ok found => pure found
      | .error reason => throw <| IO.userError s!"The checker would refuse a type of this rule: {reason}"
    kernel := next
    modify fun t => { t with known := infos.foldl (·.insert ·.name) t.known }
    let mut row := s!"t {types.params}"
    for type in types.types, i in List.range types.types.length do
      let digits := ((type.name.toString false).drop "Rule.t".length).toString
      row := row ++ (if i == 0 then " " else " / ") ++ s!"{digits} {← pack base producer none type.type}"
      for ctor in type.ctors do row := row ++ s!" {← pack base producer none ctor.type}"
    modify fun t => { t with rows := t.rows.push row }

end PCC.Producer
