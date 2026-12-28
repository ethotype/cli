import Predicate

/- Names for the definitions, the types and the variables of a rule. Its table has none: definitions are written out in
   it, types are named by their shapes, and variables are counted. Whoever publishes the rule can give its names in a
   block of their own, and here is how Lean reads that block to show the rule.

   Only `inspect` uses this. No answer about a proof depends on it. What a block of names says is written out
   again, and that has to be the table of the rule. So it can only choose names, and where to put a name in place of
   a part of the rule. -/
open Lean
namespace Ethotype.Checker

/-- What a block of names declares, in its order. The types are still under the names of their shapes, and their terms
    have the names that are shown. -/
inductive Named where
  | types (types : Brought)
  | definition (name : Name) (value : Expr)

structure Names where
  /-- The rule with names in place of definitions. -/
  term : Expr
  declared : Array Named
  /-- The names of shapes and of their constructors, and the name to show for each. -/
  shapes : NameMap Name
  variables : List Name

namespace Names

/-- The name to show for a type of the rule, or for something that the kernel declares with it, such as `rec`. -/
def display (shapes : NameMap Name) (name : Name) : Name :=
  (shapes.find? name).getD <| match name with
    | .str type last => .str ((shapes.find? type).getD type) last
    | _ => name

/-- What a reader has to know about all of it. -/
def said := "The publisher chose the names of these definitions, types and variables. Lean has checked that they give this rule."

/-- A part of a name: a letter or `_`, and then letters, digits, `_`, `'`, `!` and `?`, all of them ASCII. So no name
    looks like another one because of a letter from another script, or has a character that nobody sees. -/
private def part (s : String) : Bool :=
  s.toList.head?.any (fun c => c.isAlpha || c == '_') && s.toList.all fun c => c.isAlphanum || "_'!?".contains c

/-- The name of a definition or a type. What begins with `_` is Lean's or ours, and `Rule.t…` names a shape. -/
def whole? (s : String) : Option Name := do
  let parts := s.splitOn "."
  guard (s.utf8ByteSize ≤ Limits.nameBytes && parts.all part && !s.startsWith "_")
  let name := parts.foldl .str .anonymous
  guard (shapeType? name).isNone
  return name

/-- The name of a variable or a constructor. -/
def single? (s : String) : Option Name := do
  guard (s.utf8ByteSize ≤ Limits.nameBytes && part s)
  return .str .anonymous s

/-- A row is a term twice: as it is shown, and as the table of the rule has it. -/
private structure Row where
  shown : Expr
  written : Expr
  /-- The rows that it uses. -/
  parts : List Nat
deriving Inhabited

private structure Reading where
  shapes : NameMap Name
  rows : Array Row := #[]
  declared : Array Named := #[]
  variables : List Name := []
  brought : Array Brought := #[]
  /-- The rows that declare types. -/
  types : List Nat := []

private abbrev Read := StateT Reading Option

/-- A row whose term is made of the terms of these rows, once with names and once without. -/
private def built (refs : List String) (make : Bool → List Expr → Option Expr) : Read Row := do
  let rows := (← get).rows
  let parts ← refs.mapM fun ref => nat ref
  let terms ← parts.mapM fun i => rows[i]?
  return { shown := ← make true (terms.map (·.shown)), written := ← make false (terms.map (·.written)), parts }

/-- A row that binds a variable with this name, or with none for `-`. -/
private def binding (name : String) (refs : List String) (make : Name → List Expr → Option Expr) : Read Row := do
  let name ← if name == "-" then pure Name.anonymous else single? name
  unless name.isAnonymous do modify fun s => { s with variables := name :: s.variables }
  built refs fun shown terms => make (if shown then name else .anonymous) terms

/-- `NAME DIGITS TYPE CONSTRUCTOR ROW …`, the words about one type in a row `t`: its shape and its row, the constructors
    with theirs, and the names to show. -/
private def type? (words : List String) : Option (Name × String × List (Name × String) × List (Name × Name)) := do
  let name :: digits :: row :: ctors := words | none
  let shape ← shapeType? (.str `Rule ("t" ++ digits))
  let own ← if name == "-" then pure none else some <$> whole? name
  let mut (left, found, names) := (ctors, [], (own.map (shape, ·)).toList)
  while !left.isEmpty do
    let name :: row :: rest := left | none
    left := rest
    let last := s!"c{found.length}"
    let given ← if name == "-" then pure (.str .anonymous last) else single? name
    -- Without a name for the type, its constructors have none either.
    guard (own.isSome || name == "-")
    if let some own := own then names := names ++ [(.str shape last, own ++ given)]
    found := found ++ [(.str shape last, row)]
  return (shape, row, found, names)

/-- `t PARAMS TYPE`, with `/ TYPE` for each further type. -/
private def types (params : String) (fields : List String) : Read Row := do
  let rows := (← get).rows
  let params ← atMost Limits.field params
  let row := fun (ref : String) => do
    let i ← nat ref
    return (i, ← rows[i]?)
  let mut (parts, shown, written) := (#[], #[], #[])
  for words in fields.splitOn "/" do
    let (shape, type, ctors, _) ← type? words
    let (i, type) ← row type
    let ctors ← ctors.mapM fun (name, ref) => return (name, ← row ref)
    parts := parts.push i ++ (ctors.map (·.2.1)).toArray
    shown := shown.push (InductiveType.mk shape type.shown (ctors.map fun (name, _, ctor) => ⟨name, ctor.shown⟩))
    written := written.push (InductiveType.mk shape type.written (ctors.map fun (name, _, ctor) => ⟨name, ctor.written⟩))
  let first ← shown[0]?
  modify fun s => { s with
    declared := s.declared.push (.types ⟨params, shown.toList⟩), brought := s.brought.push ⟨params, written.toList⟩
    types := rows.size :: s.types }
  return { shown := mkConst (display (← get).shapes first.name), written := mkConst first.name, parts := parts.toList }

private def row (text : String) : Read Row := do
  guard (text.utf8ByteSize ≤ Limits.rowBytes)
  match text.splitOn " " with
  | ["a", f, x] => built [f, x] fun | _, [f, x] => mkApp f x | _, _ => none
  | ["l", n, t, b] => binding n [t, b] fun | n, [t, b] => mkLambda n .default t b | _, _ => none
  | ["p", n, t, b] => binding n [t, b] fun | n, [t, b] => mkForall n .default t b | _, _ => none
  | ["d", n, t, v, b] => binding n [t, v, b] fun | n, [t, v, b] => mkLet n t v b | _, _ => none
  | ["b", i] => let i ← atMost Limits.bound i; built [] fun _ _ => mkBVar i
  | ["n", n] => let n ← nat n; built [] fun _ _ => mkRawNatLit n
  | ["s", i] => let i ← level i; built [] fun _ _ => mkSort i
  | ["j", n, i, x] =>
    let (i, n, shapes) := (← atMost Limits.field i, n.toName, (← get).shapes)
    built [x] fun | named, [x] => mkProj (if named then display shapes n else n) i x | _, _ => none
  | "c" :: n :: us =>
    guard (us.length ≤ Limits.level)
    let (us, n, shapes) := (← us.mapM (liftM ∘ level), n.toName, (← get).shapes)
    built [] fun named _ => mkConst (if named then display shapes n else n) us
  -- The definition NAME, which stands for the term of a row. The row itself is the definition.
  | ["e", n, v] =>
    let name ← whole? n
    let row ← built [v] fun _ terms => terms.head?
    -- A definition stands by itself. A term with a variable of something around it cannot.
    guard !row.shown.hasLooseBVars
    modify fun s => { s with declared := s.declared.push (.definition name row.shown) }
    return { row with shown := mkConst name }
  | "t" :: params :: fields => types params fields
  | _ => failure

/-- Whether the rule, its types and what they use need every row. A name that nothing uses would only be there to be
    read. -/
private def needed (rows : Array Row) (types : List Nat) : Bool := Id.run do
  let mut found := types.foldl (fun found i => found.set! i true) (Array.replicate rows.size false)
  found := found.set! (rows.size - 1) true
  for i in (List.range rows.size).reverse do
    if found[i]! then found := (rows[i]!.parts).foldl (fun found i => found.set! i true) found
  return found.all id

/-- Read a block of names for the rule in the file `rule`. Every row makes one term, so what it says is written out in as
    many steps as it has rows, however large that term would be without sharing. -/
def read (rule names : String) : IO Names := do
  let refuse := fun {α : Type} (reason : String) => (throw <| IO.userError s!"names: {reason}" : IO α)
  let (header, rows) ← readTable names Limits.namesBytes
  unless header == "ethotype-names-v1" do refuse "this is no block of names"
  unless rows.length ≤ Limits.namesRows do refuse s!"there are more than {Limits.namesRows} rows"
  -- A term can be there before the row that has the name for its type.
  let mut shapes := {}
  for text in rows do
    if let "t" :: _ :: fields := text.splitOn " " then
      for words in fields.splitOn "/" do
        for (shape, name) in ((type? words).map (·.2.2.2)).getD [] do shapes := shapes.insert shape name
  let mut state : Reading := { shapes }
  for text in rows, i in [0:rows.length] do
    let some (row, next) := (row text).run state | refuse s!"row {i} is no row of names"
    state := { next with rows := next.rows.push row }
  let some last := state.rows.back? | refuse "there is no rule"
  unless needed state.rows state.types do refuse "there is a row that nothing uses"
  -- The one comparison that counts.
  let (_, expected) ← readTable rule
  let found := (table state.brought last.written).toOption.map (·.toList)
  unless found == some expected do refuse "written out, they give another rule"
  return { state with term := last.shown }

/-- Let the kernel declare everything on the model of the rule, under the names that are shown. `ours` has what Lean
    needs to print a term, and a name must not be in there either. -/
def declare (names : Names) (ours model : Kernel.Environment) : IO Kernel.Environment := do
  let refuse := fun {α : Type} (reason : String) => (throw <| IO.userError s!"names: {reason}" : IO α)
  let add := fun (env : Kernel.Environment) (name : Name) (decl : Declaration) =>
    match env.addDeclCore Limits.steps.toUSize Limits.depth.toUSize decl none with
    | .ok env => pure env
    | .error e => match e with
      | .alreadyDeclared _ n => refuse s!"{n} is there already"
      | _ => refuse s!"Lean does not accept {name}"
  let mut (env, given) := (model, #[])
  for part in names.declared do
    match part with
    | .types ⟨params, types⟩ =>
      let name := display names.shapes
      let some first := types.head? | refuse "a row declares no type"
      env ← add env (name first.name) <| .inductDecl [] params (types.map fun type => {
        type with name := name type.name, ctors := type.ctors.map fun ctor => { ctor with name := name ctor.name } }) false
      given := given ++ (types.flatMap fun type => name type.name :: type.ctors.map (name ·.name)).toArray
    | .definition name value =>
      -- The type follows from the term. A type that the block gave would be one more thing to trust.
      let some type := (Kernel.check (Environment.ofKernelEnv env) {} value).toOption | refuse s!"Lean does not accept {name}"
      env ← add env name <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
      given := given.push name
  -- Lean writes `x.size` for `Nat.size x`, also if x is a constant. So no name goes on after the name of a value.
  for name in given do
    if (ours.find? name).isSome then refuse s!"{name} is there already"
    let mut before := name.getPrefix
    while !before.isAnonymous do
      if let some info := env.find? before then
        unless info.type matches .forallE .. | .sort _ do refuse s!"{name} could be a part of {before}"
      before := before.getPrefix
  -- And no variable has the name that a constant begins with.
  let firsts := env.constants.fold (init := ({} : NameSet)) fun all n _ => all.insert n.getRoot
  if let some name := names.variables.find? firsts.contains then refuse s!"the variable {name} hides another name"
  return env

end Ethotype.Checker.Names
