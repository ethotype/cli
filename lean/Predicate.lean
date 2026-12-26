import PccCodec

/- The only untrusted inputs are runtime bytes and a backwards-referencing
   expression table. No source, declaration, tactic, or module comes from it. -/
open Lean
namespace PCC

-- Portable contracts use the EIP-170 bound. Count the original hex digits
-- separately so that leading zero bytes are part of the checked target.
def maxRuntimeBytes := 24576

-- The two fields of Demo.Code, and the same bytes one by one. The checker builds every term of the model by
-- name and uses none of its types, so it compiles without a model.
structure Runtime where
  size : Nat
  bytes : Nat
  data : ByteArray

-- Only a rule that takes plain bytes can be about a contract without any.
def readRuntime (path : String) (empty := false) : IO Runtime := do
  let limit := 2 * maxRuntimeBytes + 4  -- optional 0x and CRLF
  let data ← IO.FS.withFile path .read fun handle => handle.read (limit + 1).toUSize
  if data.size > limit then throw <| IO.userError "runtime file too large"
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 runtime"
  let hex := (text.trimAscii.dropPrefix "0x").toString
  let n := hex.utf8ByteSize
  unless (n > 0 || empty) && n ≤ 2 * maxRuntimeBytes && n % 2 == 0 do
    throw <| IO.userError s!"expected {if empty then 0 else 1}–24576 bytes of runtime hex"
  let mut value := 0
  let mut bytes := ByteArray.empty
  let mut high := none
  for c in hex do
    unless c.isHexDigit do throw <| IO.userError "invalid runtime hex"
    let digit := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
    value := value * 16 + digit
    match high with
    | none => high := some digit
    | some first =>
      bytes := bytes.push (first * 16 + digit).toUInt8
      high := none
  return ⟨n / 2, value, bytes⟩

-- The generated Target module and independent verifier use the same decoder.
elab "runtimeCode%" : term => do
  let code ← readRuntime "runtime.hex"
  return mkApp2 (mkConst `Demo.Code.mk) (mkNatLit code.size) (mkNatLit code.bytes)

/- A predicate-v2 rule takes the contract as Lean's own ByteArray. The checker gives it this closed term, the
   one that Lean itself writes for such bytes (`toExpr`):

     ByteArray.mk (@List.toArray UInt8 [b₀, b₁, …])   with   bᵢ = @OfNat.ofNat UInt8 n (@UInt8.instOfNat n)

   The list is made of List.cons and List.nil, and n is the byte as a literal. Every byte is there, leading
   zeros too, and the contract without bytes is ByteArray.mk (@List.toArray UInt8 []). -/
def bytesTerm (code : Runtime) : Expr := Id.run do
  let uint8 := mkConst ``UInt8
  let byte := (Array.range 256).map fun n =>
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) uint8 (mkRawNatLit n) (mkApp (mkConst ``UInt8.instOfNat) (mkRawNatLit n))
  let mut list := mkApp (mkConst ``List.nil [.zero]) uint8
  for i in [:code.data.size] do
    list := mkApp3 (mkConst ``List.cons [.zero]) uint8 byte[code.data[code.data.size - 1 - i]!.toNat]! list
  return mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [.zero]) uint8 list)

/-- What that term names. Definitions that arrive as data must declare all of it, like everything that a
    rule uses. -/
def bytesNames : List Name :=
  [``ByteArray, ``ByteArray.mk, ``List.toArray, ``List.cons, ``List.nil, ``UInt8, ``OfNat.ofNat, ``UInt8.instOfNat]

-- The same term for the generated Target module of a rule about bytes.
elab "runtimeBytes%" : term => do
  return bytesTerm (← readRuntime "runtime.hex" (empty := true))

def predicateType (count : Nat) (bytes := false) :=
  mkForall .anonymous .default (mkConst (if bytes then ``ByteArray else `Demo.Code)) (bindInputs count (mkSort .zero))

-- A linked implementation occupies one source but contributes two arguments.
-- Its size and bytes are supplied by the kernel instantiation, never by a user.
structure Inputs where
  codes : Nat
  count : Nat  -- remaining uint256 arguments
  -- predicate-v2: the contract is a ByteArray, and no input is the code of another contract.
  bytes : Bool := false
  -- predicate-v3: such a rule that can bring types of its own, in rows `t`.
  typed : Bool := false

def Inputs.arity (inputs : Inputs) : Nat := inputs.count + 2 * inputs.codes

def inputShape (header : String) : IO Inputs := do
  let version :: names := header.splitOn " " | throw <| IO.userError "invalid predicate header"
  let typed := version == "predicate-v3"
  unless version == "predicate-v1" || version == "predicate-v2" || typed do throw <| IO.userError "invalid predicate header"
  let bytes := version == "predicate-v2" || typed
  let codes := names.takeWhile (·.startsWith "code:")
  let scalars := names.drop codes.length
  unless names.length ≤ 8 &&
      scalars.all (fun n => !n.isEmpty && !n.startsWith "code:") do
    throw <| IO.userError "code:SLOT inputs must precede scalar inputs"
  for name in codes do
    let slots := (name.drop 5).toString.splitOn "/"
    unless slots.length ≤ 8 do throw <| IO.userError "code path too long"
    for slot in slots do
      unless slot.utf8ByteSize ≤ 78 && (nat slot).any (· < 2^256) do
        throw <| IO.userError "invalid code slot"
  if bytes && !codes.isEmpty then throw <| IO.userError "A predicate-v2 rule cannot take code:SLOT inputs yet"
  return ⟨codes.length, scalars.length, bytes, typed⟩

-- All indexes are canonical decimals. A premise names its own runtime first,
-- followed by its code inputs, all relative to the parent theorem.
def indices (field : String) (limit length : Nat) : IO (List Nat) := do
  let fields := field.splitOn ","
  unless !fields.isEmpty && fields.length ≤ length do throw <| IO.userError "invalid index list"
  fields.mapM fun text => do
    unless text.utf8ByteSize ≤ 2 do throw <| IO.userError "invalid index"
    let some i := nat text | throw <| IO.userError "invalid index"
    unless i < limit do throw <| IO.userError "out-of-range index"
    return i

def premiseIndices (refs : List String) (codes : Nat) : IO (List (List Nat)) := do
  unless !refs.isEmpty && refs.length ≤ 8 do throw <| IO.userError "expected 1–8 premises"
  refs.mapM fun ref => do
    let [field, cid] := ref.splitOn ":" | throw <| IO.userError "invalid premise reference"
    -- The wrapper verifies CIDs against the exact predicate tables.
    unless cid.utf8ByteSize == 59 do throw <| IO.userError "invalid premise CID"
    let ids ← indices field (1 + codes) 9
    unless ids.eraseDups == ids do throw <| IO.userError "repeated code index"
    return ids

def selectIndices {α : Type} (items : Array α) (ids : List Nat) : IO (List α) :=
  ids.mapM fun i => do
    let some item := items[i]? | throw <| IO.userError "unknown index"
    return item

-- Apply the selected runtime, then each additional code's exact size and bytes.
def applyCodes (rule : Expr) (codes : List Expr) : IO Expr := do
  let runtime :: others := codes | throw <| IO.userError "missing runtime"
  return others.foldl (fun policy impl =>
    mkApp2 policy (mkApp (mkConst `Demo.Code.size) impl) (mkApp (mkConst `Demo.Code.bytes) impl))
    (mkApp rule runtime)

def conclusion (policy : Expr) (evaluator : Option Expr) (count : Nat) : Expr :=
  match evaluator with
  | none => policy
  | some f => evaluationGoal policy f count

-- Quantify over all code inputs, then all premise proofs in header order.
-- The conclusion is direct for a static rule, or an equivalence for all scalars.
def linkGoal (rule runtime : Expr) (inputs : Inputs) (premises : List Expr)
    (refs : List (List Nat)) (evaluator : Option Expr) : IO Expr := do
  unless premises.length == refs.length do throw <| IO.userError "wrong number of premises"
  let vars := (List.range inputs.codes).reverse.map mkBVar
  let codes := runtime :: vars
  let hypotheses ← (premises.zip refs).mapM fun (p, ids) => do
    applyCodes p (← selectIndices codes.toArray ids)
  let goal := conclusion (← applyCodes rule codes) evaluator inputs.count
  let body := hypotheses.foldr (fun h g =>
    mkForall .anonymous .default h (g.liftLooseBVars 0 1)) goal
  return vars.foldr (fun _ g => mkForall .anonymous .default (mkConst `Demo.Code) g) body

/-- A rule as the kernel has read it. -/
structure Rule where
  term : Expr
  inputs : Inputs
  /-- The environment that the rule was read on, with the types that the rule brings. -/
  env : Kernel.Environment
  /-- For each row `t` of a predicate-v3 table, what the kernel added: types, constructors and recursors. -/
  brought : Array (Brought × Array ConstantInfo) := #[]

/-- Let the kernel add the types that a rule brings, one row `t` after the other. On a thread of its own, so
    that the rule and its proof have the budget of the kernel that they have without such types. -/
def bringAll (env : Kernel.Environment) (brought : Array Brought) :
    IO (Kernel.Environment × Array (Brought × Array ConstantInfo)) := do
  if brought.isEmpty then return (env, #[])
  let adding ← IO.asTask (prio := .dedicated) do
    let mut (env, found) := (env, #[])
    for types in brought do
      match bring env types with
      | .ok (next, infos) => (env, found) := (next, found.push (types, infos))
      | .error reason => throw <| IO.userError s!"invalid type of the rule: {reason}"
    return (env, found)
  IO.ofExcept (← IO.wait adding)

/-- The first type of a row `t` that neither the rule's term nor a type brought after it uses. Such a row would only
    give the same rule another CID. A type is used under its own name or that of a constructor or a recursor. -/
def idle? (body : Expr) (brought : Array Brought) : Option Name := Id.run do
  let mut readers := [body]
  for row in brought.reverse do
    let own := row.types.map (·.name)
    let named := fun (part : Expr) => (reference? part).bind shapeType? |>.any own.contains
    unless readers.any fun reader => (reader.find? named).isSome do return own.head?
    readers := row.types.flatMap (fun type => type.type :: type.ctors.map (·.type)) ++ readers
  return none

-- No declaration from the author enters this environment. Only kernel-checked
-- terms over the installed model can become predicates. A predicate-v3 rule can bring types, which the kernel
-- checks first, and which have the names of their shapes and no name that an author chose.
def readRule (env : Kernel.Environment) (path : String) : IO Rule := do
  let (header, rows) ← readTable path
  let inputs ← inputShape header
  let some (terms, brought) := decodeTyped rows (typed := inputs.typed) | throw <| IO.userError "invalid predicate table"
  let some body := terms.back? | throw <| IO.userError "invalid predicate table"
  let (env, brought) ← bringAll env brought
  let decl := Declaration.defnDecl {
    name := `_pcc.predicate, levelParams := [], type := predicateType inputs.arity inputs.bytes,
    value := body, hints := .abbrev, safety := .safe }
  let .ok checked := env.addDeclCore 5000000 8192 decl none
    | throw <| IO.userError "kernel rejected predicate"
  -- A type that the rule brings and does not use is read like the others.
  let types := brought.flatMap fun (_, infos) => infos.map (·.name)
  discard <| (do audit checked `_pcc.predicate; types.forM (audit checked)).run {}
  if inputs.typed then
    if brought.isEmpty then throw <| IO.userError "A predicate-v3 table brings a type. Without one a rule is a predicate-v2 table"
    if let some idle := idle? body (brought.map (·.1)) then
      throw <| IO.userError s!"The rule brings the type {idle}, and it does not use it"
  return { term := body, inputs, env, brought }

def readPredicate (env : Kernel.Environment) (path : String) : IO (Expr × Inputs) := do
  let rule ← readRule env path
  return (rule.term, rule.inputs)

/-- Whether two environments have the same declaration under a name that the kernel derived from a type. -/
private def derivedAlike (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type && match a, b with
    | .inductInfo x, .inductInfo y => x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
        x.ctors == y.ctors && x.numNested == y.numNested && !x.isUnsafe && !y.isUnsafe
    | .ctorInfo x, .ctorInfo y => x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
        x.numFields == y.numFields && !x.isUnsafe && !y.isUnsafe
    | .recInfo x, .recInfo y => x.all == y.all && x.numParams == y.numParams && x.numIndices == y.numIndices &&
        x.numMotives == y.numMotives && x.numMinors == y.numMinors && x.k == y.k && !x.isUnsafe && !y.isUnsafe &&
        x.rules.length == y.rules.length && (x.rules.zip y.rules).all fun (r, s) =>
          r.ctor == s.ctor && r.nfields == s.nfields && r.rhs == s.rhs
    | _, _ => false

/-- The types of a rule in the environment of its proof: the model with the libraries on it.

    A library that declares such a type declares it under the same name, because the name is the hash of the shape,
    and the checker accepts no other declaration under such a name, see `PCC.Model.load`. So the type is there
    already, and it is the type of the rule: its shape has the same hash here, and everything that the kernel
    derived from it is the same as on the model alone. A type that no library declares is added by the kernel
    as the rule wrote it. Nothing else of the rule is touched: a library declares no name of the model again. -/
def meet (env : Kernel.Environment) (rule : Rule) : IO Kernel.Environment := do
  if rule.brought.isEmpty then return env
  let meeting ← IO.asTask (prio := .dedicated) do
    let mut env := env
    for (types, infos) in rule.brought do
      let some first := types.types.head? | throw <| IO.userError "a row declares no type"
      if (env.find? first.name).isNone then
        match bring env types with
        | .ok (next, _) => env := next
        | .error reason => throw <| IO.userError s!"invalid type of the rule beside the libraries: {reason}"
      else
        let certified := (Family.find env first.name).map (·.certified)
        unless certified matches some (Except.ok _) do
          throw <| IO.userError s!"A library declares {first.name} with another shape than the rule"
      for info in infos do
        unless (env.find? info.name).any (derivedAlike info) do
          throw <| IO.userError s!"A library and the rule differ in {info.name}"
    return env
  IO.ofExcept (← IO.wait meeting)

/- For the tools of an author. A proof is written with types that its author declared, under names that the
   author chose, and the checker has the types of the rule under the names of their shapes. These two functions
   find the author's types for those of a rule. The checker itself never uses them. -/

/-- Whether a constant comes with Lean or with the tools, and not from a file of the author. -/
private def shipped (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]?).any fun module =>
      [`Init, `Std, `Lean].contains module.getRoot ||
        (verifierModules ++ [`Bytecode, `ExitModel, `PccPack, `Prove, `PccExport]).contains module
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
      let earliest := others.foldl (fun least n _ => min least (file n)) env.header.moduleNames.size
      let same := fun (shape : Expr) (name : Name) => match pairs.find? (·.1 == name) with
        | some (_, author) => (env.find? author).any fun info =>
            let type := if others.isEmpty then info.type else Id.run <| (rewritten env others earliest info.type).run' ({}, {})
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

-- A linked proof hands contracts on as Demo.Code. So a rule about plain bytes has no such proof and is no
-- premise of one.
def readLinked (env : Kernel.Environment) (path : String) : IO (Expr × Inputs) := do
  let (rule, inputs) ← readPredicate env path
  if inputs.bytes then throw <| IO.userError "A predicate-v2 rule cannot have or be part of a linked proof yet"
  return (rule, inputs)

def readPremise (env : Kernel.Environment) (path : String) : IO (Expr × Inputs) := do
  let (rule, inputs) ← readLinked env path
  unless inputs.count == 0 do throw <| IO.userError "premises cannot have scalar inputs"
  return (rule, inputs)

-- Used only in the fixed local Target.lean supplied by the developer tool.
elab "predicate%" own:(ident)? : term => do
  let (header, _) ← readTable "predicate.expr"
  let models := if (← inputShape header).codes > 0 then #[`Bytecode] else
    match own with
    | some own => #[`Bytecode, own.getId]
    | none => #[`ExitModel]
  let base ← importModules (models.map fun name => {module := name}) {}
  let rule ← readRule base.toKernelEnv "predicate.expr"
  if rule.brought.isEmpty then return rule.term
  -- The rule brings types. The proof is about the types of its author that have these shapes.
  let (shapes, authors) := ownTypes (← getEnv) base.toKernelEnv (rule.brought.map (·.1))
  for (types, _) in rule.brought do
    for type in types.types do
      unless authors.contains type.name do
        throwError "The rule brings the type {type.name}, and no type here has its shape. Import the file that declares the types of the rule"
  let term := renamed authors rule.term
  -- A type of the author may have fields of two types with one shape. A term that goes on into both of them has
  -- one name for the two, and does not fit the author's type.
  if shapes.size > authors.size && (Kernel.check (← getEnv) {} term) matches .error _ then
    let more := shapes.toList.filterMap fun (author, shape) =>
      if authors.find? shape == some author || !(shapeType? shape == some shape) then none
      else some s!"{author} and {(authors.find? shape).getD shape}"
    throwError "The rule has one type where the types here are two with one shape: {", ".intercalate more}. Declare one type for both in the file of the library, and use it in both places"
  return term

elab "premise% " n:num : term => do
  unless n.getNat < 8 do throwError "expected a premise index from 0 to 7"
  let base ← importModules #[{module := `Bytecode}] {}
  return (← readPremise base.toKernelEnv s!"p{n.getNat}.expr").1

end PCC
