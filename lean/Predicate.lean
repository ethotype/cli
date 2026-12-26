import PccCodec

/- Contracts, rules and proofs as the checker reads them, and the one statement that a proof has to prove. A rule
   and a proof are tables of terms and a contract is hex. No source, declaration, tactic or module comes from them. -/
open Lean
namespace PCC

/- Contracts -/

/-- The bytes of a contract in hex, with or without 0x. A contract can have no bytes. -/
def readContract (path : String) : IO ByteArray := do
  let limit := 2 * Limits.contract + 4  -- optional 0x and CRLF
  let data ← IO.FS.withFile path .read fun handle => handle.read (limit + 1).toUSize
  if data.size > limit then throw <| IO.userError "runtime file too large"
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 runtime"
  let hex := (text.trimAscii.dropPrefix "0x").toString
  unless hex.utf8ByteSize ≤ 2 * Limits.contract && hex.utf8ByteSize % 2 == 0 do
    throw <| IO.userError s!"expected 0–{Limits.contract} bytes of runtime hex"
  let mut bytes := ByteArray.empty
  let mut high := none
  for c in hex do
    unless c.isHexDigit do throw <| IO.userError "invalid runtime hex"
    let digit := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
    match high with
    | none => high := some digit
    | some first =>
      bytes := bytes.push (first * 16 + digit).toUInt8
      high := none
  return bytes

/-- A contract in a statement: this closed term, the one that Lean itself writes for such bytes (`toExpr`).

      ByteArray.mk (@List.toArray UInt8 [b₀, b₁, …])   with   bᵢ = @OfNat.ofNat UInt8 n (@UInt8.instOfNat n)

    The list is made of List.cons and List.nil, and n is the byte as a literal. Every byte is there, leading
    zeros too, and the contract without bytes is ByteArray.mk (@List.toArray UInt8 []). -/
def contractTerm (code : ByteArray) : Expr := Id.run do
  let uint8 := mkConst ``UInt8
  let byte := (Array.range 256).map fun n =>
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) uint8 (mkRawNatLit n) (mkApp (mkConst ``UInt8.instOfNat) (mkRawNatLit n))
  let mut list := mkApp (mkConst ``List.nil [.zero]) uint8
  for i in [:code.size] do
    list := mkApp3 (mkConst ``List.cons [.zero]) uint8 byte[code[code.size - 1 - i]!.toNat]! list
  return mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [.zero]) uint8 list)

/- Inputs -/

/-- What a rule takes after the contract: the code of further contracts, each a ByteArray, and then numbers. -/
structure Inputs where
  codes : Nat
  scalars : Nat

/-- The first line of a rule: `pcc-rule-v1` and the names of the inputs. The program knows more about the names. -/
def Inputs.read (header : String) : IO Inputs := do
  let "pcc-rule-v1" :: names := header.splitOn " " | throw <| IO.userError "invalid rule header"
  let codes := names.takeWhile (·.startsWith "code:")
  let scalars := names.drop codes.length
  unless names.length ≤ Limits.inputs && scalars.all (fun n => !n.isEmpty && !n.startsWith "code:") do
    throw <| IO.userError "code:SLOT inputs must precede scalar inputs"
  for name in codes do
    let slots := (name.drop 5).toString.splitOn "/"
    unless slots.length ≤ Limits.slots do throw <| IO.userError "code path too long"
    for slot in slots do
      unless slot.utf8ByteSize ≤ 78 && (nat slot).any (· < 2^256) do
        throw <| IO.userError "invalid code slot"
  return ⟨codes.length, scalars.length⟩

private def bytes := mkConst ``ByteArray
private def number := mkConst `Nat
private def bool := mkConst `Bool

/-- `T₁ → … → Tₙ → result`, where the result has no free variable of these. -/
private def arrows (types : List Expr) (result : Expr) : Expr :=
  types.foldr (mkForall .anonymous .default) result

/-- The type of a rule: the contract, its inputs, and then a proposition. -/
def Inputs.rule (inputs : Inputs) : Expr :=
  arrows (List.replicate (1 + inputs.codes) bytes ++ List.replicate inputs.scalars number) (mkSort .zero)

/-- The type of an evaluator: the numbers alone, and then a Bool. -/
def Inputs.evaluator (inputs : Inputs) : Expr := arrows (List.replicate inputs.scalars number) bool

/- Statements -/

/-- What a proof says about its rule: that it holds, that it does not, that it holds exactly if a test of the
    inputs is true, or that it holds if the test is true. -/
inductive Claim where
  | pass | fail | iff | «if»
deriving BEq

def Claim.all : List (String × Claim) := [("PASS", .pass), ("FAIL", .fail), ("IFF", .iff), ("IF", .if)]

def Claim.name (claim : Claim) : String := ((Claim.all.find? (·.2 == claim)).map (·.1)).getD ""

/-- Whether the proof brings an evaluator. Then its rule has numbers as inputs, and otherwise it has none. -/
def Claim.tests (claim : Claim) : Bool := claim == .iff || claim == .if

/-- A premise of a proof: its rule, and which contracts of the proof that rule is about. 0 is the contract of the
    proof itself, and i the i-th code input of its rule. -/
structure Premise where
  rule : Expr
  contracts : List Nat

/-- The free variable that stands for the evaluator in a statement. -/
private def test := mkFVar ⟨`test⟩

/-- What is claimed about a rule for these contracts. With an evaluator it is claimed for all numbers. -/
private def claimed (claim : Claim) (rule : Expr) (contracts : List Expr) (inputs : Inputs) : Expr :=
  let numbers := (List.range inputs.scalars).toArray.map fun i => mkFVar ⟨.num `number i⟩
  let holds := mkAppN (mkAppN rule contracts.toArray) numbers
  let accepted := mkApp3 (mkConst `Eq [.succ .zero]) bool (mkAppN test numbers) (mkConst `Bool.true)
  let body := match claim with
    | .pass => holds
    | .fail => mkApp (mkConst `Not) holds
    | .iff => mkApp2 (mkConst `Iff) holds accepted
    | .if => mkForall .anonymous .default accepted holds
  numbers.foldr (fun x body => mkForall .anonymous .default number (body.abstract #[x])) body

/-- The statement of a proof, before its evaluator is known. There is no other place where one is made.

      ∀ (c₁ … cₖ : ByteArray), P₁ → … → Pₘ → claimed (rule contract c₁ … cₖ)

    c₁ … cₖ are the code inputs of the rule. Each premise says that its own rule holds for its contracts, which are
    some of `contract`, c₁ … cₖ. So the premises stand between what the proof is given and what it claims, whatever
    it claims, and nothing about a premise is assumed anywhere else. The terms of the rules and the contract are
    closed. All variables here are free ones until they are bound, so no index of a bound variable is counted. -/
def statement (claim : Claim) (rule contract : Expr) (inputs : Inputs) (premises : List Premise) : IO Expr := do
  let codes := (List.range inputs.codes).toArray.map fun i => mkFVar ⟨.num `code i⟩
  let contracts := contract :: codes.toList
  let facts ← premises.mapM fun premise => do
    let named ← premise.contracts.mapM fun i => match contracts[i]? with
      | some code => pure code
      | none => throw <| IO.userError "a premise is about a contract that the proof lacks"
    return mkAppN premise.rule named.toArray
  let body := arrows facts (claimed claim rule contracts inputs)
  return codes.foldr (fun c body => mkForall .anonymous .default bytes (body.abstract #[c])) body

/-- The statement with this evaluator, which is a closed term. -/
def withTest (statement : Expr) (evaluator : Option Expr) : Expr :=
  match evaluator with
  | some f => statement.replaceFVar test f
  | none => statement

/-- What the statement says about these contracts, once its premises are facts. -/
def conclusion (claim : Claim) (rule : Expr) (contracts : List Expr) (inputs : Inputs) (evaluator : Option Expr) : Expr :=
  withTest (claimed claim rule contracts inputs) evaluator

/-- Let the kernel read a statement as a proposition about every possible evaluator. The checker does this for all
    proofs on the model alone, with the types that the rules bring, before it reads any library. A library
    declares only names that are new, so it gives no name of a statement a meaning. A type that a rule brings
    can be in a library too, and only as the same type, see `meet`. The names that the checker itself writes into a
    statement and into what it derives from one are in Init. -/
def fix (model : Kernel.Environment) (inputs : Inputs) (statement : Expr) : IO Unit := do
  discard <| define model "statement about this contract" `_pcc.statement
    (mkForall .anonymous .default inputs.evaluator (mkSort .zero))
    (mkLambda .anonymous .default inputs.evaluator (statement.abstract #[test]))
  for n in [`Not, `Iff, `Eq, `Eq.refl, `Bool, `Bool.true, `Bool.false, `Nat, ``ByteArray] do
    unless (model.find? n).isSome do throw <| IO.userError s!"The model and its base lack {n}"

/- Rules -/

/-- A rule as the kernel has read it. -/
structure Rule where
  term : Expr
  inputs : Inputs
  /-- The environment that the rule was read on, with the types that the rule brings. -/
  env : Kernel.Environment
  /-- For each row `t`, what the kernel added: types, constructors and recursors. -/
  brought : Array (Brought × Array ConstantInfo) := #[]

/-- The names of the types that a rule brings. Their constructors and recursors are under these names. -/
def Rule.types (rule : Rule) : List Name := rule.brought.toList.flatMap fun (types, _) => types.types.map (·.name)

/-- Let the kernel add the types that a rule brings, one row `t` after the other. -/
private def bringAll (env : Kernel.Environment) (brought : Array Brought) :
    IO (Kernel.Environment × Array (Brought × Array ConstantInfo)) := do
  if brought.isEmpty then return (env, #[])
  alone fun _ => do
    let mut (env, found) := (env, #[])
    for types in brought do
      match bring env types with
      | .ok (next, infos) => (env, found) := (next, found.push (types, infos))
      | .error reason => throw <| IO.userError s!"invalid type of the rule: {reason}"
    return (env, found)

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

/-- The one table of a rule: for each type that it brings the rows of its terms and then its row `t`, and after them
    the rows of the rule. A row comes when it is first needed, parts before the whole and from left to right, and
    never twice. So a term has one table, and no two CIDs stand for one rule on one model. -/
def table (brought : Array Brought) (body : Expr) : Except String (Array String) := do
  let mut state : Spelled := {}
  for types in brought do
    let mut row := s!"t {types.params}"
    for type in types.types, i in List.range types.types.length do
      let digits := ((type.name.toString false).drop "Rule.t".length).toString
      let (term, next) ← (spell [] type.type).run state
      state := next
      row := row ++ (if i == 0 then " " else " / ") ++ s!"{digits} {term}"
      for ctor in type.ctors do
        let (term, next) ← (spell [] ctor.type).run state
        state := next
        row := row ++ s!" {term}"
    state := { state with rows := state.rows.push row }
  -- The last row is the rule, so a term that is there already would be another rule.
  let (last, whole) ← (spell [] body).run state
  unless last + 1 == whole.rows.size do throw "the rule is a part of a type that it brings"
  return whole.rows

/-- Read a rule on its model. The kernel checks the types that it brings and then its term. The term may use what
    the model and its base declare and those types, and nothing else. -/
def readRule (model : Kernel.Environment) (path : String) : IO Rule := do
  let (header, rows) ← readTable path
  let inputs ← Inputs.read header
  let some (terms, brought) := decode rows | throw <| IO.userError "invalid rule table"
  let some body := terms.back? | throw <| IO.userError "invalid rule table"
  let own := brought.toList.flatMap fun row => row.types.map (·.name)
  for e in terms do
    if let some n := reference? e then
      -- A type by its shape is no part of a model. The rule brings it in a row `t`, or cannot use it.
      if let some type := shapeType? n then
        unless own.contains type do throw <| IO.userError s!"The rule uses {n}, and it does not bring the type {type}"
      else unless (model.find? n).isSome do
        throw <| IO.userError s!"The rule uses {n}, but neither its model nor Init and Std of its Lean declare it"
  let (env, brought) ← bringAll model brought
  let checked ← define env "rule" `_pcc.predicate inputs.rule body
  -- A type that the rule brings and does not use is read like the others.
  let types := brought.flatMap fun (_, infos) => infos.map (·.name)
  discard <| (do audit checked `_pcc.predicate; types.forM (audit checked)).run {}
  if let some idle := idle? body (brought.map (·.1)) then
    throw <| IO.userError s!"The rule brings the type {idle}, and it does not use it"
  match table (brought.map (·.1)) body with
  | .ok only => unless only.toList == rows do throw <| IO.userError "This is not the one table of this rule"
  | .error reason => throw <| IO.userError s!"A rule cannot have this table: {reason}"
  return { term := body, inputs, env, brought }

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

/-- The types of a rule in another environment: the model with the types of other rules, or with libraries.

    What declares such a type there declares it under the same name, because the name is the hash of the shape, and
    the checker accepts no other declaration under such a name, see `PCC.Model.load`. So the type is there
    already, and it is the type of the rule: its shape has the same hash here, and everything that the kernel
    derived from it is the same as on the model alone. A type that is not there is added by the kernel as the
    rule wrote it. Nothing else of the rule is touched: a library declares no name of the model again. -/
def meet (env : Kernel.Environment) (rule : Rule) : IO Kernel.Environment := do
  if rule.brought.isEmpty then return env
  alone fun _ => do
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

/- Proofs -/

/-- A proof as its table says it. Nothing in it is trusted. -/
structure Proof where
  claim : Claim
  /-- The CID of the uppermost library that it uses. -/
  library : Option String
  evaluator : Option Expr
  /-- For each premise the contracts that it is about, see `Premise`. -/
  premises : List (List Nat)
  /-- Everything that the table names. -/
  names : List Name
  term : Expr

/-- Numbers with commas between them, all different and below `limit`. -/
def indices (field : String) (limit length : Nat) : IO (List Nat) := do
  let fields := field.splitOn ","
  unless fields.length ≤ length do throw <| IO.userError "invalid index list"
  let ids ← fields.mapM fun text => do
    let some i := (guard (text.utf8ByteSize ≤ 2) : Option Unit).bind fun _ => nat text
      | throw <| IO.userError "invalid index"
    unless i < limit do throw <| IO.userError "out-of-range index"
    return i
  unless ids.eraseDups == ids do throw <| IO.userError "repeated index"
  return ids

/-- `CONTRACTS:CID` for each premise. The program compares the CID with the rule that it hands on. -/
def premiseIndices (refs : List String) (codes : Nat) : IO (List (List Nat)) := do
  unless refs.length ≤ Limits.premises do throw <| IO.userError s!"more than {Limits.premises} premises"
  refs.mapM fun ref => do
    let [field, cid] := ref.splitOn ":" | throw <| IO.userError "invalid premise reference"
    unless cid.utf8ByteSize == 59 do throw <| IO.userError "invalid premise CID"
    indices field (1 + codes) (1 + Limits.inputs)

/-- Read a proof about a contract for a rule with these inputs. `digest` is the SHA-256 of the contract. -/
def readProof (path : String) (inputs : Inputs) (code : ByteArray) (digest : String) (contract : Expr) : IO Proof := do
  let (header, rows) ← readTable path Limits.proofBytes
  let wrong := IO.userError "invalid proof header"
  unless header.utf8ByteSize ≤ Limits.proofHeader do throw wrong
  let "pcc-proof-v1" :: claim :: size :: hash :: library :: index :: refs := header.splitOn " " | throw wrong
  let some claim := Claim.all.lookup claim | throw wrong
  unless size == toString code.size && hash == digest do throw wrong
  unless library == "-" || library.utf8ByteSize == 59 do throw wrong
  let premises ← premiseIndices refs inputs.codes
  let some (terms, _) := decode rows (some contract) Limits.proofRows | throw <| IO.userError "invalid proof table"
  let some term := terms.back? | throw <| IO.userError "missing proof"
  unless claim.tests == (inputs.scalars > 0) do
    throw <| IO.userError <| if claim.tests then s!"The claim {claim.name} is for a rule with values, and this rule has none"
      else s!"The claim {claim.name} is for a rule without values, and this rule has some"
  let evaluator ← if !claim.tests then
      unless index == "-" do throw <| IO.userError "unexpected evaluator"
      pure none
    else match (nat index).bind (terms[·]?) with
      | some f => pure (some f)
      | none => throw <| IO.userError "invalid evaluator"
  let names := terms.foldl (init := ({} : NameSet)) fun names e => (reference? e).elim names names.insert
  return { claim, library := if library == "-" then none else some library, evaluator, premises, names := names.toList, term }

/- For the tools of an author. A proof is written with types that its author declared, under names that the
   author chose, and the checker has the types of the rule under the names of their shapes. These two functions
   find the author's types for those of a rule. The checker itself never uses them. -/

/-- Whether a constant comes with Lean or with the tools, and not from a file of the author. -/
private def shipped (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]?).any fun module =>
      [`Init, `Std, `Lean].contains module.getRoot ||
        (verifierModules ++ [`PccPack, `Prove, `PccExport]).contains module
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

/-- The contract in the generated Target module, which the author's proof is about. The checker reads it alike. -/
elab "contract%" : term => return contractTerm (← readContract "runtime.hex")

/-- A rule in the generated Target module, with the author's own types where it brings types. `model` is the
    author's model file, if there is one. -/
elab "rule% " path:str model:(ident)? : term => do
  let model := model.map fun model => ({ module := model.getId } : Import)
  let base ← importModules (#[{ module := `Init }, { module := `Std }] ++ model.toArray) {}
  let rule ← readRule base.toKernelEnv path.getString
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

end PCC
