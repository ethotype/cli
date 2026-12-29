import EthotypeCodec

/- Contracts, rules and proofs as the checker reads them, and the one statement that a proof has to prove. A rule
   and a proof are tables of terms and a contract is hex. No source, declaration, tactic or module comes from them. -/
open Lean
namespace Ethotype.Checker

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

/-- The first line of a rule: `ethotype-rule-v1` and the names of the inputs. The program knows more about the names. -/
def Inputs.read (header : String) : IO Inputs := do
  let "ethotype-rule-v1" :: names := header.splitOn " " | throw <| IO.userError "invalid rule header"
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
  discard <| define model "statement about this contract" `_ethotype.statement
    (mkForall .anonymous .default inputs.evaluator (mkSort .zero))
    (mkLambda .anonymous .default inputs.evaluator (statement.abstract #[test]))
  for n in [`Not, `Iff, `Eq, `Eq.refl, `Bool, `Bool.true, `Bool.false, `Nat, ``ByteArray] do
    unless (model.find? n).isSome do throw <| IO.userError s!"The model and its base lack {n}"

/- Rules -/

/- The sealed box

   On a model with parts, only names of the model read code. A rule there compares code and hands it to names of its
   model. It uses none of the names that Lean itself has for bytes, so it cannot take the code apart beside the model.
   Then everything about how code is read and run is in the model, where a publisher names it and says what it leaves
   out. This says nothing about the names of the model: one of them can hand out single bytes, and `hands` lists
   them for whoever shows the rule. -/

/-- Whether a name of Init or Std has `ByteArray` anywhere in its type. Such a name can take bytes apart, or make code
    out of other data. `ByteArray` itself is only the type. `Eq` has no `ByteArray` in its type, so to compare stays
    free, and an instance for `ByteArray` has it, so `==` and `if code = x` do not. -/
def handlesBytes (lean : Kernel.Environment) (name : Name) : Bool :=
  name != ``ByteArray && (lean.find? name).any fun info => (info.type.find? (·.isConstOf ``ByteArray)).isSome

/-- The names that a row of a table uses. A field out of a structure is a use of its constructor: `String` is a
    structure over a `ByteArray`, and a field of it gives the bytes without any name. -/
def usedBy (env : Kernel.Environment) : Expr → List Name
  | .const name _ => [name]
  | .proj name _ _ => match env.find? name with
    | some (.inductInfo type) => type.ctors
    | _ => []
  | _ => []

/-- The names of Lean itself for bytes that the rows of a rule use, each once and in the order of the table. `lean`
    is Init and Std alone. The types that a rule brings are rows too, so their types and those of their constructors
    are read like its term. -/
def opens (lean : Kernel.Environment) (rows : Array Expr) : List Name := Id.run do
  let mut (seen, found) := (({} : NameSet), #[])
  for row in rows do
    for name in usedBy lean row do
      unless seen.contains name do
        seen := seen.insert name
        if handlesBytes lean name then found := found.push name
  return found.toList

/-- Whether a type ends in a sort after its arrows. A definition with such a type makes a type. -/
def makesType : Expr → Bool
  | .forallE _ _ body _ => makesType body
  | .sort _ => true
  | _ => false

/-- Whether a name stands for bytes: `ByteArray`, or a definition that makes a type out of it, such as
    `abbrev Code := ByteArray`, or out of such a definition, and so on. What is found for a name is kept in `known`,
    so no definition is read twice: a model is the data of its author, and its definitions can use each other in
    many ways. -/
partial def findBytes (env : Kernel.Environment) (name : Name) (known : NameMap Bool) : Bool × NameMap Bool :=
  if name == ``ByteArray then (true, known) else match known.find? name, env.find? name with
    | some found, _ => (found, known)
    | none, some (.defnInfo info) =>
      if !makesType info.type then (false, known) else
        -- A definition that is not safe can use itself, so it counts as read before its value is.
        let (found, known) := info.value.getUsedConstants.foldl (init := (false, known.insert name false))
          fun (found, known) used => if found then (found, known) else findBytes env used known
        (found, known.insert name found)
    | none, _ => (false, known)

/-- Whether bytes are anywhere in the type of a name, under whatever name the model has for them. -/
def hasBytes (env : Kernel.Environment) (name : Name) : Bool :=
  (env.find? name).any fun info => (info.type.getUsedConstants.foldl (init := (false, ({} : NameMap Bool)))
    fun (found, known) used => if found then (found, known) else findBytes env used known).1

/-- The name of field `i` of a structure, as the name of that argument of its constructor says. -/
def fieldName? (env : Kernel.Environment) (type : Name) (i : Nat) : Option Name := do
  let .inductInfo info ← env.find? type | none
  let rec argument : Expr → Nat → Option Name
    | .forallE name _ _ _, 0 => some (type ++ name)
    | .forallE _ _ body _, k + 1 => argument body k
    | _, _ => none
  argument (← env.find? (← info.ctors.head?)).type (info.numParams + i)

/-- The names of the model through which the rows of a rule handle code: those that it uses, that Init and Std do
    not declare and that have bytes in their type, also where the model has a name of its own for `ByteArray`. A
    field counts by its own name, and by the constructor of its structure if the model has no name for the field.
    Whoever shows a rule shows these, because no reader can tell from a type what such a name does with the bytes. -/
def hands (lean model : Kernel.Environment) (rows : Array Expr) : List Name := Id.run do
  let mut (seen, found) := (({} : NameSet), #[])
  for row in rows do
    let used := match row with
      | .proj type i _ => match (fieldName? model type i).filter (model.find? · |>.isSome) with
        | some field => [field]
        | none => usedBy model row
      | row => usedBy model row
    for name in used do
      unless seen.contains name do
        seen := seen.insert name
        if name != ``ByteArray && (lean.find? name).isNone && hasBytes model name then found := found.push name
  return found.toList

/-- A rule as the kernel has read it. -/
structure Rule where
  term : Expr
  inputs : Inputs
  /-- The environment that the rule was read on, with the types that the rule brings. -/
  env : Kernel.Environment
  /-- For each row `t`, what the kernel added: types, constructors and recursors. -/
  brought : Array (Brought × Array ConstantInfo) := #[]
  /-- The names of Lean itself for bytes that the rule uses, see `opens`. Only a rule on the model without parts has any. -/
  opens : List Name := []
  /-- The names of its model through which the rule handles code, see `hands`. Only who shows the rule asks for them. -/
  hands : Thunk (List Name) := Thunk.pure []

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
    the model and its base declare and those types, and nothing else.

    `lean` is Init and Std alone if the model has parts. Then the rule is in the sealed box: it uses none of their
    names for bytes. A rule on the model without parts has nothing but the code, and reads its bytes itself. -/
def readRule (lean : Option Kernel.Environment) (model : Kernel.Environment) (path : String) : IO Rule := do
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
  let checked ← define env "rule" `_ethotype.predicate inputs.rule body
  -- A type that the rule brings and does not use is read like the others.
  let types := brought.flatMap fun (_, infos) => infos.map (·.name)
  discard <| (do audit checked `_ethotype.predicate; types.forM (audit checked)).run {}
  if let some idle := idle? body (brought.map (·.1)) then
    throw <| IO.userError s!"The rule brings the type {idle}, and it does not use it"
  match table (brought.map (·.1)) body with
  | .ok only => unless only.toList == rows do throw <| IO.userError "This is not the one table of this rule"
  | .error reason => throw <| IO.userError s!"A rule cannot have this table: {reason}"
  let base := lean.getD model
  let opens := opens base terms
  if lean.isSome then
    if let some name := opens.head? then
      throw <| IO.userError <| s!"The rule uses {name}, a name of Lean itself for the bytes of code. Its model has " ++
        "parts, so only names of the model read code. The rule can compare code and hand it to a name of its model"
  return { term := body, inputs, env, brought, opens, hands := Thunk.mk fun _ => hands base model terms }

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
    the checker accepts no other declaration under such a name, see `Ethotype.Checker.Model.load`. So the type is there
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
  let "ethotype-proof-v1" :: claim :: named :: size :: hash :: library :: index :: refs := header.splitOn " " | throw wrong
  -- As for a premise, the program compares this CID with the rule that it hands on.
  unless named.utf8ByteSize == 59 do throw wrong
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

end Ethotype.Checker
