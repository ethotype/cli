import EthotypeExport
import EthotypePack
import Predicate
import EthotypeNames
import EthotypeModel
import EthotypeText
import Lean.Meta.AppBuilder

/- Offline producer. An author states a rule in a file and proves theorems about it in others. This reads both, and
   writes the tables of the rules and of the proofs.

   Nothing here is trusted. What it reads in a statement is a suggestion for a proof table. The checker writes the
   statement itself, from the rule, the contract and the first line of the table, and sees nothing of the author's
   modules. A mistake here gives a table that it refuses. -/
open Lean Meta Ethotype.Checker.Producer
namespace Ethotype.Checker.Stated

/- Names for a rule -/

/-- What the names of a rule are taken from. -/
private structure Origin where
  env : Environment
  base : Environment
  shapes : Shapes
  /-- Whether a definition or a type of the author can be shown under this name. -/
  free : Name → Bool
  /-- What a constant begins with. No variable can have such a name. -/
  firsts : NameSet

private structure Names where
  ids : Std.HashMap Export.Exact Nat := {}
  rows : Array String := #[]
  encoded : Std.HashMap String Nat := {}
  /-- The rows of definitions, and the types that have a row or are getting one. -/
  definitions : NameMap Nat := {}
  types : NameSet := {}

private abbrev Naming := ReaderT Origin <| StateT Names IO

private def put (row : String) : Naming Nat := do
  if let some i := (← get).encoded[row]? then return i
  modifyGet fun s => (s.rows.size, { s with rows := s.rows.push row, encoded := s.encoded.insert row s.rows.size })

/-- The name of a definition or a type, or `-` if it has none that can be shown. -/
private def Origin.whole (origin : Origin) (n : Name) : String :=
  let n := privateToUserName n
  let text := n.toString false
  if Names.whole? text == some n && origin.free n then text else "-"

mutual

/-- The row of a term of the author. A definition with a name is a row of its own, and one without a name is written
    out. For the rest see `Ethotype.Checker.Producer.canon`, which writes the term for the rule. -/
private partial def spell (e : Expr) : Naming Nat := do
  if let some i := (← get).ids[(⟨e⟩ : Export.Exact)]? then return i
  let origin ← read
  let bound := fun (n : Name) =>
    if (Names.single? (n.toString false)).isSome && !origin.firsts.contains n then n.toString false else "-"
  let shape := fun (n : Name) => return (← typed n).getD n
  let i ← match e with
    | .app (.app (.const ``autoParam _) x) _ | .app (.app (.const ``optParam _) x) _ => spell x
    | .app f x => put s!"a {← spell f} {← spell x}"
    | .lam n t b _ => put s!"l {bound n} {← spell t} {← spell b}"
    | .forallE n t b _ => put s!"p {bound n} {← spell t} {← spell b}"
    | .letE n t v b _ => put s!"d {bound n} {← spell t} {← spell v} {← spell b}"
    | .bvar i => put s!"b {i}"
    | .lit (.natVal n) => put s!"n {n}"
    | .sort u => put s!"s {u.toNat.getD 0}"
    | .mdata _ x => spell x
    | .proj n i x => put s!"j {(← shape n).toString false} {i} {← spell x}"
    | .const n us => constant n us
    | _ => throw <| IO.userError s!"unsupported term {e}"
  modify fun s => { s with ids := s.ids.insert ⟨e⟩ i }
  return i

private partial def constant (n : Name) (us : List Level) : Naming Nat := do
  let origin ← read
  if let some i := (← get).definitions.find? n then return i
  if !origin.base.contains n && (origin.shapes.shaped.find? n).isNone then
    if let some value := (origin.env.find? n).bind (·.value? (allowOpaque := true)) then
      let name := origin.whole n
      if !us.isEmpty || name == "-" then
        return ← spell (value.instantiateLevelParams ((origin.env.find? n).map (·.levelParams) |>.getD []) us)
      let i ← put s!"e {name} {← spell value}"
      modify fun s => { s with definitions := s.definitions.insert n i }
      return i
  put <| " ".intercalate (s!"c {((← typed n).getD n).toString false}" :: us.map fun u => toString (u.toNat.getD 0))

/-- The name of the shape, if this is a type of the rule or a part of one. Its row `t` is there after that. -/
private partial def typed (n : Name) : Naming (Option Name) := do
  let origin ← read
  let some shape := origin.shapes.shaped.find? n | return none
  let some family := shapeType? shape | return none
  let some at' := origin.shapes.brought.findIdx? fun row => row.types.any (·.name == family) | return none
  let (some types, some authors) := (origin.shapes.brought[at']?, origin.shapes.authors[at']?) | return none
  let first := (types.types.head?.map (·.name)).getD family
  if (← get).types.contains first then return some shape
  modify fun s => { s with types := s.types.insert first }
  let type := fun (n : Name) => ((origin.env.find? n).map (·.type)).getD (mkSort .zero)
  let mut fields := []
  for shape in types.types, author in authors do
    let name := origin.whole author
    let mut own := [name, ((shape.name.toString false).drop "Rule.t".length).toString, toString (← spell (type author))]
    let ctors := match origin.env.find? author with
      | some (.inductInfo info) => info.ctors
      | _ => []
    for ctor in ctors do
      let last := (ctor.replacePrefix author .anonymous).toString false
      own := own ++ [if name != "-" && (Names.single? last).isSome then last else "-", toString (← spell (type ctor))]
    fields := fields ++ [" ".intercalate own]
  discard <| put s!"t {types.params} {" / ".intercalate fields}"
  return some shape

end

/-- The block of names for a rule. None if there is nothing in it that would make the rule easier to read: no definition, no
    type, and no variable but the contract under its usual name. -/
private def names (env base : Environment) (shapes : Shapes) (value : Expr) : IO (Option (Array String)) := do
  let ours := (← imported.get).getD base
  -- See `Ethotype.Checker.Names.declare`, which refuses the same.
  let value? := fun (n : Name) => match env.find? n with
    | some info => !(info.type matches .forallE .. | .sort _)
    | none => false
  let rec within : Name → Bool
    | .str p _ | .num p _ => value? p || within p
    | .anonymous => false
  let free := fun (n : Name) => !base.contains n && !ours.contains n && !within n
  let firsts := env.constants.fold (init := ({} : NameSet)) fun all n _ => all.insert (privateToUserName n).getRoot
  let (_, state) ← ((spell value).run { env, base, shapes, free, firsts }).run {}
  let plain := state.rows.toList.zipIdx.all fun (row, i) => match row.splitOn " " with
    | ["e", _, _] => false
    | "t" :: _ :: name :: _ => name == "-"
    | ["l", name, _, _] => name == "-" || name == "code" && i + 1 == state.rows.size
    | ["p", name, _, _] | ["d", name, _, _, _] => name == "-"
    | _ => true
  return if plain then none else some state.rows

/- Rules -/

/-- Write the table of the definition `name` in a compiled module. The module rests on the text of the model, so
    the table is the same whatever else the project of its author has. Prints MODEL if the rule needs its model.

    Its names go into a file of their own, if there is anything to name. They are no part of the table. -/
def rule (source : Model.Source) (module name : Name) (header path named : String) : IO Unit := do
  -- A library belongs to a proof. A rule uses its model and nothing else.
  unless source.libraries.isEmpty do throw <| IO.userError "A rule is written without a library"
  let inputs ← Inputs.read header
  let env ← Export.project [module]
  let plain ← Export.base
  let base := Environment.ofKernelEnv (← source.stack plain.toKernelEnv env.toKernelEnv (fun _ _ => id) (Export.project [·])).top
  let some (.defnInfo info) := env.find? name | throw <| IO.userError s!"expected def {name}"
  unless info.levelParams.isEmpty && (Kernel.isDefEq env {} info.type inputs.rule).toOption == some true do
    throw <| IO.userError <| "rule arguments must match the declared inputs: a ByteArray for the contract and for each " ++
      "code:SLOT, then a Nat for each other input, returning Prop"
  -- A rule with a structure or an inductive type of its own brings that type. Its table declares it before the
  -- term, under the name of its shape. What the author called the types, their constructors and their fields is no
  -- part of the rule.
  let (shapes, body) ← closed base env name
  let mut kernel := base.toKernelEnv
  for types in shapes.brought do
    match bring kernel types with
    | .ok (next, _) => kernel := next
    | .error reason => throw <| IO.userError s!"The checker would refuse a type of this rule: {reason}"
  let rows ← IO.ofExcept <| (table shapes.brought body).mapError IO.userError
  -- A rule that needs nothing from the author's model is a rule on the empty one.
  let terms := body :: shapes.brought.toList.flatMap fun row =>
    row.types.flatMap fun type => type.type :: type.ctors.map (·.type)
  let foreign := fun (e : Expr) => (reference? e).any fun n => (shapeType? n).isNone && !plain.contains n
  let modelled := terms.any fun e => (e.find? foreign).isSome
  -- On a model with parts a rule is in the sealed box, and the checker refuses any other, see `readRule`.
  if modelled then
    let some (nodes, _) := decode rows.toList | throw <| IO.userError "The checker would not read the table of this rule"
    let found := opens plain.toKernelEnv nodes
    unless found.isEmpty do
      let these := " and ".intercalate (found.map toString)
      throw <| IO.userError <| s!"The rule uses {these} of Lean itself for the bytes of code. It also uses its model, " ++
        "and then only names of the model read code. The rule can compare code with = and hand it to a name of its " ++
        "model. Move what reads the bytes into a definition of the model"
  IO.FS.writeFile path ("\n".intercalate (header :: rows.toList) ++ "\n")
  if let some rows ← names env base shapes info.value then
    IO.FS.writeFile named ("\n".intercalate ("ethotype-names-v1" :: rows.toList) ++ "\n")
  if modelled then IO.println "MODEL"

/-- The same term with one name for all bound variables. A table has no names for them. -/
private def nameless : Expr → Expr
  | .lam _ t b i => .lam `x (nameless t) (nameless b) i
  | .forallE _ t b i => .forallE `x (nameless t) (nameless b) i
  | .letE _ t v b i => .letE `x (nameless t) (nameless v) (nameless b) i
  | .app f a => .app (nameless f) (nameless a)
  | .mdata _ e => nameless e
  | .proj n i e => .proj n i (nameless e)
  | e => e

/-- A closed term of the author without notation, for a message. With `full` it has the arguments that Lean fills in. -/
private def spelledOut (env : Environment) (e : Expr) (full := false) : IO String := do
  let opts := ({} : Options).setBool `pp.notation false |>.setBool `pp.funBinderTypes true |>.setBool `pp.fullNames true
    |>.set `pp.maxSteps 100000 |>.setBool `pp.explicit full
  let show_ : CoreM Format := (ppExpr e).run'
  let (text, _) ← (withOptions (fun _ => opts) show_).toIO { fileName := "", fileMap := default } { env }
  return text.pretty 90

/-- A rule was read on the text of its model, and the author reads the same file with the modules of the project. Let the
    kernel compare the two. They can differ: an instance or a notation of the project can give a symbol another meaning
    than it has on the text. -/
def agrees (source : Model.Source) (module name : Name) (path : String) : IO Unit := do
  let env ← Export.project [module] true
  let some (.defnInfo info) := env.find? name | throw <| IO.userError s!"expected def {name}"
  let (_, rows) ← readTable path
  let some (terms, brought) := decode rows | throw <| IO.userError "invalid rule table"
  let own := fun loaded found => renamed (ownTypes env loaded (brought ++ found)).1
  let checker ← source.stack (← Export.base).toKernelEnv env.toKernelEnv own (Export.project [·])
  let term := terms.back?.getD (mkSort .zero)
  let (shapes, authors) := ownTypes env checker.top brought
  -- Both with the types of the rule under the names of their shapes. Two types of the author can have one shape.
  let body := respelled env shapes (mkConst name)
  let goal := mkApp3 (mkConst `Eq [.succ .zero]) info.type body term
  let proof := mkApp2 (mkConst `Eq.refl [.succ .zero]) info.type body
  let decl := Declaration.thmDecl { name := `_ethotype.same, levelParams := [], type := goal, value := proof }
  let same : Option Bool ← alone fun _ => do
    let mut kernel := env.toKernelEnv
    for types in brought do if let .ok (next, _) := bring kernel types then kernel := next
    match kernel.addDeclCore Limits.steps.toUSize Limits.depth.toUSize decl none with
    | .ok _ => return none
    | .error e => return some (unfinished? e).isSome
  let some undecided := same | return
  let reason := if undecided then "The kernel could not decide in time whether the two are the same"
    else "The two are not the same"
  let term := renamed authors term
  -- What differs can be an argument that Lean fills in, and only then those are worth their room.
  let full := (← spelledOut env (nameless info.value)) == (← spelledOut env (nameless term))
  let (own, published) := (← spelledOut env info.value full, ← spelledOut env term full)
  throw <| IO.userError <| s!"{name} means one thing with the modules of your project and another one on the text of the " ++
    s!"model, which is all that a wallet has. {reason}. Your project reads it as\n\n{own}\n\n" ++
    s!"and the published rule would be\n\n{published}\n\nWrite the part that differs without notation, and " ++
    "name the definitions that you mean"

/-- Why a file is no rule on the text of its model although Lean accepts it in the project of its author: what the text
    lacks, with the module that has it. If it lacks nothing that the rule names, the file uses something that no text
    has, and the rule is shown without that. -/
def missing (source : Model.Source) (module name : Name) : IO Unit := do
  let env ← Export.project [module] true
  let checker ← source.stack (← Export.base).toKernelEnv env.toKernelEnv (fun _ _ => id) (Export.project [·])
  let some (.defnInfo info) := env.find? name | throw <| IO.userError s!"expected def {name}"
  let here := fun n => origin env n == some module
  let mut (seen, todo, absent) := (({} : NameSet), [name], (#[] : Array Name))
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if here n then
      todo := ((env.find? n).map (·.getUsedConstantsAsSet.toList)).getD [] ++ todo
    else if (checker.top.find? n).isNone then absent := absent.push n
  if absent.isEmpty then
    IO.println <| "The model has every definition that this rule needs. So the file uses something that only Lean modules " ++
      "have, like notation, a macro or an attribute. A published model has definitions and types and nothing else. " ++
      s!"Without any notation, your project reads the rule as\n\n{← spelledOut env info.value}"
  else
    let named := absent.toList.map fun n => s!"  {n} from {(origin env n).getD .anonymous}"
    IO.println <| "The model in ethotype.toml lacks what this rule uses:\n" ++ "\n".intercalate named ++
      "\nAdd these modules to the list there"

/- Statements -/

/-- A rule of the project as a theorem can name it. -/
structure Known where
  name : Name
  inputs : Inputs
  term : Expr
  brought : Array Brought
  /-- Whether the rule is on the model without parts, although the project has another model. -/
  plain : Bool

/-- What a theorem says about a rule. -/
structure Found where
  theorem_ : Name
  rule : Nat
  claim : Claim
  /-- The contract as the theorem names it. -/
  code : Expr
  evaluator : Option Expr
  /-- For each premise its rule, and the contracts that it is about. -/
  premises : List (Nat × List Nat)
  /-- The theorem with its arguments in the order of a proof: codes, premises, values. -/
  proof : Expr

/-- What this theorem says about one of the rules. None if it is about none of them. The contract, the direction, the
    condition on the values and the premises are all in its statement:

      theorem … : Rule Token.code                                          the rule holds
      theorem … : ¬ Rule Token.code                                        it does not
      theorem … (x : Nat) : Rule Token.code x ↔ x < 5                      it holds for exactly these values
      theorem … (x : Nat) (h : x = 5) : Rule Token.code x                  it holds for these, and nothing about others
      theorem … (c : ByteArray) (h : Other c) : Rule Token.code c          it holds if Other holds for the code c -/
private def reading (rules : Array Known) (info : ConstantInfo) : MetaM (Option Found) := do
  let about := fun (e : Expr) => e.getAppFn.constName?.bind fun n => rules.findIdx? (·.name == n)
  forallTelescope info.type fun xs body => do
    let sides := match body.iff?, body.not? with
      | some (a, b), _ => [a, b]
      | _, some a => [a]
      | _, _ => [body]
    let some said := sides.find? (about · |>.isSome) | return none
    let some index := about said | return none
    let some rule := rules[index]? | return none
    let refuse := fun {α : Type} (reason : String) => (throwError "{reason}" : MetaM α)
    unless info.levelParams.isEmpty do refuse "it has universe parameters"
    let mut (codes, values, premises, tests) := ((#[] : Array Expr), (#[] : Array Expr), (#[] : Array Expr), (#[] : Array Expr))
    for x in xs do
      let type ← inferType x
      if type.isConstOf ``ByteArray then codes := codes.push x
      else if type.isConstOf ``Nat then values := values.push x
      else if (about type).isSome then premises := premises.push x
      else if ← isProp type then tests := tests.push x
      else refuse s!"its argument {← x.fvarId!.getUserName} is neither a code, a number nor a condition"
    let code :: args := said.getAppArgs.toList | refuse "it names no contract"
    if code.hasFVar then refuse "it is not about one contract"
    let (others, numbers) := args.splitAt rule.inputs.codes
    let free := fun (args : List Expr) (known : Array Expr) =>
      args.length == known.size && args.all known.contains && args.eraseDups.length == args.length
    unless others.length == rule.inputs.codes && numbers.length == rule.inputs.scalars && free others codes && free numbers values do
      refuse <| "it must speak about every code and every number that the rule takes as an input, each as an argument of the " ++
        "theorem. For one number only, add a condition such as (h : x = 5)"
    -- What stands beside the rule, as a condition on the numbers.
    let (claim, test) ← match body.iff?, body.not?, tests.toList with
      | some (a, b), _, [] => pure (Claim.iff, some (if a == said then b else a))
      | none, some _, [] => pure (.fail, none)
      | none, none, [] => pure (.pass, none)
      | none, none, [test] => pure (.if, some (← inferType test))
      | none, none, _ => refuse "it has several conditions. Join them with ∧"
      | _, _, _ => refuse "it has a condition, so it can only say that the rule holds"
    if numbers.isEmpty && test.isSome then refuse "the rule takes no number, so nothing can decide a condition"
    if let some test := test then
      if test.hasAnyFVar fun id => !numbers.any (·.fvarId? == some id) then refuse "its condition is about more than the numbers"
    let proof := mkAppN (mkConst info.name) xs
    -- The rule can stand on either side, and in the statement of a proof it is on the left one.
    let proof := match body.iff? with
      | some (a, b) => if a == said then proof else mkApp3 (mkConst ``Iff.symm) a b proof
      | none => proof
    let bool := fun (value : Bool) => mkConst (if value then ``Bool.true else ``Bool.false)
    -- A proof table has a function that computes the condition, and shows the rule for the numbers for which it is true.
    let (claim, evaluator, proof) ← match test with
      | none => if numbers.isEmpty then pure (claim, none, proof) else
          -- Without a condition the answer is the same for all numbers.
          let holds := claim == .pass
          let same ← mkEq (bool holds) (bool true)
          let decided ← if holds then mkAppM ``iff_of_true #[proof, ← mkEqRefl (bool true)] else
            withLocalDeclD `h same fun h => do
              let never ← mkLambdaFVars #[h] (← mkNoConfusion (mkConst ``False) h)
              mkAppM ``iff_of_false #[proof, never]
          pure (Claim.iff, some (bool holds), decided)
      | some test =>
        match test.eq? with
        | some (_, value, right) =>
          if right.isConstOf ``Bool.true then
            let proof ← if claim == .if then mkLambdaFVars tests proof else pure proof
            pure (claim, some value, proof)
          else decided claim test tests proof
        | none => decided claim test tests proof
    -- A function of these numbers alone stands for itself, without a further one around it.
    let evaluator ← evaluator.mapM fun value => mkLambdaFVars numbers.toArray value (etaReduce := true)
    let named ← premises.toList.mapM fun premise => do
      let type ← inferType premise
      let places := type.getAppArgs.toList.map fun arg => if arg == code then some 0 else (others.idxOf? arg).map (· + 1)
      let some places := places.mapM id | refuse "a premise is about a contract that the rule is not about"
      return ((about type).getD 0, places)
    let proof ← mkLambdaFVars (others.toArray ++ premises ++ numbers.toArray) proof (etaReduce := true)
    return some { theorem_ := info.name, rule := index, claim, code, evaluator, premises := named, proof }
where
  /-- A condition that Lean can decide, as the function that decides it. -/
  decided (claim : Claim) (test : Expr) (tests : Array Expr) (proof : Expr) : MetaM (Claim × Option Expr × Expr) := do
    let value ← try mkDecide test catch _ =>
      throwError "Lean cannot decide its condition on the numbers. State it with a function that returns a Bool, as f x = true"
    let bridge ← mkAppOptM ``decide_eq_true_iff #[some test, some value.appArg!]
    if claim == .iff then
      return (claim, some value, ← mkAppM ``Iff.trans #[proof, ← mkAppM ``Iff.symm #[bridge]])
    withLocalDeclD `h (← mkEq value (mkConst ``Bool.true)) fun h => do
      let holds ← mkAppM ``Iff.mp #[bridge, h]
      return (claim, some value, ← mkLambdaFVars #[h] ((← mkLambdaFVars tests proof).beta #[holds]))

/-- The first axiom that this rests on and that no proof may use. What `below` has is good. -/
private partial def assumed (env : Environment) (below : Kernel.Environment) (names : List Name) : Option Name := Id.run do
  let mut (seen, todo) := (({} : NameSet), names)
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    if info matches .axiomInfo _ then
      if ![``propext, ``Classical.choice, ``Quot.sound].contains n then return some n
    else if (below.find? n).isNone then todo := info.getUsedConstantsAsSet.toList ++ todo
  return none

/- Proofs -/

private def field (j : Json) (key : String) : IO Json := IO.ofExcept <| (j.getObjVal? key).mapError IO.userError
private def text (j : Json) (key : String) : IO String := do IO.ofExcept <| (← field j key).getStr?.mapError IO.userError
private def items (j : Json) (key : String) : IO (List Json) := do
  return (← IO.ofExcept <| (← field j key).getArr?.mapError IO.userError).toList

/-- A proof for the table that Ethotype publishes. The program writes its first line, which has CIDs. -/
private def written (module : Name) (found : Found) (level : Nat) (index : Option Nat) (rows : Array String) : Json := Json.mkObj [
  ("rule", found.rule), ("module", module.toString false), ("theorem", found.theorem_.toString false), ("claim", found.claim.name), ("level", level),
  ("evaluator", (index.map toJson).getD Json.null),
  ("premises", toJson (found.premises.map fun (rule, places) => (rule, places))),
  ("rows", "\n".intercalate rows.toList ++ "\n")]

/-- Read the theorems of one contract, and write a proof table for each. `path` has what to read:

      code      the file of the contract
      rules     each with name, table and plain
      wanted    the modules with proofs, each with the name of a theorem or null
      library   where to write a library for these proofs, or null

    With a library, everything that the proofs need above the layers below goes there, and a table names the theorem.
    Without one, a table spells everything out. -/
def proofs (source : Model.Source) (path out : String) : IO Unit := do
  let spec ← IO.ofExcept <| (Json.parse (← IO.FS.readFile path)).mapError IO.userError
  let wanted ← (← items spec "wanted").mapM fun j => do
    return ((← text j "module").toName, (← field j "theorem").getStr?.toOption.map (·.toName))
  let modules := (wanted.map (·.1)).eraseDups
  let env ← Export.project modules true
  let base ← Export.base
  let read ← (← items spec "rules").mapM fun j => do
    let (header, rows) ← readTable (← text j "table")
    let some (terms, brought) := decode rows | throw <| IO.userError "invalid rule table"
    let plain := (← field j "plain").getBool?.toOption.getD false
    return { name := (← text j "name").toName, inputs := ← Inputs.read header, term := terms.back?.getD (mkSort .zero), brought, plain : Known }
  let rules := read.toArray
  let brought := rules.foldl (fun all rule => all ++ rule.brought) #[]
  let own := fun loaded found => renamed (ownTypes env loaded (brought ++ found)).1
  let below ← source.stack base.toKernelEnv env.toKernelEnv own (Export.project [·])
  let contract := contractTerm (← readContract (← text spec "code"))
  let mut problems : Array String := #[]
  let mut good : Array Found := #[]
  for (module, only) in wanted do
    let some i := env.getModuleIdx? module | throw <| IO.userError s!"missing module {module}"
    let mut here : Array Found := #[]
    let mut reasons : Array String := #[]
    for info in env.header.moduleData[i]!.constants do
      unless info matches .thmInfo _ && !isPrivateName info.name && (declRangeExt.find? env info.name).isSome do continue
      if only.any (· != info.name) then continue
      let run : CoreM (Except MessageData (Option Found)) :=
        (tryCatchRuntimeEx (Except.ok <$> reading rules info) fun e => return .error e.toMessageData).run'
      let (result, _) ← run.toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }
      match result with
      | .ok (some found) => here := here.push found
      | .ok none => pure ()
      | .error reason => reasons := reasons.push s!"{info.name} is no proof that a wallet can use: {← reason.toString}"
    if let some name := only then
      if here.isEmpty && reasons.isEmpty then
        reasons := #[if (env.find? name).isNone then s!"{module} has no theorem {name}"
          else s!"{name} says nothing about a rule in ethotype.toml"]
    else if here.isEmpty && reasons.isEmpty then
      reasons := #[s!"{module} has no theorem about a rule in ethotype.toml. State one, like theorem mine : {
        (rules[0]?.map (·.name)).getD `Rule} Token.code"]
    -- What cannot be a proof can be a step to one, if there is one.
    if here.isEmpty then problems := problems ++ reasons
    for found in here do
      let twins := here.filter (·.rule == found.rule)
      if twins.size > 1 then
        if twins[0]?.any (·.theorem_ == found.theorem_) then
          problems := problems.push <| s!"{module} has several theorems about {(rules[found.rule]?.map (·.name)).getD `Rule}: " ++
            s!"{", ".intercalate (twins.toList.map (·.theorem_.toString))}. Name the one to publish"
      else good := good.push found
  -- The checker's own statement, about the rule as its definition has it. The kernel says whether the theorem proves it.
  let mut proved : Array Found := #[]
  for found in good do
    let some rule := rules[found.rule]? | continue
    if let some axiom_ := assumed env below.top [found.theorem_] then
      problems := problems.push <| s!"{found.theorem_} " ++ if axiom_ == ``sorryAx then "is not finished: it rests on sorry"
        else s!"rests on the axiom {axiom_}, which no wallet accepts"
      continue
    let premises := found.premises.filterMap fun (i, contracts) =>
      rules[i]?.map fun rule => { rule := mkConst rule.name, contracts : Premise }
    let goal := withTest (← statement found.claim (mkConst rule.name) contract rule.inputs premises) found.evaluator
    let same := fun (type value : Expr) => alone fun _ => return (env.toKernelEnv.addDeclCore 0 Limits.depth.toUSize
      (.thmDecl { name := `_ethotype.stated, levelParams := [], type, value }) none).toOption.isSome
    if ← same goal found.proof then proved := proved.push found else
      let codes := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst ``ByteArray) found.code contract
      problems := problems.push <| if ← same codes (mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst ``ByteArray) contract) then
          s!"{found.theorem_} does not prove the rule {rule.name} as it is published"
        else s!"{found.theorem_} is about other bytes than the file of this contract"
  let moduleOf := fun (found : Found) =>
    ((env.getModuleIdxFor? found.theorem_).bind (env.header.moduleNames[·]?)).getD .anonymous
  let mut lib := below.top
  let mut library := false
  let missing := fun (found : Found) (known : Kernel.Environment) =>
    ((found.proof.getUsedConstants ++ (found.evaluator.map (·.getUsedConstants)).getD #[]).filter fun n => (known.find? n).isNone)
  if let .ok path := (← field spec "library").getStr? then
    let mut roots : NameSet := {}
    for found in proved do
      if (rules[found.rule]?).any (!·.plain) then roots := (missing found below.top).foldl (·.insert ·) roots
    unless roots.isEmpty do
      let done ← Export.write env base below.top (brought ++ below.shapes) "library" path roots.toList
      library := !done.isEmpty
      -- What the library declares, for the tables. The checker reads its text.
      for n in done do
        if (lib.find? n).isNone then
          if let some info := env.find? n then lib := (private% Lean.Kernel.Environment.add) lib info
  let mut tables : Array Json := #[]
  for found in proved do
    let some rule := rules[found.rule]? | continue
    let types := rule.brought ++ found.premises.foldl (fun all (i, _) => all ++ ((rules[i]?.map (·.brought)).getD #[])) #[]
    let known := types.foldl (init := ({} : NameSet)) fun known row => row.types.foldl (init := known) fun known type =>
      (type.name :: (type.name ++ `rec) :: type.ctors.map (·.name)).foldl (·.insert ·) known
    let checker := Environment.ofKernelEnv (if rule.plain then base.toKernelEnv else lib)
    let start := { shaped := (ownTypes env checker.toKernelEnv (brought ++ below.shapes)).1, known }
    let write : Pack (Option Nat) := do
      let index ← found.evaluator.mapM (pack checker env contract)
      let last ← pack checker env contract found.proof
      -- The last row is the proof, also if the evaluator has that term in it.
      modify fun t => if last + 1 == t.rows.size then t else { t with rows := t.rows.push t.rows[last]! }
      return index
    let table ← (write.run start).toBaseIO
    match table with
    | .error reason => problems := problems.push s!"{found.theorem_} cannot be a proof table: {reason}"
    | .ok (index, state) =>
      -- The lowest layer that has everything which the table names.
      let names := state.rows.toList.filterMap fun row => match row.splitOn " " with
        | "c" :: n :: _ | "j" :: n :: _ => some n.toName
        | _ => none
      let own := names.filter fun n => !known.contains n
      let level := if rule.plain then 0 else
        ((List.range below.levels.size).find? fun i => own.all fun n => (below.levels[i]?.bind (·.find? n)).isSome).getD below.levels.size
      -- The model is no library.
      let models := if source.model.isSome then 1 else 0
      tables := tables.push (written (moduleOf found) found (level - models) index state.rows)
  IO.FS.writeFile out <| (Json.mkObj [("library", library), ("proofs", Json.arr tables), ("problems", toJson problems)]).compress

/- Steps -/

/-- What the kernel spends on a rule, on a statement, on its proof and on a row of values, against the limits of a check.
    `RULE HEX DIGEST PROOF PREMISE… / VALUES`. The check has passed before, so nothing is refused here. -/
def count (source : Model.Source) (rule hex digest proof : String) (rest : List String) : IO Unit := do
  let base ← Export.base
  let below ← source.stack base.toKernelEnv base.toKernelEnv (fun _ _ => id) (Export.project [·])
  let model := (below.levels[if source.model.isSome then 1 else 0]?).getD below.top
  let lean := source.model.map fun _ => base.toKernelEnv
  let steps := fun (env : Kernel.Environment) (decl : Declaration) => alone fun _ => do
    match env.addDeclCore (2 ^ 40) Limits.depth.toUSize decl none with
    | .ok next => return (next, Model.spent next)
    | .error _ => throw <| IO.userError "the kernel does not accept this again"
  let define := fun name type value => Declaration.defnDecl
    { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  let code ← readContract hex
  let contract := contractTerm code
  let read ← readRule lean model rule
  let table ← readProof proof read.inputs code digest contract
  let named := rest.takeWhile (· != "/")
  let premises ← (named.zip table.premises).mapM fun (path, contracts) => do
    return { rule := (← readRule lean model path).term, contracts : Premise }
  let types ← meet model read
  let (_, ruled) ← steps types (define `_ethotype.rule read.inputs.rule read.term)
  let goal := withTest (← statement table.claim read.term contract read.inputs premises) table.evaluator
  let env ← meet below.top read
  let (_, stated) ← steps env (define `_ethotype.goal (mkSort .zero) goal)
  let (_, proved) ← steps env (.thmDecl { name := `_ethotype.proof, levelParams := [], type := goal, value := table.term })
  let row ← match table.evaluator, (rest.dropWhile (· != "/")).drop 1 with
    | some f, value :: values => do
      let test := mkAppN f ((value :: values).toArray.map fun v => mkRawNatLit v.toNat!)
      let result ← ofExcept (Kernel.whnf (Environment.ofKernelEnv env) {} test |>.mapError fun _ => IO.userError "no answer")
      let type := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) test result
      let value := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) result
      pure (toString (← steps env (.thmDecl { name := `_ethotype.row, levelParams := [], type, value })).2)
    | _, _ => pure "-"
  IO.println s!"STEPS {ruled} {stated} {proved} {row}"

/-- What the kernel spends on each layer, with a hundred times the budget of a check. For an author whose text takes
    more than a check has. -/
def cost (source : Model.Source) : IO Unit := do
  let mut env := (← Export.base).toKernelEnv
  let mut (steps, libraries) := (#[], 0)
  for layer in source.model.toList ++ source.libraries do
    let place := Model.Place.next layer.cid.isSome libraries
    if layer.cid.isSome then libraries := libraries + 1
    if let some { name, out := none } := layer.module then
      env := (← Export.project [name]).toKernelEnv
      steps := steps.push "-"
    else
      let loaded ← Model.load env layer.path place (100 * place.steps)
      env := loaded.env
      steps := steps.push (toString loaded.steps)
  IO.println s!"LAYERS {" ".intercalate steps.toList}"

end Ethotype.Checker.Stated

namespace Ethotype.Checker.Author

/-- The program for the files of an author. After the layers, one of

      text BELOW NAME KIND OUT TEXT…         a module with these texts, on the module BELOW or, for -, on Lean's own.
                                             The layers are those that BELOW was written from
      model … and library …                  see `Ethotype.Checker.Export.main`
      rule MODULE NAME HEADER OUT NAMES      the table of a rule, and its names
      agrees MODULE NAME TABLE               whether the project reads that rule alike
      missing MODULE NAME                    why there is no such table
      proofs SPEC OUT                        proof tables from theorems
      cost                                   the steps of the layers themselves
      count RULE HEX DIGEST PROOF PREMISE… / VALUE…  -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  -- The modules of a project can add attributes and tactics to Lean, and an import runs what registers them.
  enableInitializersExecution
  let (source, rest) ← Model.Source.take args
  match rest with
  | "text" :: below :: name :: kind :: out :: texts =>
    Text.write source (if below == "-" then none else some below.toName) name.toName (kind == "library") texts out
  | "model" :: _ | "library" :: _ | "--for" :: _ => Export.main args
  | ["rule", module, name, header, out, names] => Stated.rule source module.toName name.toName header out names
  | ["agrees", module, name, path] => Stated.agrees source module.toName name.toName path
  | ["missing", module, name] => Stated.missing source module.toName name.toName
  | ["proofs", spec, out] => Stated.proofs source spec out
  | ["cost"] => Stated.cost source
  | "count" :: rule :: hex :: digest :: proof :: rest => Stated.count source rule hex digest proof rest
  | _ => throw <| IO.userError "expected something to do"

end Ethotype.Checker.Author
