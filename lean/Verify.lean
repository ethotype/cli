import Predicate
import PccModel
import PccPrepare
import Lean.PrettyPrinter

/- The checker. It gets a folder with rules, contracts and proofs, which the program has compared with their CIDs, and
   the layers that they rest on. For all proofs together it works in this order:

     1. load the model, and read every rule on it
     2. fix the statement of every proof on the model
     3. load the libraries
     4. check every proof against its statement, on the libraries that it names
     5. put the proofs together, each one with those of its premises
     6. evaluate each row of values

   Everything that fails before the last step is an error, which the program calls UNKNOWN. -/
open Lean
namespace PCC

-- Lean imports the modules of the checker once, before it runs `main`. They have the base of every model in them,
-- so `main` keeps that import and reads no module again.
initialize imported : IO.Ref (Option Environment) ← IO.mkRef none

elab "keepImports%" : term => do
  imported.set (← getEnv).importEnv?
  return mkConst ``Unit.unit

/- Proofs -/

/-- A proof with everything that its statement is made of. -/
private structure Task where
  rule : Rule
  contract : Expr
  proof : Proof
  premises : List Rule

/-- The rules that the statement names. -/
private def Task.rules (task : Task) : List Rule := task.rule :: task.premises

private def Task.statement (task : Task) : IO Expr := do
  unless task.premises.length == task.proof.premises.length do throw <| IO.userError "wrong number of premises"
  let premises ← (task.premises.zip task.proof.premises).mapM fun (rule, contracts) => do
    -- A premise is used as a fact, so its rule says something without any number.
    unless rule.inputs.scalars == 0 do throw <| IO.userError "premises cannot have scalar inputs"
    unless contracts.length == 1 + rule.inputs.codes do throw <| IO.userError "premise code count mismatch"
    return { rule := rule.term, contracts : Premise }
  PCC.statement task.proof.claim task.rule.term task.contract task.rule.inputs premises

/-- The name of the i-th proof, once the kernel has checked it. A table cannot use it, see `settle`. -/
private def proved (i : Nat) : Name := .num `_pcc.proof i

/-- Steps 2 to 4: let the kernel check all proofs, each one against its statement and none with the help of another
    one. Returns the environment that has them.

    There is one environment for all of them, with all libraries and with the types of all rules. It can have more
    than a proof may use, so the names in its table are compared first with what the proof has by itself: the
    model, the library that it names with those below, and the types of its rule and its premises. So a proof
    means the same here and alone. -/
private def settle (ours : Kernel.Environment) (model : Model.Stack) (libraries : List Model.Layer) (tasks : List Task) :
    IO Kernel.Environment := do
  let rules := tasks.flatMap Task.rules
  let typed ← rules.foldlM meet model.env
  let statements ← tasks.mapM Task.statement
  for task in tasks, statement in statements do fix typed task.rule.inputs statement
  -- Only now a library is read.
  if let some last := libraries.getLast? then
    unless tasks.any (·.proof.library == last.cid) do
      throw <| IO.userError s!"No proof names the {last.title}, so none may use it"
  let mut stack := model
  let mut levels := [((none : Option String), model.env)]
  for library in libraries do
    stack ← stack.add ours library
    levels := (library.cid, stack.env) :: levels
  let mut env ← rules.foldlM meet stack.env
  let mut seen : NameSet := {}
  for task in tasks, statement in statements, i in [0:tasks.length] do
    let proof := task.proof
    let some own := levels.lookup proof.library
      | throw <| IO.userError s!"The proof names the library {proof.library.getD "-"}, which this check does not have"
    let types := task.rules.flatMap Rule.types
    for n in proof.names do
      unless (own.find? n).isSome || (shapeType? n).any types.contains do
        throw <| IO.userError s!"The proof uses {n}, which is not in the model, in the library that the proof names or in the rule"
    if let some f := proof.evaluator then
      let name := .num `_pcc.evaluator i
      env ← define env "evaluator" name task.rule.inputs.evaluator f
      (_, seen) ← (audit env name).run seen
    env ← prove env "proof" (proved i) (withTest statement proof.evaluator) proof.term
    (_, seen) ← (audit env (proved i)).run seen
  return env

/- Files -/

/-- A contract in the folder of a check. -/
private structure Subject where
  code : ByteArray
  digest : String
  term : Expr

private def Subject.read (file : String → String) (j : Nat) : IO Subject := do
  let raw ← IO.FS.withFile (file s!"c{j}.digest") .read fun handle => handle.read 65
  let some digest := String.fromUTF8? raw | throw <| IO.userError "invalid runtime digest"
  unless raw.size == 64 && digest.toList.all (fun c => c.isHexDigit && !c.isUpper) do
    throw <| IO.userError "invalid runtime digest"
  let code ← readContract (file s!"c{j}.hex")
  return { code, digest, term := contractTerm code }

private def Subject.proof (subject : Subject) (rule : Rule) (path : String) : IO Proof :=
  readProof path rule.inputs subject.code subject.digest subject.term

/-- One proof of a check: the contracts that its rule is about, and the earlier proofs that are its premises. -/
private structure Node where
  subjects : List Nat
  deps : List Nat

/-- `SUBJECTS DEPS` for each proof, the one that answers at the end. A premise comes before the proof that uses it, and
    each proof but the last is a premise of another one. So the last one uses all of them. -/
private def readGraph (path : String) : IO (List Node) := do
  let (first, rest) ← readTable path
  unless rest.length < Limits.nodes do throw <| IO.userError "too many graph nodes"
  let contracts := 1 + Limits.inputs
  let nodes ← (first :: rest).zipIdx.mapM fun (line, i) => do
    let [subjects, deps] := line.splitOn " " | throw <| IO.userError "invalid graph row"
    let deps ← if deps == "-" then pure [] else
      (deps.splitOn ",").mapM fun dep => do
        let some dep := nat dep | throw <| IO.userError "invalid index"
        unless dep < i do throw <| IO.userError "out-of-range index"
        return dep
    unless deps.length ≤ Limits.premises do throw <| IO.userError "invalid index list"
    return { subjects := ← indices subjects contracts contracts, deps : Node }
  let used := nodes.flatMap (·.deps)
  unless (List.range rest.length).all (used.contains ·) do throw <| IO.userError "unreachable graph node"
  return nodes

/- Answers -/

/-- Step 6: what the last proof says for one row of values. The kernel computes the evaluator, and a term that does not
    come to true or false, or not in time, has no answer. Only a proof with the claim IFF says that the rule does
    not hold where the evaluator is false. With the claim IF such values stay open. -/
private def answer (env : Kernel.Environment) (inputs : Inputs) (proof : Proof) (line : String) : IO String := do
  let values := if line.isEmpty then [] else line.splitOn " "
  unless values.length == inputs.scalars do throw <| IO.userError "missing or extra inputs"
  let some evaluator := proof.evaluator | return proof.claim.name
  let observed ← values.mapM fun v => do
    let some n := (guard (v.utf8ByteSize ≤ 78) : Option Unit).bind fun _ => nat v | throw <| IO.userError "invalid input"
    unless n < 2^256 do throw <| IO.userError "oversized input"
    return mkRawNatLit n
  let test := mkAppN evaluator observed.toArray
  let reduces := fun (result : Name) => do
    let (equal, bool, result) := (mkConst `Eq [.succ .zero], mkConst `Bool, mkConst result)
    let proof := mkApp2 (mkConst `Eq.refl [.succ .zero]) bool result
    return (← (prove env "value" `_pcc.result (mkApp3 equal bool test result) proof).toBaseIO).toBool
  if ← reduces `Bool.true then return "PASS"
  if ← reduces `Bool.false then return if proof.claim == .iff then "FAIL" else "UNCOVERED"
  throw <| IO.userError "evaluator did not reduce to a Boolean"

private def pick {α : Type} (items : Array α) (i : Nat) : IO α := do
  let some item := items[i]? | throw <| IO.userError "unknown index"
  return item

/-- Check the proofs in a folder, and print what the last one says for each row of the file `values`. -/
private def check (ours : Kernel.Environment) (model : Model.Stack) (libraries : List Model.Layer)
    (file : String → String) : IO Unit := do
  let nodes ← readGraph (file "graph")
  let some root := nodes.getLast? | throw <| IO.userError "empty graph"
  unless root.subjects == List.range root.subjects.length do throw <| IO.userError "expected all subjects at the root"
  let subjects := (← root.subjects.mapM (Subject.read file)).toArray
  let mut tasks : Array Task := #[]
  for node in nodes, i in [0:nodes.length] do
    let rule ← readRule model.env (file s!"n{i}.expr")
    unless node.subjects.length == 1 + rule.inputs.codes do throw <| IO.userError "wrong number of subject codes"
    let subject ← pick subjects (node.subjects.headD 0)
    let proof ← subject.proof rule (file s!"n{i}.pcc")
    let premises ← node.deps.mapM (pick tasks)
    -- A premise is a fact about its contracts, so its own proof says without conditions that its rule holds.
    unless premises.all (·.proof.claim == .pass) do throw <| IO.userError "a premise needs a proof with the claim PASS"
    -- And the proof uses it for the contracts that this proof is about.
    for dep in node.deps, contracts in proof.premises do
      unless (nodes[dep]?.map (·.subjects)) == some (← contracts.mapM (pick node.subjects.toArray)) do
        throw <| IO.userError "premise subject mismatch"
    tasks := tasks.push { rule, contract := subject.term, proof, premises := premises.map (·.rule) }
  let mut env ← settle ours model libraries tasks.toList
  -- Step 5: apply each proof to its contracts and to the facts of its premises. A fact that several proofs use is
  -- proved once.
  let mut facts : Array Expr := #[]
  for node in nodes, task in tasks, i in [0:nodes.length] do
    let fact := .num `_pcc.fact i
    let contracts ← node.subjects.mapM fun j => return (← pick subjects j).term
    let premises ← node.deps.mapM (pick facts)
    if contracts.length == 1 && premises.isEmpty then
      facts := facts.push (mkConst (proved i))
    else
      let goal := conclusion task.proof.claim task.rule.term contracts task.rule.inputs task.proof.evaluator
      env ← prove env "use of the premises" fact goal (mkAppN (mkConst (proved i)) (contracts.drop 1 ++ premises).toArray)
      facts := facts.push (mkConst fact)
  let some last := tasks.back? | throw <| IO.userError "missing root"
  let (first, rest) ← readTable (file "values")
  unless rest.length < Limits.rows do throw <| IO.userError "too many input sets"
  for line in first :: rest do
    -- A row without an answer changes nothing about the others.
    let found ← (answer env last.rule.inputs last.proof line).toBaseIO
    match found with
    | .ok verdict => IO.println verdict
    | .error reason =>
      IO.eprintln s!"no answer for these inputs: {reason}"
      IO.println "UNKNOWN"

/-- Check one proof without those of its premises, and without knowing any other contract. Prints its claim. An
    author does this before publishing it. With `program`, print the program of its evaluator. -/
private def validate (ours : Kernel.Environment) (model : Model.Stack) (libraries : List Model.Layer)
    (file : String → String) (program : Bool) : IO Unit := do
  let rule ← readRule model.env (file "n0.expr")
  let subject ← Subject.read file 0
  let proof ← subject.proof rule (file "n0.pcc")
  let premises ← proof.premises.zipIdx.mapM fun (_, i) => readRule model.env (file s!"p{i}.expr")
  let task := { rule, contract := subject.term, proof, premises : Task }
  let env ← settle ours model libraries [task]
  unless program do return ← IO.println proof.claim.name
  let (.iff, some f, 0, [], none) := (proof.claim, proof.evaluator, rule.inputs.codes, premises, proof.library)
    | throw <| IO.userError "Only a proof with the claim IFF and without a library and premises can be prepared"
  let statement ← task.statement
  IO.println s!"PROGRAM {← prepare env (withTest statement ∘ some) rule.inputs.scalars f proof.term}"

/- Display -/

-- `PrettyPrinter.ppExpr` for a closed term, outside of any elaboration.
private def printed (env : Environment) (opts : Options) (e : Expr) : IO Format :=
  Prod.fst <$> ((withOptions (fun _ => opts) <| PrettyPrinter.ppExpr e).run' {} {}).toIO
    { fileName := "<PrettyPrinter>", fileMap := default }
    { env := env }

/-- The checker's own environment with these declarations, which the kernel has checked on the base. Printing needs
    the notations of Lean, and the base has none of them. Nothing is checked here. -/
private def beside (ours : Environment) (declared : Array ConstantInfo) : Environment :=
  Environment.ofKernelEnv <| declared.foldl (init := ours.toKernelEnv) fun env info =>
    if (env.find? info.name).isSome then env else (private% Lean.Kernel.Environment.add) env info

-- Spaces, line ends and marks for the direction of text could make a rule look like another one.
private def invisible (c : Char) : Bool :=
  [(0xAD, 0xAD), (0x61C, 0x61C), (0x1680, 0x1680), (0x180E, 0x180E), (0x2000, 0x200F), (0x2028, 0x202F), (0x205F, 0x206F),
    (0x3000, 0x3000), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFF0, 0xFFFB), (0xE0000, 0xE0FFF)].any
    fun (first, last) => first ≤ c.toNat && c.toNat ≤ last

-- Expand one application of a definition of the model, without unfolding what Lean itself declares.
private def expandModel? (env : Environment) (model : NameSet) (rule : Expr) : Option Expr := do
  let .lam binder type body info := rule | none
  let .const name [] := body.getAppFn | none
  guard (model.contains name)
  let some (.defnInfo decl) := env.find? name | none
  return Expr.lam binder type (decl.value.beta body.getAppArgs) info

-- Look up a declaration directly. Never parse the supplied name as Lean code.
private def modelDefinition? (env : Environment) (name : Name) (model : NameSet) : Option DefinitionVal := do
  guard (model.contains name)
  let some (.defnInfo decl) := env.find? name | none
  return decl

-- Instances with the usual meaning. The list only decides how much `show` prints.
private def usual : List Name := [`instLTNat, `instLENat, `instOfNatNat, `instHAdd, `instAddNat, `instHSub, `instSubNat,
  `instHMul, `instMulNat, `instHDiv, `Nat.instDiv, `instHMod, `Nat.instMod, `instHPow, `instPowNat, `instNatPowNat,
  `instHAndOfAndOp, `Nat.instAndOp, `instHShiftLeftOfShiftLeft, `Nat.instShiftLeft, `instHShiftRightOfShiftRight,
  `Nat.instShiftRight, `instBEqOfDecidableEq, `instDecidableEqNat, `List.instMembership, `List.instGetElemNatLtLength]

-- Whether the usual notation leaves out something that could change the meaning. Types can't. An instance
-- can, because it decides what a symbol such as < stands for. A proof of decidability can't either,
-- because every such proof for one statement gives the same answer. So a proof that the notation
-- leaves out is not read. One that it prints is read like everything else that a reader sees.
private partial def hides (env : Environment) (e : Expr) : Bool :=
  match e with
  | .const n _ => isPrivateName n
  | .app .. => e.withApp fun f args => hides env f || match f with
    | .const n _ => match env.find? n with
      | some info => Id.run do
        let mut type := info.type
        for arg in args do
          let .forallE _ t b bi := type | return true
          let decidable := t.getForallBody.getAppFn matches .const `Decidable _ | .const `DecidableEq _ | .const `DecidablePred _
          unless decidable && !bi.isExplicit do
            if hides env arg || !(bi.isExplicit || plain arg) then return true
          type := b
        return false
      | none => true
    | _ => args.any (hides env)
  | .lam _ t b _ | .forallE _ t b _ => hides env t || hides env b
  | .letE _ t v b _ => hides env t || hides env v || hides env b
  | .mdata _ b | .proj _ _ b => hides env b
  | _ => false
where
  plain : Expr → Bool
    | .const n _ => usual.contains n || (env.find? n matches some (.inductInfo _))
    | .sort _ => true
    | .app f x => plain f && (plain x || f.getAppFn.constName?.any usual.contains && (x matches .lit _ | .bvar _))
    | _ => false

/-- Print a rule, and a definition of its model if somebody asks for one. -/
private def inspect (ours : Environment) (stack : Model.Stack) (path : String) (requested : Option Name) : IO Unit := do
  let read ← readRule stack.env path
  let model := stack.own.foldl (·.insert ·.name) ({} : NameSet)
  -- The types that the rule brings are shown with it, so the printer knows them too.
  let env := beside ours (stack.own ++ read.brought.flatMap (·.2))
  let rule := match read.term with
    | .lam _ type body info => Expr.lam `code type body info
    | e => e
  let opts := (default : Options).setBool `pp.funBinderTypes true |>.setBool `pp.privateNames true
    |>.setBool `pp.deepTerms true |>.setBool `pp.proofs true |>.set `pp.maxSteps 1000000
  let explicit := opts.setBool `pp.explicit true |>.setBool `pp.notation false |>.setBool `pp.fieldNotation false
  let render := fun (e : Expr) => do
    let text := (← printed env opts e).pretty 90
    unless hides env e do return text
    return text ++ "\n\n-- The same with everything that the notation above leaves out\n"
      ++ (← printed env explicit e).pretty 90
  let mut text ← render rule
  for (types, _) in read.brought do
    for type in types.types do
      text := text ++ s!"\n\n-- A type that the rule brings, with {types.params} parameters\n{type.name} : {← render type.type}"
      for ctor in type.ctors do text := text ++ s!"\n{ctor.name} : {← render ctor.type}"
  if let some expanded := expandModel? env model rule then
    text := text ++ "\n\n-- Unfolding the model definition\n" ++ (← render expanded)
  if let some name := requested then
    let some decl := modelDefinition? env name model
      | throw <| IO.userError "expected a definition of the model"
    let type ← render decl.type
    let body ← render decl.value
    text := text ++ s!"\n\ndef {decl.name} : {type} :=\n{body}"
  unless text.utf8ByteSize ≤ 262144 && text.toList.all (fun c =>
      c == '\n' || (32 ≤ c.toNat && c.toNat < 127) || (160 < c.toNat && !invisible c)) do
    throw <| IO.userError "unsafe or oversized display"
  IO.println text

/-- `[LAYERS] check FOLDER`, `validate FOLDER`, `prepare FOLDER` or `inspect RULE [NAME]`. -/
def main (args : List String) : IO Unit := do
  let (source, args) ← Model.Source.take args
  let some env ← imported.get | throw <| IO.userError "missing environment of the checker"
  -- Only the checker itself may come from the folder that Lean imports from.
  unless env.header.moduleNames.toList.filter (![`Init, `Std, `Lean].contains ·.getRoot) == verifierModules do
    throw <| IO.userError "unexpected modules beside the checker"
  let ours := env.toKernelEnv
  -- The kernel gets the base and the layers, and nothing of what this program has imported beside them.
  let base ← Model.Stack.base (← Model.shareBase env)
  let model ← source.model.toList.foldlM (Model.Stack.add ours) base
  let file := fun (dir name : String) => (System.FilePath.mk dir / name).toString
  match args with
  | ["check", dir] => check ours model source.libraries (file dir)
  | ["validate", dir] => validate ours model source.libraries (file dir) false
  | ["prepare", dir] => validate ours model source.libraries (file dir) true
  | "inspect" :: path :: name =>
    unless source.libraries.isEmpty && name.length ≤ 1 do throw <| IO.userError "A rule is shown without a library"
    inspect env model path (name.head?.map (·.toName))
  | _ => throw <| IO.userError "expected check, validate, prepare or inspect"

end PCC
