import EthotypeLimits
import Std
import Lean.Elab.BuiltinTerm
import Lean.Environment
import Lean.Util.FoldConsts

/- Tables of terms, the types that a rule brings, and the audit of what the kernel has checked. No code comes from
   a table: it is data, and its rows are read here one by one.

   `Std` is here for the base of every model, see EthotypeModel.lean. -/
open Lean
namespace Ethotype.Checker

def nat (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (toString n == s)
  return n

def atMost (limit : Nat) (s : String) : Option Nat := do
  let n ← nat s
  guard (n ≤ limit)
  return n

/-- A universe level. Rules and proofs use numbers only. -/
def level (s : String) : Option Level := Level.ofNat <$> atMost Limits.level s

/-- The declaration that this term refers to by itself, not counting its parts. -/
def reference? : Expr → Option Name
  | .const n _ | .proj n _ _ => some n
  | _ => none

/-- The types that a row `t` of a rule declares together: the number of their parameters, and each type with the
    types of its constructors. A type has the name that `Family.names` gives its shape, and its
    constructors are `c0`, `c1`, … under that name. -/
structure Brought where
  params : Nat
  types : List InductiveType

/-- The type that this name is of or under, if the type is named by its shape: `Rule.t` and the 64 hex digits of
    a SHA-256. Only such a type itself is declared under such a name, with its constructors, and the kernel adds
    its recursors there. See `Family.certified`. -/
def shapeType? : Name → Option Name
  | n@(.str (.str .anonymous "Rule") s) => match s.toList with
    | 't' :: digits => if digits.length == 64 && digits.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then some n else none
    | _ => none
  | .str p _ | .num p _ => shapeType? p
  | .anonymous => none

/-- A term with other names for some of its constants and of the structures of its projections. The tools of an
    author write the names of shapes for the author's types with it, and the other way round. The checker does
    not use it. -/
partial def renamed (names : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (names.find? n).map (.const · us)
    | .proj n i x => (names.find? n).map (.proj · i (renamed names x))
    | _ => none

/-- The rows of a table with the terms that they stand for, and the types that rows `t` declare. `contract` is what
    the row `r` stands for. Only a proof has it, and only a rule brings types.

    A field in a projection and a bound variable have a limit that decides nothing about a term, because the kernel
    checks both. It keeps the numbers far from where a machine number of the kernel ends. -/
def decode (rows : List String) (contract : Option Expr := none) (maxRows := Limits.ruleRows) :
    Option (Array Expr × Array Brought) := do
  guard (rows.length ≤ maxRows)
  let mut terms : Array Expr := #[]
  let mut brought : Array Brought := #[]
  for row in rows do
    guard (row.utf8ByteSize ≤ Limits.rowBytes)
    let ref := fun i => (nat i).bind (fun j => terms[j]?)
    let term ← match row.splitOn " " with
      | ["a", f, x] => pure <| mkApp (← ref f) (← ref x)
      | ["l", t, b] => pure <| mkLambda .anonymous .default (← ref t) (← ref b)
      | ["p", t, b] => pure <| mkForall .anonymous .default (← ref t) (← ref b)
      | ["d", t, v, b] => pure <| mkLet .anonymous (← ref t) (← ref v) (← ref b)
      | ["b", i] => pure <| mkBVar (← atMost Limits.bound i)
      | ["r"] => contract
      | ["n", n] => pure <| mkRawNatLit (← nat n)
      | ["s", i] => pure <| mkSort (← level i)
      | ["j", n, i, x] => pure <| mkProj n.toName (← atMost Limits.field i) (← ref x)
      | "c" :: n :: us =>
        guard (us.length ≤ Limits.level)
        pure <| mkConst n.toName (← us.mapM level)
      -- The types that a rule brings: `t PARAMS NAME TYPE CONSTRUCTOR…`, and `/ NAME TYPE CONSTRUCTOR…` for each
      -- further type that is defined together with the first. NAME is the hex digits. The rows before it name
      -- the type by a row `c`, like every other constant.
      | "t" :: params :: first =>
        guard (contract.isNone && brought.size < Limits.families)
        let types ← (first.splitOn "/").mapM fun
          | digits :: type :: ctors => do
            let name ← shapeType? (.str `Rule ("t" ++ digits))
            let ctors ← ctors.zipIdx.mapM fun (ctor, k) => return Constructor.mk (.str name s!"c{k}") (← ref ctor)
            return InductiveType.mk name (← ref type) ctors
          | _ => none
        let named :: _ := types | none
        brought := brought.push ⟨← atMost Limits.field params, types⟩
        pure <| mkConst named.name
      | _ => none
    terms := terms.push term
  return (terms, brought)

/-- The modules of the checker itself. No rule, model or proof may refer to what they declare. -/
def verifierModules : List Name := [`EthotypeLimits, `EthotypeCodec, `Predicate, `EthotypeNames, `EthotypeModel, `Verify]

-- The first imported module that declares this name, for the program or only for the code generator.
-- tests/lean/test-own-names compares it with the lists of names of all modules.
def declaredIn? (env : Kernel.Environment) (n : Name) : Option ModuleIdx :=
  (Environment.ofKernelEnv env).getModuleIdxFor? n

/-- Look at everything that a checked declaration rests on, also the proofs of lemmas. `seen` are the names that
    were found good before. The kernel never changes a declaration, so they stay good. -/
partial def audit (env : Kernel.Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  if let some i := declaredIn? env n then
    if env.header.moduleNames[i.toNat]?.any verifierModules.contains then
      throw <| IO.userError s!"constant {n} belongs to the verifier"
  let some ci := env.find? n | throw <| IO.userError s!"missing constant {n}"
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe constant {n}"
  if ci matches .axiomInfo .. then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"forbidden axiom {n}"
  modify (·.insert n)
  for dep in ci.getUsedConstantsAsSet do audit env dep

def readTable (path : String) (limit := Limits.ruleBytes) : IO (String × List String) := do
  let data ← IO.FS.withFile path .read fun handle => handle.read (limit + 1).toUSize
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 table"
  unless data.size ≤ limit && text.endsWith "\n" do
    throw <| IO.userError "invalid table size or terminator"
  let header :: rows := (text.dropEnd 1).toString.splitOn "\n" | throw <| IO.userError "empty table"
  return (header, rows)

/-- What a check has too little of, if the kernel stopped for that and did not find the declaration wrong. A larger
    limit could change such an answer, so nobody should read it as a verdict about the proof. -/
def unfinished? : Kernel.Exception → Option String
  | .deterministicTimeout => some "it takes more steps than a check has"
  | .excessiveMemory => some "it takes more memory than a check has"
  | .deepRecursion => some "it is nested too deeply"
  | _ => none

/-- The kernel counts its steps for each thread, from the start of the thread on, and stops at the budget of the
    call that it is in. So everything that has a budget of its own runs on a thread of its own, and nothing that
    was checked before leaves it less.

    `work` is a function, and the thread calls it. An action would not do: Lean computes the arguments of an action when
    it makes the action, so the kernel would run here and only its result would go to the thread. -/
def alone {α : Type} (work : Unit → IO α) : IO α := do
  let start ← IO.mkRef ()
  IO.ofExcept (← IO.wait (← IO.asTask (prio := .dedicated) (start.get >>= work)))

/-- Let the kernel check a declaration of the checker and add it. `what` is its name for messages. -/
def declare (env : Kernel.Environment) (what : String) (decl : Declaration) : IO Kernel.Environment := alone fun _ => do
  match env.addDeclCore Limits.steps.toUSize Limits.depth.toUSize decl none with
  | .ok checked => return checked
  | .error e => throw <| IO.userError <| match unfinished? e with
    | some why => s!"the kernel did not finish the {what}: {why}"
    | none => s!"kernel rejected {what}"

/-- A definition of the checker, whose name begins with `_ethotype` like all of them. -/
def define (env : Kernel.Environment) (what : String) (name : Name) (type value : Expr) : IO Kernel.Environment :=
  declare env what <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

def prove (env : Kernel.Environment) (what : String) (name : Name) (goal proof : Expr) : IO Kernel.Environment :=
  declare env what <| .thmDecl { name, levelParams := [], type := goal, value := proof }

/- SHA-256 as FIPS 180-4 defines it. The name of a type that a rule brings is this hash of the type's shape, so
   the checker computes it itself. The tests compare it with the published test vectors. -/
namespace Sha256

private def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotate (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def digest (data : ByteArray) : ByteArray := Id.run do
  -- The message, one bit, zeros up to 56 bytes of a block, and the length in bits as eight bytes.
  let mut message := data.push 0x80
  while message.size % 64 != 56 do message := message.push 0
  let bits := (8 * data.size).toUInt64
  for i in [0:8] do message := message.push (bits >>> (8 * (7 - i)).toUInt64).toUInt8
  let mut h : Array UInt32 :=
    #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for block in [0:message.size / 64] do
    let mut w : Array UInt32 := Array.mkEmpty 64
    for t in [0:16] do
      let j := 64 * block + 4 * t
      w := w.push ((message[j]!.toUInt32 <<< 24) ||| (message[j + 1]!.toUInt32 <<< 16) |||
        (message[j + 2]!.toUInt32 <<< 8) ||| message[j + 3]!.toUInt32)
    for t in [16:64] do
      let (x, y) := (w[t - 15]!, w[t - 2]!)
      w := w.push (w[t - 16]! + (rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)) + w[t - 7]! +
        (rotate y 17 ^^^ rotate y 19 ^^^ (y >>> 10)))
    let mut (a, b, c, d, e, f, g, last) := (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!, h[5]!, h[6]!, h[7]!)
    for t in [0:64] do
      let t1 := last + (rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
        constants[t]! + w[t]!
      let t2 := (rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      (a, b, c, d, e, f, g, last) := (t1 + t2, a, b, c, d + t1, e, f, g)
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + last]
  let mut out := ByteArray.empty
  for word in h do
    for i in [0:4] do out := out.push (word >>> (8 * (3 - i)).toUInt32).toUInt8
  return out

/-- The digest of a text in hex digits. -/
def hex (text : String) : String :=
  (digest text.toUTF8).foldl (fun s b => s.push (Nat.digitChar (b.toNat / 16)) |>.push (Nat.digitChar (b.toNat % 16))) ""

end Sha256

/- The shape of a type, written as the rows of a table: the canonical text that the name of the type is the
   SHA-256 of. Every term has exactly one such text. A row is written when the term is first reached, parts before
   the whole and from left to right, and a row that is there already is not written again. `decode` reads the
   rows back into the same terms, so two shapes with the same text are the same shape. Names and kinds of binders
   are no part of a row, and the kernel does not look at them either. -/
structure Spelled where
  ids : Std.HashMap Expr Nat := {}
  rows : Array String := #[]
  encoded : Std.HashMap String Nat := {}

/-- A name as a row writes it. Only a name that `decode` reads back as the same name has such a spelling, so no
    two names share one, and no name is taken for a name with universe levels after it. -/
private def spellName (n : Name) : Except String String := do
  let text := n.toString false
  unless text.toName == n && text.all (fun c => c.toNat > 32 && c.toNat != 127) do
    throw s!"a table cannot spell the name {n}"
  return text

private def spellLevel (u : Level) : Except String String :=
  match u.toNat with
  | some i => if i ≤ Limits.level then pure (toString i) else throw s!"a universe above {Limits.level}"
  | none => throw "a universe that is not a number"

/-- `members` are the types that are defined together. A row `m i` stands for the i-th of them, so their own
    names are no part of the text. -/
partial def spell (members : List Name) (e : Expr) : StateT Spelled (Except String) Nat := do
  if let some i := (← get).ids[e]? then return i
  let sub := spell members
  let row ← match e with
    | .app f x => pure s!"a {← sub f} {← sub x}"
    | .lam _ t b _ => pure s!"l {← sub t} {← sub b}"
    | .forallE _ t b _ => pure s!"p {← sub t} {← sub b}"
    | .letE _ t v b _ => pure s!"d {← sub t} {← sub v} {← sub b}"
    | .bvar i => pure s!"b {i}"
    | .lit (.natVal n) => pure s!"n {n}"
    | .sort u => pure s!"s {← spellLevel u}"
    | .proj n i x => pure s!"j {← spellName n} {i} {← sub x}"
    | .mdata _ x => return ← sub x
    | .const n us => match members.idxOf? n with
      | some i => if us.isEmpty then pure s!"m {i}" else throw "a type with universe parameters"
      | none => pure <| " ".intercalate (s!"c {← spellName n}" :: (← us.mapM (liftM ∘ spellLevel)))
    | _ => throw "a term that a table cannot spell"
  let t ← get
  if let some i := t.encoded[row]? then
    set { t with ids := t.ids.insert e i }
    return i
  let i := t.rows.size
  set (⟨t.ids.insert e i, t.rows.push row, t.encoded.insert row i⟩ : Spelled)
  return i

/-- Types that are defined together, as the kernel has them: the number of their parameters, and for each type
    its name, the number of its indices, its type and its constructors with their types. -/
structure Family where
  params : Nat
  types : List (Name × Nat × Expr × List (Name × Expr))

/-- The family of a type in an environment. A type with universe parameters has none. -/
def Family.find (env : Kernel.Environment) (name : Name) : Option Family := do
  let some (.inductInfo first) := env.find? name | none
  let types ← first.all.mapM fun member => do
    let some (.inductInfo type) := env.find? member | none
    guard (type.levelParams.isEmpty && !type.isUnsafe && type.numParams == first.numParams && type.all == first.all)
    let ctors ← type.ctors.mapM fun ctor => do
      let some (.ctorInfo info) := env.find? ctor | none
      guard (info.levelParams.isEmpty && !info.isUnsafe)
      return (ctor, info.type)
    return (member, type.numIndices, type.type, ctors)
  return { params := first.numParams, types }

/-- The names that the shape of a family gives its types. The text that is hashed has the number of parameters
    and of types in its first line, then the rows of all the terms, then a line for each type: the number of its
    indices, the row of its type and the rows of the types of its constructors, in their order. The name of
    the i-th type is `Rule.t` and the SHA-256 of that text with the line `i` after it.

    So the names follow from the parameters, the indices, the types and the constructor types alone. They cover
    the names of the constants that these terms use, and no name that the author of the types chose: not the
    names of the types, of the constructors or of the fields, and no binder. -/
def Family.names (family : Family) : Except String (List Name) := do
  let members := family.types.map (·.1)
  let write : StateT Spelled (Except String) (List String) := family.types.mapM fun (_, indices, type, ctors) => do
    let rows ← (type :: ctors.map (·.2)).mapM (spell members)
    return " ".intercalate (toString indices :: rows.map toString)
  let (lines, spelled) ← write.run {}
  let text := "\n".intercalate (s!"type-v1 {family.params} {members.length}" :: spelled.rows.toList ++ lines) ++ "\n"
  return (List.range members.length).map fun i => .str `Rule ("t" ++ Sha256.hex (text ++ s!"{i}\n"))

/-- Whether every type of the family has the name of its shape, and its constructors the names `c0`, `c1`, …
    under it. The kernel names the recursors itself, under the names of the types. -/
def Family.certified (family : Family) : Except String Unit := do
  for (name, _, _, ctors) in family.types, expected in ← family.names do
    unless name == expected do throw s!"{name} is not the name of its shape, which is {expected}"
    for (ctor, _) in ctors, k in List.range ctors.length do
      unless ctor == .str name s!"c{k}" do throw s!"{ctor} is not constructor {k} of {name}"

/-- What a declaration added to the environment below it. The kernel has checked each of these declarations, and
    there is no other way into the second stage of its map of constants. -/
def added (below env : Kernel.Environment) : Array ConstantInfo :=
  env.constants.foldStage2 (fun found n info => if (below.find? n).isSome then found else found.push info) #[]

/-- Let the kernel add the types of a row `t`, and accept them only under the names of their shape. Returns what
    the kernel added: the types, their constructors and their recursors. -/
def bring (env : Kernel.Environment) (types : Brought) : Except String (Kernel.Environment × Array ConstantInfo) := do
  let some first := types.types.head? | throw "a row declares no type"
  let .ok next := env.addDeclCore Limits.steps.toUSize Limits.depth.toUSize (.inductDecl [] types.params types.types false) none
    | throw s!"kernel rejected the type {first.name}"
  let some family := Family.find next first.name | throw s!"{first.name} is no type without universe parameters"
  family.certified
  -- `meet` compares these with a library, so none may be missing.
  let infos := added env next
  let names := types.types.flatMap fun type => [type.name, type.name ++ `rec] ++ type.ctors.map (·.name)
  unless names.all fun n => infos.any (·.name == n) do throw s!"the kernel did not add all of {first.name}"
  return (next, infos)

end Ethotype.Checker
