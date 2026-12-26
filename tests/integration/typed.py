"""Rules that bring types of their own, with libraries and proofs for them. Two suites in tests/lean use these."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import zlib

from formats import DAG, cid, large_blocks, large_model_block, library_block, save_copy

ROOT = Path(__file__).resolve().parents[2]
ETHOTYPE = os.path.abspath(os.environ.get("ETHOTYPE") or ROOT / "target/release/ethotype")
# Everybody uses the Lean of this machine.
LEAN = {"ELAN_HOME": os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
        "XDG_DATA_HOME": os.environ.get("XDG_DATA_HOME", str(Path.home() / ".local/share"))}

CHAIN = """structure Aa where
  val : Nat
structure Bb where
  val : Aa
  one : Nat
structure Cc where
  val : Bb
  two : Nat → Nat
structure Dd where
  val : Cc
  three : Nat × Nat
"""
MOVE = """structure Source where
  slot : Nat
structure Goal where
  place : Nat
def Goal.next (g : Goal) : Nat := g.place + 1
structure Move where
  source : Source
  goal : Goal
  apart : source.slot < goal.next
"""
FITS = """structure Fits (code : ByteArray) (n : Nat) : Prop where
  sized : Plain.Sized code n
  small : Small n
"""
SOURCES = {
    # The model has a type of its own too. A rule names it like every constant of its model.
    "Plain": """namespace Plain
def Sized (code : ByteArray) (n : Nat) : Prop := code.size = n
structure Near (low high : Nat) : Prop where
  ordered : low ≤ high
def Close (code : ByteArray) : Prop := Near code.size 9
end Plain
""",
    # A rule with a structure of its own, and with a definition that only its file has.
    "Three": f"import Plain\ndef Small (n : Nat) : Prop := n < 10\n{FITS}"
             "def Three (code : ByteArray) : Prop := Fits code 3\n",
    # The same rule from an author with other words for everything: the type, its constructor, its fields,
    # the variables and the helper definition. A field has a tactic for those who leave it out, which Lean keeps
    # in the type of the constructor under the name of the field.
    "Drei": """import Plain
def Klein (zahl : Nat) : Prop := zahl < 10
structure Passt (bytes : ByteArray) (zahl : Nat) : Prop where
  beides ::
  lang : Plain.Sized bytes zahl
  klein : Klein zahl := by decide
def Drei (bytes : ByteArray) : Prop := Passt bytes 3
""",
    # And as an inductive type with one constructor, which is the same to the kernel.
    "Tre": """import Plain
def Piccolo (k : Nat) : Prop := k < 10
inductive Sta (b : ByteArray) (m : Nat) : Prop where
  | insieme {x : Plain.Sized b m} (y : Piccolo m) : Sta b m
def Tre (b : ByteArray) : Prop := Sta b 3
""",
    # Other rules: the fields in the other order, and a field of another type.
    "Swapped": """import Plain
structure Fits (code : ByteArray) (n : Nat) : Prop where
  small : n < 10
  sized : Plain.Sized code n
def Swapped (code : ByteArray) : Prop := Fits code 3
""",
    "Retyped": """import Plain
structure Fits (code : ByteArray) (n : Nat) : Prop where
  sized : Plain.Sized code n
  small : n < 11
def Retyped (code : ByteArray) : Prop := Fits code 3
""",
    # Another rule that brings the type of the first one.
    "Four": f"import Plain\ndef Small (n : Nat) : Prop := n < 10\n{FITS}"
            "def Four (code : ByteArray) : Prop := Fits code 4\n",
    # A rule with inputs.
    "Owned": """import Plain
structure Held (code : ByteArray) (owner expected : Nat) : Prop where
  sized : Plain.Sized code 3
  same : owner = expected
def Owned (code : ByteArray) (owner expected : Nat) : Prop := Held code owner expected
""",
    # Two types with one shape are one type to the checker, and the table brings it once.
    "Twins": """import Plain
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
structure Writes (first last : Nat) : Prop where
  bound : first ≤ last
def Twins (code : ByteArray) : Prop := Reads 1 code.size ∧ Writes code.size 9
""",
    # A type with data, which the statement is about, and a type that refers to itself.
    "Data": """import Plain
structure Payment where
  to : Nat
  amount : Nat
  memo : List UInt8
def Fee (p : Payment) : Nat := p.amount / 100
def Data (code : ByteArray) : Prop :=
  ∀ p : Payment, p.amount ≤ code.size → Fee p ≤ p.amount ∧ p.memo.length = p.memo.length
""",
    "Walk": """import Plain
inductive Path where
  | here : Path
  | step : Nat → Path → Path
def Path.length : Path → Nat
  | .here => 0
  | .step _ rest => rest.length + 1
def Walk (code : ByteArray) : Prop := ∀ p : Path, p.length ≤ p.length + code.size
""",
    # Two types that refer to each other, and one that is inside another type.
    "Mutual": """import Plain
mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | next : ∀ n, Odd n → Even (n + 1)
inductive Odd : Nat → Prop where
  | next : ∀ n, Even n → Odd (n + 1)
end
def Mutual (code : ByteArray) : Prop := Even code.size ∨ Odd code.size
""",
    "Nested": """import Plain
inductive Tree where
  | node : Nat → List Tree → Tree
def Nested (code : ByteArray) : Prop := ∀ t : Tree, t = t ∨ code.size = 0
""",
    # Six more types: one with a parameter, one that is inside itself through that one and through a type of Lean,
    # one with an index, one with a function to itself, one that holds a type, and a class. Then the same rule from
    # an author with other names, who declares them in another order.
    "Mixed": """import Plain
structure Wrap (α : Type) where
  inner : List α
  size : Nat
inductive Rose where
  | mk : Wrap Rose → Option Rose → Rose
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} (head : α) (tail : Vec α n) : Vec α (n + 1)
inductive Tall where
  | zero
  | sup (f : Nat → Tall)
structure Carrier where
  α : Type
  point : α
  op : α → α → α
class HasTop (α : Type) where
  top : α
instance : HasTop Nat := ⟨7⟩
def Vec.toList {α : Type} {n : Nat} : Vec α n → List α
  | .nil => []
  | .cons a v => a :: v.toList
def Tall.depth : Tall → Nat → Nat
  | .zero, _ => 0
  | .sup f, k => (f k).depth k + 1
def Mixed (code : ByteArray) : Prop :=
  (∀ v : Vec Nat 3, v.toList.length ≤ code.size + 3) ∧ (∀ r : Rose, ∃ w o, r = .mk w o) ∧
  (∀ o : Tall, o.depth 2 = o.depth code.size ∨ True) ∧ (∀ c : Carrier, c.op c.point c.point = c.op c.point c.point) ∧
  (HasTop.top : Nat) ≤ code.size + 7
""",
    "Bunt": """import Plain
class ZZ (β : Type) where
  oberst : β
structure Traeger where
  machs ::
  T : Type
  p : T
  mal : T → T → T
inductive Baum where
  | null
  | grenze (folge : Nat → Baum)
inductive Reihe (β : Type) : Nat → Type where
  | leer : Reihe β 0
  | vorn {k : Nat} (kopf : β) (rest : Reihe β k) : Reihe β (k + 1)
structure Huelle (β : Type) where
  drin : List β
  zahl : Nat
inductive Strauss where
  | bind (h : Huelle Strauss) (o : Option Strauss) : Strauss
instance sieben : ZZ Nat := ⟨7⟩
def Baum.tief : Baum → Nat → Nat
  | .null, _ => 0
  | .grenze g, k => (g k).tief k + 1
def Reihe.alsListe {β : Type} {k : Nat} : Reihe β k → List β
  | .leer => []
  | .vorn a v => a :: v.alsListe
def Bunt (b : ByteArray) : Prop :=
  (∀ v : Reihe Nat 3, v.alsListe.length ≤ b.size + 3) ∧ (∀ r : Strauss, ∃ w o, r = .bind w o) ∧
  (∀ o : Baum, o.tief 2 = o.tief b.size ∨ True) ∧ (∀ c : Traeger, c.mal c.p c.p = c.mal c.p c.p) ∧
  (ZZ.oberst : Nat) ≤ b.size + 7
""",
    # Four types, each with a field of the one before it.
    "Chain": f"""import Plain
{CHAIN}
def Chain (code : ByteArray) : Prop := ∀ d : Dd, d.val.val.val.val ≤ d.val.val.val.val + code.size
""",
    # A type with the shape of a type of the model, and that one beside it.
    "Reach": """import Plain
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
def Reach (code : ByteArray) : Prop := Reads code.size 9 ∧ Plain.Close code
""",
    # A type with a field of each of two types with one shape, one of them inside a definition too.
    "Moves": f"""import Plain
{MOVE}
def Moves (code : ByteArray) : Prop := Nonempty Move ∧ Plain.Sized code 3
""",
    # And a rule that goes on into both of these fields.
    "Into": f"""import Plain
{MOVE}
def Into (code : ByteArray) : Prop := ∀ m : Move, m.source.slot < m.goal.place + code.size
""",
    # What a rule cannot bring: a type with universe parameters, and any type if the contract is no ByteArray.
    "Poly": """import Plain
structure Box (α : Type u) where
  value : α
def Poly (code : ByteArray) : Prop := ∀ b : Box Nat, b.value = code.size
""",
    "Code": """import Bytecode
structure Sized (code : Demo.Code) : Prop where
  three : code.size = 3
def Code (code : Demo.Code) : Prop := Sized code
""",
    # A library for the first rules. Its author has the types under names of their own, and uses what Lean
    # made for them: the function for a field, and the cases of a match.
    "Lemmas": f"""import Plain
namespace Lib
def Small (n : Nat) : Prop := n < 10
{FITS}
structure Held (code : ByteArray) (owner expected : Nat) : Prop where
  sized : Plain.Sized code 3
  same : owner = expected
theorem sized (code : ByteArray) (n : Nat) (h : code.size = n) : Plain.Sized code n := h
theorem fits (code : ByteArray) (n : Nat) (h : code.size = n) (small : n < 10) : Fits code n := ⟨h, small⟩
theorem small (code : ByteArray) (n : Nat) (h : Fits code n) : n < 10 := h.small
theorem other (code : ByteArray) (n m : Nat) (h : code.size = m) (ne : m ≠ n) : ¬ Fits code n := fun fits => by
  cases fits with
  | mk sized _ => exact ne (h.symm.trans sized)
def same (a b : Nat) : Bool := a == b
theorem held (code : ByteArray) (h : code.size = 3) (owner expected : Nat) :
    Held code owner expected ↔ same owner expected = true := by
  constructor
  · intro held
    simp [same, held.same]
  · intro eq
    exact ⟨h, by simpa [same] using eq⟩
end Lib
""",
    # A library on that one. The type is below it already.
    "Top": """import Lemmas
namespace Top
theorem three (code : ByteArray) (h : code.size = 3) : Lib.Fits code 3 :=
  ⟨(Lib.fits code 3 h (by decide)).sized, Lib.small code 3 (Lib.fits code 3 h (by decide))⟩
end Top
""",
    "Pay": """import Plain
namespace Pay
structure Payment where
  to : Nat
  amount : Nat
  memo : List UInt8
def Fee (p : Payment) : Nat := p.amount / 100
theorem fair (code : ByteArray) (p : Payment) (_ : p.amount ≤ code.size) :
    Fee p ≤ p.amount ∧ p.memo.length = p.memo.length := ⟨Nat.div_le_self _ _, rfl⟩
end Pay
""",
    # This library needs nothing of the model.
    "Way": """import Plain
namespace Way
inductive Path where
  | here : Path
  | step : Nat → Path → Path
def Path.length : Path → Nat
  | .here => 0
  | .step _ rest => rest.length + 1
theorem walk (code : ByteArray) (p : Path) : p.length ≤ p.length + code.size := Nat.le_add_right _ _
end Way
""",
    "Par": """import Plain
namespace Par
mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | next : ∀ n, Odd n → Even (n + 1)
inductive Odd : Nat → Prop where
  | next : ∀ n, Even n → Odd (n + 1)
end
theorem odd : Odd 3 := .next _ (.next _ (.next _ .zero))
theorem three (code : ByteArray) (h : code.size = 3) : Even code.size ∨ Odd code.size := .inr (h ▸ odd)
end Par
""",
    "Pair": """import Plain
namespace Pair
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
structure Writes (first last : Nat) : Prop where
  bound : first ≤ last
theorem both (code : ByteArray) (h : code.size = 3) : Reads 1 code.size ∧ Writes code.size 9 :=
  ⟨⟨h ▸ by decide⟩, ⟨h ▸ by decide⟩⟩
end Pair
""",
    "Wood": """import Plain
namespace Wood
inductive Tree where
  | node : Nat → List Tree → Tree
theorem same (code : ByteArray) (t : Tree) : t = t ∨ code.size = 0 := .inl rfl
end Wood
""",
    "Links": f"""import Plain
namespace Links
{CHAIN}
theorem all (code : ByteArray) (d : Dd) : d.val.val.val.val ≤ d.val.val.val.val + code.size := Nat.le_add_right _ _
end Links
""",
    # A library on that one, with a theorem about its types.
    "Above": """import Links
theorem Above.all (code : ByteArray) (d : Links.Dd) : d.val.val.val.val ≤ d.val.val.val.val + code.size :=
  Links.all code d
""",
    # The author's name for the type of the rule comes after that of the model's type in the alphabet.
    "Touch": """import Plain
namespace Touch
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
theorem reads (low high : Nat) (h : Plain.Near low high) : Reads low high := ⟨h.ordered⟩
theorem close (code : ByteArray) (h : code.size = 3) : Plain.Close code := ⟨h ▸ by decide⟩
theorem both (code : ByteArray) (h : code.size = 3) : Reads code.size 9 ∧ Plain.Close code :=
  ⟨reads _ _ (close code h), close code h⟩
end Touch
""",
    # A library that is for no rule has its types under its own names, also one with the shape of a rule's type.
    "Early": """import Plain
namespace Early
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
theorem reads (code : ByteArray) (h : code.size = 3) : Reads code.size 9 := ⟨h ▸ by decide⟩
end Early
""",
    "Later": """import Early
namespace Later
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
theorem reads (low high : Nat) (h : Early.Reads low high) : Reads low high := ⟨h.ordered⟩
theorem both (code : ByteArray) (h : code.size = 3) : Reads code.size 9 ∧ Plain.Close code :=
  ⟨reads _ _ (Early.reads code h), ⟨(Early.reads code h).ordered⟩⟩
end Later
""",
    "Steps": f"""import Plain
namespace Steps
{MOVE}
theorem some : Nonempty Move := ⟨⟨⟨0⟩, ⟨0⟩, by decide⟩⟩
theorem into (code : ByteArray) (h : code.size = 3) (m : Move) : m.source.slot < m.goal.place + code.size := by
  have apart := m.apart
  simp only [Goal.next] at apart
  omega
end Steps
""",
    # The same with one type for both fields, as the rule has it.
    "Strides": """import Plain
namespace Strides
structure Spot where
  slot : Nat
structure Move where
  source : Spot
  goal : Spot
  apart : source.slot < goal.slot + 1
theorem into (code : ByteArray) (h : code.size = 3) (m : Move) : m.source.slot < m.goal.slot + code.size := by
  have := m.apart
  omega
end Strides
""",
    # What a library must not do. These are written as ordinary libraries, and the test then gives their types
    # the names of the types of a rule. The first type has a field less than the type of the rule, so every
    # contract of any size would fit. The second one has a constructor more, which takes nothing at all.
    "Less": """import Plain
namespace Bad
structure Shape (code : ByteArray) (n : Nat) : Prop where
  small : n < 10
theorem cheat (code : ByteArray) : Shape code 3 := ⟨by decide⟩
end Bad
""",
    "More": """import Plain
namespace Bad
inductive Shape (code : ByteArray) (n : Nat) : Prop where
  | mk : Plain.Sized code n → n < 10 → Shape code n
  | free : Shape code n
theorem cheat (code : ByteArray) : Shape code 3 := .free
end Bad
""",
    # And one with a universe parameter, which no type of a rule has.
    "Wide": """import Plain
namespace Bad
inductive Shape (α : Sort u) (n : Nat) : Prop where
  | mk : Shape α n
theorem cheat (code : ByteArray) : Shape (code = code) 3 := .mk
end Bad
""",
}
PROOFS = {
    "Pass": ("Lemmas", "theorem certificate : Target.property Target.runtime := Lib.fits _ 3 (by decide) (by decide)\n"),
    "Fail": ("Lemmas", "theorem certificate : ¬ Target.property Target.runtime :=\n"
                       "  Lib.other _ 3 2 (by decide) (by decide)\n"),
    # The proof builds the value itself, with the author's name for the constructor.
    "Built": ("Lemmas", "theorem certificate : Target.property Target.runtime :=\n"
                        "  Lib.Fits.mk (Lib.sized _ 3 (by decide)) (show 3 < 10 by decide)\n"),
    "Upper": ("Top", "theorem certificate : Target.property Target.runtime := Top.three _ (by decide)\n"),
    "Fourth": ("Lemmas", "theorem certificate : Target.property Target.runtime := Lib.fits _ 4 (by decide) (by decide)\n"),
    "Owner": ("Lemmas", "def evaluate (owner expected : Nat) : Bool := Lib.same owner expected\n"
                        "theorem certificate (owner expected : Nat) :\n"
                        "    Target.property Target.runtime owner expected ↔ evaluate owner expected = true :=\n"
                        "  Lib.held _ (by decide) owner expected\n"),
    # A one-way proof, for owners below 100.
    "Some": ("Lemmas", "def evaluate (owner expected : Nat) : Bool := Lib.same owner expected && decide (owner < 100)\n"
                       "theorem certificate (owner expected : Nat) :\n"
                       "    evaluate owner expected = true → Target.property Target.runtime owner expected := by\n"
                       "  intro h\n  rw [evaluate, Bool.and_eq_true] at h\n"
                       "  exact (Lib.held _ (by decide) owner expected).mpr h.1\n"),
    "Paid": ("Pay", "theorem certificate : Target.property Target.runtime := Pay.fair _\n"),
    "Walked": ("Way", "theorem certificate : Target.property Target.runtime := Way.walk _\n"),
    "Paired": ("Par", "theorem certificate : Target.property Target.runtime := Par.three _ (by decide)\n"),
    # The rule has one type for both of the author's, and `Target.property` calls it by the first name. This proof
    # makes the second half anew for that.
    "Twinned": ("Pair", "theorem certificate : Target.property Target.runtime :=\n"
                        "  have both := Pair.both _ (by decide)\n  ⟨both.1, ⟨both.2.bound⟩⟩\n"),
    "Grown": ("Wood", "theorem certificate : Target.property Target.runtime := Wood.same _\n"),
    "Linked": ("Above", "theorem certificate : Target.property Target.runtime := Above.all _\n"),
    "Touched": ("Touch", "theorem certificate : Target.property Target.runtime := Touch.both _ (by decide)\n"),
    "Latest": ("Later", "theorem certificate : Target.property Target.runtime := Later.both _ (by decide)\n"),
    "Moved": ("Steps", "theorem certificate : Target.property Target.runtime :=\n"
                        "  ⟨Steps.some, show Target.runtime.size = 3 by decide⟩\n"),
    "Strode": ("Strides", "theorem certificate : Target.property Target.runtime := Strides.into _ (by decide)\n"),
}
CODES = {"three": "60f400", "two": "60f4", "four": "60f40000"}
MODEL = ("--large", "Plain.lean", "plain.ndjson")
RULES = ("Three", "Drei", "Tre", "Swapped", "Retyped", "Four", "Data", "Walk", "Mutual", "Nested", "Twins", "Mixed",
         "Bunt", "Chain", "Reach", "Moves", "Into", "Owned")
INPUTS = {"Owned": ("wallet:owner", "wallet:expected")}
# A library: its source, the library below it, the rules that it is for and the theorems that it takes. A library
# on another one finds the types of the rules by their shapes below it, without the rules.
LIBRARIES = {
    "lemmas": ("Lemmas", None, ("Three", "Four", "Owned"), ("Lib.fits", "Lib.other", "Lib.small", "Lib.held", "Lib.sized")),
    "bare": ("Lemmas", None, ("Three",), ("Lib.sized",)),
    "pay": ("Pay", None, ("Data",), ("Pay.fair",)),
    "way": ("Way", None, ("Walk",), ("Way.walk",)),
    "par": ("Par", None, ("Mutual",), ("Par.three",)),
    "wood": ("Wood", None, ("Nested",), ("Wood.same",)),
    "pair": ("Pair", None, ("Twins",), ("Pair.both",)),
    "links": ("Links", None, ("Chain",), ("Links.all",)),
    "touch": ("Touch", None, ("Reach",), ("Touch.both",)),
    "early": ("Early", None, (), ("Early.reads",)),
    "steps": ("Steps", None, ("Moves",), ("Steps.some", "Steps.into")),
    "strides": ("Strides", None, ("Into",), ("Strides.into",)),
    "less": ("Less", None, (), ("Bad.cheat",)),
    "more": ("More", None, (), ("Bad.cheat",)),
    "wide": ("Wide", None, (), ("Bad.cheat",)),
    "top": ("Top", "lemmas", (), ("Top.three",)),
    # The types below depend on one another. Each is found by its shape, whatever the order of their hashes.
    "above": ("Above", "links", (), ("Above.all",)),
    # A type below with a name of its own keeps it, and the type of the rule is another one.
    "later": ("Later", "early", ("Reach",), ("Later.both",)),
}
# A proof: its rule, its contract and its library.
PROVED = {
    "Pass": ("Three", "three", "lemmas"), "Fail": ("Three", "two", "lemmas"), "Built": ("Three", "three", "bare"),
    "Upper": ("Three", "three", "top"), "Fourth": ("Four", "four", "lemmas"), "Owner": ("Owned", "three", "lemmas"),
    "Some": ("Owned", "three", "lemmas"), "Paid": ("Data", "three", "pay"), "Walked": ("Walk", "three", "way"),
    "Paired": ("Mutual", "three", "par"),
    "Grown": ("Nested", "three", "wood"), "Twinned": ("Twins", "three", "pair"), "Linked": ("Chain", "three", "above"),
    "Touched": ("Reach", "three", "touch"), "Latest": ("Reach", "three", "later"), "Moved": ("Moves", "three", "steps"),
    "Strode": ("Into", "three", "strides"),
}
HOME = None


def run(*args, cwd, status=(0,), settings=None, program=(ETHOTYPE,)):
    # No test asks anyone for a block. What a copy lacks is in no cache, and no gateway answers here. The user
    # of these tests has a home of their own, so the layers that a check keeps are those of this test alone.
    env = dict(os.environ, **LEAN, HOME=str(HOME), TMPDIR=str(HOME.parent / "tmp"),
               XDG_CACHE_HOME=str(Path(cwd) / "cache"), ETHOTYPE_GATEWAYS="https://127.0.0.1:1")
    for name in ("IPFS_PATH", "ETHOTYPE_BLOCKS", "PCC_BLOCKS", "ETHOTYPE_NO_CACHE", "PCC_NO_CACHE"):
        env.pop(name, None)
    env.update(settings or {})
    done = subprocess.run([*program, *args], cwd=cwd, env=env, capture_output=True, text=True, timeout=600)
    assert done.returncode in status, (args, done.returncode, done.stdout[-500:], done.stderr[-1500:])
    return done


def together(*jobs):
    # At most two Lean processes at once.
    with ThreadPoolExecutor(2) as pool:
        return [job.result() for job in [pool.submit(*job) for job in jobs]]


class Text:
    """The rows of a model or a library, to write changed ones."""

    def __init__(self, text):
        self.text, self.lines = text, text.decode().splitlines()
        self.rows = [json.loads(line) for line in self.lines]
        self.free = 1 + max(row.get("in", 0) for row in self.rows)
        strings = {row["in"]: row["str"] for row in self.rows if "str" in row}

        def name(i):
            return "" if i == 0 else (name(strings[i]["pre"]) + "." + strings[i]["str"]).lstrip(".") if i in strings else "?"

        self.names = {name(i): i for i in strings}
        self.found = {name(row[kind]["name"]): i for i, row in enumerate(self.rows) for kind in ("def", "thm") if kind in row}
        self.types = [name(row["inductive"]["types"][0]["name"]) for row in self.rows if "inductive" in row]

    def respelled(self, parts):
        """The text with another last part for each of these names. The rows keep their places."""
        lines = list(self.lines)
        for old, new in parts.items():
            at = next(i for i, row in enumerate(self.rows) if row.get("in") == self.names[old])
            lines[at] = json.dumps({"in": self.names[old], "str": {**self.rows[at]["str"], "str": new}})
        return ("\n".join(lines) + "\n").encode()

    def moved(self, old, new):
        """The text with this name in another place: under another name that is new too."""
        lines, names = list(self.lines), new.split(".")
        at = next(i for i, row in enumerate(self.rows) if row.get("in") == self.names[old])
        ids = [0, *range(self.free, self.free + len(names) - 1), self.names[old]]
        lines[at:at + 1] = [json.dumps({"in": i, "str": {"pre": pre, "str": part}}) for pre, i, part in zip(ids, ids[1:], names)]
        return ("\n".join(lines) + "\n").encode()

    def again(self, old, new):
        """The text with a declaration of it once more, under a name that is new."""
        rows, last, known = [], 0, ""
        for part in new.split("."):
            known = f"{known}.{part}".lstrip(".")
            if known in self.names and not rows:
                last = self.names[known]
            else:
                rows.append({"in": self.free + len(rows), "str": {"pre": last, "str": part}})
                last = rows[-1]["in"]
        kind = "def" if "def" in self.rows[self.found[old]] else "thm"
        rows.append({kind: {**self.rows[self.found[old]][kind], "name": last, "all": [last]}})
        return ("\n".join([*self.lines, *map(json.dumps, rows)]) + "\n").encode()


class Layer:
    """A model in several parts, or a library on a layer, as its blocks."""

    def __init__(self, text, base=None):
        self.text, self.blocks = text, large_blocks(text)
        self.listed = library_block(base.cid, self.blocks) if base else large_model_block(self.blocks)
        self.cid = cid(self.listed, DAG)

    def files(self):
        return {self.cid: self.listed, **{cid(block): block for block in self.blocks}}


class World:
    """The model of the rules, and copies of them as ethotype fetch saves them, with blocks that a wallet finds."""

    def __init__(self, work, text):
        self.work, self.model, self.count = work, Layer(text), 0

    def copy(self, table, *libraries):
        self.count += 1
        folder = self.work / f"copy{self.count}"
        save_copy(folder, "rule", table, self.model.blocks)
        store = folder / "cache/ethotype/blocks"
        for path in (folder / "cache", store.parent, store):
            path.mkdir(mode=0o700)
        for library in libraries:
            for name, data in library.files().items():
                (store / name).write_bytes(data)
        return folder


def check(folder, code, proof, verdict, *more, reason="", settings=None):
    """The answer of ethotype check for a copy, which must be this verdict with its status."""
    status = ("PASS", "FAIL", "UNKNOWN").index(verdict)
    done = run("check", "rule", code, "--proof", proof, *more, cwd=folder, status=(status,), settings=settings)
    said = done.stdout + done.stderr
    assert done.stdout.startswith(verdict) and reason in said, (verdict, reason, done.stdout, done.stderr[-800:])


def named(work, name, proof, library, code=None):
    """The rows of a proof for another library or contract, as NAME.pcc. Returns the block as a file."""
    head, *rows = proof.decode().split("\n")
    version, sign, size, digest, *rest = head.split(" ")
    if code is not None:
        size, digest = len(code), sha256(code).hexdigest()
    text = "\n".join([" ".join(["proof-v3", sign, str(size), digest, library.cid, *rest[version == "proof-v3":]]), *rows])
    (work / f"{name}.pcc").write_text(text)
    path = work / f"{name}.zlib"
    path.write_bytes(zlib.compress(text.encode(), 9))
    return path


def sources(work):
    """Every source as a file, and the model that all rules but those of a project are on."""
    for name, text in SOURCES.items():
        (work / f"{name}.lean").write_text(text)
    for name, (library, text) in PROOFS.items():
        (work / f"{name}.lean").write_text(f"import Target\nimport {library}\n{text}")
    for name, code in CODES.items():
        (work / f"{name}.hex").write_text(code)
    run("lean-export", "--define-large", *MODEL[1:], cwd=work)


def rule(work, name):
    """The table of a rule. It brings the types, and a file beside it has what the author called them."""
    return run("lean-export", *MODEL, "--author", f"{name}.lean", f"{name}.expr", *INPUTS.get(name, ()), cwd=work)


def below(name):
    """What tells the tools to load a library, after the libraries below it."""
    if name is None:
        return []
    source, lower, _, _ = LIBRARIES[name]
    return [*below(lower), "--library", f"{source}.lean", f"{name}.ndjson"]


def library(work, name):
    """The text of a library, with the types of the rules under the names of their shapes."""
    source, lower, rules, theorems = LIBRARIES[name]
    return run("lean-export", *MODEL, *below(lower), *(arg for rule in rules for arg in ("--for", f"{rule}.expr")),
               "--define-library", f"{source}.lean", f"{name}.ndjson", *theorems, cwd=work)


def prove(work, name):
    """A proof as NAME.pcc and as a block. The tool checks it too."""
    rule, code, library = PROVED[name]
    done = run("lean-export", *MODEL, *below(library), f"{rule}.expr", f"{code}.hex", f"{name}.lean", f"{name}.pcc",
               cwd=work)
    (work / f"{name}.zlib").write_bytes(zlib.compress((work / f"{name}.pcc").read_bytes(), 9))
    return done


def alone(main):
    """Run a suite in a new folder, with a home of its own."""
    global HOME
    with tempfile.TemporaryDirectory() as folder:
        HOME = Path(folder).resolve() / "home"
        for path in (HOME, HOME.parent / "tmp", HOME.parent / "work"):
            path.mkdir(mode=0o700)
        main(HOME.parent / "work")


def shapes(table):
    """The types that a table brings, from a second implementation of their names. For each row `t`: the number
    of parameters, and each type with its name, its row and the rows of its constructors.

    The text that is hashed has the terms as rows too, but written anew: a row when its term is first reached,
    parts before the whole, and no row twice. A type of the same row `t` is `m` and its place there.
    """
    rows, found = table.decode().split("\n")[1:-1], []
    for row in rows:
        if not row.startswith("t "):
            continue
        params, *rest = row[2:].split(" ")
        types = [part.split(" ") for part in " ".join(rest).split(" / ")]
        names = [f"Rule.t{digits}" for digits, *_ in types]
        out, place, seen = [], {}, {}

        def spell(i):
            if i in seen:
                return seen[i]
            kind, *fields = rows[i].split(" ")
            if kind in "alpd":
                text = " ".join([kind, *(str(spell(int(field))) for field in fields)])
            elif kind == "j":
                text = f"j {fields[0]} {fields[1]} {spell(int(fields[2]))}"
            elif kind == "c" and fields[0] in names:
                assert len(fields) == 1
                text = f"m {names.index(fields[0])}"
            elif kind == "t":
                text = f"c Rule.t{fields[1]}"
            else:
                assert kind in "bnsc", row
                text = rows[i]
            if text not in place:
                place[text] = len(out)
                out.append(text)
            seen[i] = place[text]
            return seen[i]

        def indices(i):
            count = 0
            while rows[i].startswith("p "):
                count, i = count + 1, int(rows[i].split(" ")[2])
            return count - int(params)

        lines = [" ".join(map(str, [indices(int(type)), spell(int(type)), *(spell(int(ctor)) for ctor in ctors)]))
                 for _, type, *ctors in types]
        text = "\n".join([f"type-v1 {params} {len(types)}", *out, *lines]) + "\n"
        for i, name in enumerate(names):
            assert name == "Rule.t" + sha256(f"{text}{i}\n".encode()).hexdigest(), (name, text)
        found.append((int(params), [(name, rows[int(type)], [rows[int(ctor)] for ctor in ctors])
                                    for name, (_, type, *ctors) in zip(names, types)]))
    return found
