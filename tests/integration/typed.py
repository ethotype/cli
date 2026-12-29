"""Rules that bring types of their own, with libraries and proofs for them. Two suites in tests/lean use these."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import count
import json
import os
from pathlib import Path
import subprocess
import tempfile
import zlib

from formats import DAG, cid, library_block, model_block, proof_for, save_copy, text_blocks
import sources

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
-- Only the model reads code. A rule that uses it and needs the size of the contract asks it here.
def size (code : ByteArray) : Nat := code.size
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
namespace Twins
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
structure Writes (first last : Nat) : Prop where
  bound : first ≤ last
end Twins
open Twins in
def Twins (code : ByteArray) : Prop := Reads 1 code.size ∧ Writes code.size 9
""",
    # A type with data, which the statement is about, and a type that refers to itself.
    "Data": """import Plain
namespace Data
structure Payment where
  to : Nat
  amount : Nat
  memo : List UInt8
def Fee (p : Payment) : Nat := p.amount / 100
end Data
open Data in
def Data (code : ByteArray) : Prop :=
  ∀ p : Payment, p.amount ≤ code.size → Fee p ≤ p.amount ∧ p.memo.length = p.memo.length
""",
    "Walk": """import Plain
namespace Walk
inductive Path where
  | here : Path
  | step : Nat → Path → Path
def Path.length : Path → Nat
  | .here => 0
  | .step _ rest => rest.length + 1
end Walk
open Walk in
def Walk (code : ByteArray) : Prop := ∀ p : Path, p.length ≤ p.length + Plain.size code
""",
    # Two types that refer to each other, and one that is inside another type.
    "Mutual": """import Plain
namespace Mutual
mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | next : ∀ n, Odd n → Even (n + 1)
inductive Odd : Nat → Prop where
  | next : ∀ n, Even n → Odd (n + 1)
end
end Mutual
open Mutual in
def Mutual (code : ByteArray) : Prop := Even (Plain.size code) ∨ Odd (Plain.size code)
""",
    "Nested": """import Plain
namespace Nested
inductive Tree where
  | node : Nat → List Tree → Tree
end Nested
open Nested in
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
namespace Chain
{CHAIN}
end Chain
open Chain in
def Chain (code : ByteArray) : Prop := ∀ d : Dd, d.val.val.val.val ≤ d.val.val.val.val + code.size
""",
    # A type with the shape of a type of the model, and that one beside it.
    "Reach": """import Plain
namespace Reach
structure Reads (low high : Nat) : Prop where
  ordered : low ≤ high
end Reach
open Reach in
def Reach (code : ByteArray) : Prop := Reads (Plain.size code) 9 ∧ Plain.Close code
""",
    # A type with a field of each of two types with one shape, one of them inside a definition too.
    "Moves": f"""import Plain
namespace Moves
{MOVE}
end Moves
open Moves in
def Moves (code : ByteArray) : Prop := Nonempty Move ∧ Plain.Sized code 3
""",
    # And a rule that goes on into both of these fields.
    "Into": f"""import Plain
namespace Into
{MOVE}
end Into
open Into in
def Into (code : ByteArray) : Prop := ∀ m : Move, m.source.slot < m.goal.place + code.size
""",
    # What a rule cannot bring: a type with universe parameters. And no rule is about anything but a ByteArray.
    "Poly": """import Plain
structure Box (α : Type u) where
  value : α
def Poly (code : ByteArray) : Prop := ∀ b : Box Nat, b.value = code.size
""",
    "Words": """structure Sized (code : String) : Prop where
  three : code.length = 3
def Words (code : String) : Prop := Sized code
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
    # A library that needs no type of the rule.
    "Bare": """import Plain
theorem Lib.sized (code : ByteArray) (n : Nat) (h : code.size = n) : Plain.Sized code n := h
""",
    # Libraries about the types of a rule as its own file declares them.
    "Pay": """import Data
theorem Pay.fair (code : ByteArray) (p : Data.Payment) (_ : p.amount ≤ code.size) :
    Data.Fee p ≤ p.amount ∧ p.memo.length = p.memo.length := ⟨Nat.div_le_self _ _, rfl⟩
""",
    # This one needs nothing of the model.
    "Way": """import Walk
theorem Way.walk (code : ByteArray) (p : Walk.Path) : p.length ≤ p.length + code.size := Nat.le_add_right _ _
""",
    "Par": """import Mutual
open Mutual
theorem Par.odd : Odd 3 := .next _ (.next _ (.next _ .zero))
theorem Par.three (code : ByteArray) (h : code.size = 3) : Even code.size ∨ Odd code.size := .inr (h ▸ odd)
""",
    "Pair": """import Twins
theorem Pair.both (code : ByteArray) (h : code.size = 3) : Twins.Reads 1 code.size ∧ Twins.Writes code.size 9 :=
  ⟨⟨h ▸ by decide⟩, ⟨h ▸ by decide⟩⟩
""",
    "Wood": """import Nested
theorem Wood.same (code : ByteArray) (t : Nested.Tree) : t = t ∨ code.size = 0 := .inl rfl
""",
    "Links": """import Chain
theorem Links.all (code : ByteArray) (d : Chain.Dd) : d.val.val.val.val ≤ d.val.val.val.val + code.size :=
  Nat.le_add_right _ _
""",
    "Steps": """import Moves
theorem Steps.some : Nonempty Moves.Move := ⟨⟨⟨0⟩, ⟨0⟩, by decide⟩⟩
""",
    # The rule goes on into two fields, whose types have one shape. Here they are two types, as in its own file.
    "Strides": """import Into
theorem Strides.into (code : ByteArray) (h : code.size = 3) (m : Into.Move) :
    m.source.slot < m.goal.place + code.size := by
  have apart := m.apart
  simp only [Into.Goal.next] at apart
  omega
""",
    # The author's name for the type of the rule comes after that of the model's type in the alphabet.
    "Touch": """import Plain
structure Touch.Reads (low high : Nat) : Prop where
  ordered : low ≤ high
theorem Touch.reads (low high : Nat) (h : Plain.Near low high) : Touch.Reads low high := ⟨h.ordered⟩
theorem Touch.close (code : ByteArray) (h : code.size = 3) : Plain.Close code := ⟨h ▸ by decide⟩
""",
    # A library that is for no rule has its types under its own names, also one with the shape of a rule's type.
    "Early": """import Plain
structure Early.Reads (low high : Nat) : Prop where
  ordered : low ≤ high
theorem Early.reads (code : ByteArray) (h : code.size = 3) : Early.Reads code.size 9 := ⟨h ▸ by decide⟩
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
# A proof about a contract of its own, which has its name in lowercase: the rule, the bytes, and what stands in the file
# after the imports. The types of Lemmas have the shapes of those of the rules, and are other types to Lean.
PROOFS = {
    "Pass": ("Three", "three", """theorem Pass.holds : Three Pass.code :=
  ⟨(Lib.fits Pass.code 3 rfl (by decide)).sized, (Lib.fits Pass.code 3 rfl (by decide)).small⟩
"""),
    "Fail": ("Three", "two", """theorem Fail.breaks : ¬ Three Fail.code :=
  fun fits => Lib.other _ 3 2 rfl (by decide) ⟨fits.sized, fits.small⟩
"""),
    # This one has a theorem of its own about the type of the library.
    "Upper": ("Three", "three", """theorem Top.three (code : ByteArray) (h : code.size = 3) : Lib.Fits code 3 :=
  ⟨(Lib.fits code 3 h (by decide)).sized, Lib.small code 3 (Lib.fits code 3 h (by decide))⟩
theorem Upper.holds : Three Upper.code := ⟨(Top.three Upper.code rfl).sized, Lib.small _ _ (Top.three Upper.code rfl)⟩
"""),
    "Fourth": ("Four", "four", "theorem Fourth.holds : Four Fourth.code := ⟨(Lib.fits Fourth.code 4 rfl (by decide)).sized, show 4 < 10 by decide⟩\n"),
    "Owner": ("Owned", "three", """theorem Owner.decided (owner expected : Nat) :
    Owned Owner.code owner expected ↔ Lib.same owner expected = true :=
  ⟨fun held => (Lib.held _ rfl _ _).mp ⟨held.sized, held.same⟩, fun eq =>
    have held := (Lib.held _ rfl _ _).mpr eq
    ⟨held.sized, held.same⟩⟩
"""),
    # A one-way proof, for owners below 100.
    "Some": ("Owned", "three", """theorem Some.holds (owner expected : Nat) (h : owner = expected ∧ owner < 100) :
    Owned Some.code owner expected := ⟨Lib.sized _ _ rfl, h.1⟩
"""),
    # The proof builds the value itself, with the author's name for the constructor.
    "Built": ("Three", "three", "theorem Built.holds : Three Built.code := Fits.mk (Lib.sized _ 3 rfl) (show 3 < 10 by decide)\n"),
    "Paid": ("Data", "three", "theorem Paid.holds : Data Paid.code := Pay.fair _\n"),
    "Walked": ("Walk", "three", "theorem Walked.holds : Walk Walked.code := Way.walk _\n"),
    "Paired": ("Mutual", "three", "theorem Paired.holds : Mutual Paired.code := Par.three _ rfl\n"),
    # The rule has one type for both of the author's.
    "Twinned": ("Twins", "three", "theorem Twinned.holds : Twins Twinned.code := Pair.both _ rfl\n"),
    "Grown": ("Nested", "three", "theorem Grown.holds : Nested Grown.code := Wood.same _\n"),
    # The types depend on one another. Each is found by its shape, whatever the order of their hashes.
    "Linked": ("Chain", "three", """theorem Above.all (code : ByteArray) (d : Chain.Dd) :
    d.val.val.val.val ≤ d.val.val.val.val + code.size := Links.all code d
theorem Linked.holds : Chain Linked.code := Above.all _
"""),
    "Touched": ("Reach", "three", """theorem Touched.holds : Reach Touched.code :=
  ⟨⟨(Touch.reads _ _ (Touch.close _ rfl)).ordered⟩, Touch.close _ rfl⟩
"""),
    # A type below with a name of its own keeps it, and the type of the rule is another one.
    "Latest": ("Reach", "three", """theorem Latest.holds : Reach Latest.code :=
  ⟨⟨(Early.reads _ rfl).ordered⟩, ⟨(Early.reads _ rfl).ordered⟩⟩
"""),
    "Moved": ("Moves", "three", "theorem Moved.holds : Moves Moved.code := ⟨Steps.some, rfl⟩\n"),
    "Strode": ("Into", "three", "theorem Strode.holds : Into Strode.code := Strides.into _ rfl\n"),
}
CODES = {"three": "60f400", "two": "60f4", "four": "60f40000"}
RULES = ("Three", "Drei", "Tre", "Swapped", "Retyped", "Four", "Data", "Walk", "Mutual", "Nested", "Twins", "Mixed",
         "Bunt", "Chain", "Reach", "Moves", "Into", "Owned")
INPUTS = {"Owned": ("wallet:owner", "wallet:expected")}
# A project: its library and its proofs. Its rules are those that the proofs are about.
PROJECTS = {
    "lemmas": (["Lemmas"], ("Pass", "Fail", "Upper", "Fourth", "Owner", "Some")),
    "bare": (["Bare"], ("Built",)),
    "kinds": (["Pay", "Way", "Par", "Pair", "Wood", "Links", "Steps", "Strides", "Touch"],
              ("Paid", "Walked", "Paired", "Twinned", "Grown", "Linked", "Touched", "Moved", "Strode")),
    # The library of nobody's rule, and a project that has it by its CID.
    "early": (["Early"], ()),
}
HOME = None


def run(*args, cwd, status=(0,), settings=None, program=(ETHOTYPE,)):
    # No test asks anyone for a block. What a copy lacks is in no cache, and no gateway answers here. The user
    # of these tests has a home of their own, so the layers that a check keeps are those of this test alone.
    env = dict(os.environ, **LEAN, HOME=str(HOME), TMPDIR=str(HOME.parent / "tmp"),
               XDG_CACHE_HOME=str(Path(cwd) / "cache"), ETHOTYPE_GATEWAYS="none")
    for name in ("IPFS_PATH", "ETHOTYPE_BLOCKS", "ETHOTYPE_NO_CACHE"):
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
    """A model, or a library on a layer, as its blocks. A model without a text has no parts."""

    def __init__(self, text, base=None):
        self.text, self.blocks = text, text_blocks(text) if text else []
        self.listed = library_block(base.cid, self.blocks) if base else model_block(self.blocks)
        self.cid = cid(self.listed, DAG)

    def files(self):
        return {self.cid: self.listed, **{cid(block): block for block in self.blocks}}


class World:
    """The model of the rules, and copies of them as ethotype fetch saves them, with blocks that a wallet finds."""

    def __init__(self, work, text):
        self.work, self.model, self.numbers = work, Layer(text), count(1)

    def copy(self, table, *libraries):
        folder = self.work / f"copy{next(self.numbers)}"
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
    done = run("check", "rule", code, "--proof", proof_for(folder, proof), *more, cwd=folder, status=(status,), settings=settings)
    said = done.stdout + done.stderr
    assert done.stdout.startswith(verdict) and reason in said, (verdict, reason, done.stdout, done.stderr[-800:])


def build(folder, library=None, proofs=(), rules=None, status=(0,), settings=None, model=("Plain",)):
    """A project on the model Plain with this library, with a contract for each of these proofs. Without rules it has
    those of the proofs. The model can be its CID, and then files import it as Model."""
    rules = [PROOFS[name][0] for name in proofs] if rules is None else rules
    modules = library if isinstance(library, list) else [] if library is None else ["Library"]
    texts = dict(SOURCES)
    for name in proofs:
        rule, _, text = PROOFS[name]
        imports = "".join(f"import {module}\n" for module in (rule, *modules, f"Ethotype.{name}"))
        texts[name] = imports + text
    if isinstance(model, str):
        texts = {name: text.replace("import Plain\n", "import Model\n") for name, text in texts.items() if name != "Plain"}

    def builder(*args, cwd, status):
        return run(*args, cwd=cwd, status=status, settings=settings)
    return sources.build(builder, folder, texts, model if isinstance(model, str) else list(model), library,
                         {name.lower(): [name, *INPUTS.get(name, ())] for name in rules},
                         {name.lower(): (CODES[PROOFS[name][1]], name) for name in proofs}, status)


def named(work, name, proof, library, code=None):
    """The rows of a proof for another library or contract, as NAME.proof. Returns the block as a file."""
    head, *rows = proof.decode().split("\n")
    version, claim, rule, size, digest, _, *rest = head.split(" ")
    if code is not None:
        size, digest = len(code), sha256(code).hexdigest()
    text = "\n".join([" ".join([version, claim, rule, str(size), digest, library.cid, *rest]), *rows])
    (work / f"{name}.proof").write_text(text)
    path = work / f"{name}.zlib"
    path.write_bytes(zlib.compress(text.encode(), 9))
    return path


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
