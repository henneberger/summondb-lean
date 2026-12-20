import SummonDB.Metadata.Cache.Refresh
import SummonDB.Metadata.Properties.Fused
import SummonDB.Metadata.Schema.Transport

namespace SummonDB.DAG

namespace Analysis

abbrev Entry := Option Schema × FusedFacts

def facts : Property FusedFacts := fusedFactsProperty TableConstraints.none

def transfer (sources : Schemas) : Transfer Entry :=
  Transfer.pair (Node.schema sources) facts.derive

end Analysis

structure Analysis (sources : Schemas) (m : MultiRoot) where
  entries : List Analysis.Entry
  correct : entries = tabulate (Analysis.transfer sources) m.graph

namespace Analysis

def build (sources : Schemas) (m : MultiRoot) : Analysis sources m :=
  ⟨tabulate (transfer sources) m.graph, rfl⟩

variable {sources : Schemas} {m : MultiRoot}

instance : Subsingleton (Analysis sources m) where
  allEq a b := by
    rcases a with ⟨_, rfl⟩
    rcases b with ⟨_, rfl⟩
    rfl

def refresh (a : Analysis sources m) (u : MultiRoot) : Analysis sources u :=
  ⟨Transfer.refresh (transfer sources) m.graph u.graph a.entries,
    Transfer.refresh_eq _ _ _ _ a.correct⟩

theorem refresh_eq (a : Analysis sources m) (u : MultiRoot) :
    a.refresh u = build sources u := Subsingleton.elim _ _

def lookup (a : Analysis sources m) (i : Nat) : Entry := read a.entries i

theorem lookup_eq (a : Analysis sources m) (i : Nat) :
    a.lookup i = (read (tabulate (Node.schema sources) m.graph) i,
      read (tabulate facts.derive m.graph) i) := by
  rw [lookup, a.correct]
  exact Transfer.read_pair _ _ _ _

theorem lookup_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    facts.holds (a.lookup i).2 (read (tables db m.graph) i) := by
  rw [lookup_eq]
  exact facts.correct db (TableConstraints.holds_none db) m.graph i

def validate (a : Analysis sources m) : Option (List Schema) := do
  let schemas ← checkedSchemasFrom m.graph (a.entries.map Prod.fst)
  m.roots.mapM (read schemas)

theorem validate_eq (a : Analysis sources m) : a.validate = m.validate sources := by
  unfold validate MultiRoot.validate checkedSchemas
  rw [a.correct, transfer, Transfer.map_pair_fst]

/-! ## Named Consumer Lookup API & Soundness Theorems -/

def schemaAt (a : Analysis sources m) (i : Nat) : Option Schema := (a.lookup i).1
def cardAt (a : Analysis sources m) (i : Nat) : CardBound := (a.lookup i).2.1
def widthAt (a : Analysis sources m) (i : Nat) : Option Nat := (a.lookup i).2.2.1
def predAt (a : Analysis sources m) (i : Nat) : Option Pred := (a.lookup i).2.2.2.1
def nodupAt (a : Analysis sources m) (i : Nat) : Bool := (a.lookup i).2.2.2.2.1
def relationalAt (a : Analysis sources m) (i : Nat) : RelationalFacts := (a.lookup i).2.2.2.2.2
def nonNullAt (a : Analysis sources m) (i : Nat) : NonNullCols := (a.relationalAt i).nonNull
def keysAt (a : Analysis sources m) (i : Nat) : KeySet := (a.relationalAt i).keys
def eqClassesAt (a : Analysis sources m) (i : Nat) : EqClasses := (a.relationalAt i).eqClasses
def fdsAt (a : Analysis sources m) (i : Nat) : FDSet := (a.relationalAt i).fds

theorem schemaAt_eq (a : Analysis sources m) (i : Nat) :
    a.schemaAt i = read (tabulate (Node.schema sources) m.graph) i :=
  congrArg Prod.fst (a.lookup_eq i)

theorem cardAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    (a.cardAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound db i).1

theorem widthAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    rowWidthProperty.holds (a.widthAt i) (read (tables db m.graph) i) :=
  (a.lookup_sound db i).2.1

theorem predAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    rowPredProperty.holds (a.predAt i) (read (tables db m.graph) i) :=
  (a.lookup_sound db i).2.2.1

theorem nodupAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    nodupTableProperty.holds (a.nodupAt i) (read (tables db m.graph) i) :=
  (a.lookup_sound db i).2.2.2.1

theorem nonNullAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    (a.nonNullAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound db i).2.2.2.2.1

theorem keysAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    (a.keysAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound db i).2.2.2.2.2.1

theorem eqClassesAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    (a.eqClassesAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound db i).2.2.2.2.2.2.1

theorem fdsAt_sound (a : Analysis sources m) (db : DB) (i : Nat) :
    (a.fdsAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound db i).2.2.2.2.2.2.2

/-- Certified join match bound between two DAG node offsets `leftIdx` and `rightIdx`
(unconditional multiplicity evidence for join rules). -/
def joinMatchBoundAt (a : Analysis sources m) (leftIdx rightIdx : Nat) (p : Pred)
    (fetch : Option Nat := none) : MatchBound :=
  joinMatchBound (a.widthAt leftIdx) p (a.keysAt rightIdx) fetch

theorem joinMatchBoundAt_sound (a : Analysis sources m) (db : DB)
    (leftIdx rightIdx : Nat) (p : Pred) (fetch : Option Nat := none)
    (h : a.joinMatchBoundAt leftIdx rightIdx p fetch = .atMostOne) :
    ∀ x ∈ read (tables db m.graph) leftIdx,
      (limitRows fetch ((read (tables db m.graph) rightIdx).filter fun y => test p (x ++ y))).length ≤ 1 :=
  joinMatchBound_sound (a.widthAt_sound db leftIdx) (a.keysAt_sound db rightIdx) h

end Analysis
end SummonDB.DAG
