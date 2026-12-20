import SummonDB.Metadata.Cache.Plan

namespace SummonDB.DAG

/-!
# Constraint-Aware Incremental Analysis

Extends the same fused `Transfer` and `Transfer.refresh` infrastructure to supplied
`TableConstraints` (catalog bounds, non-null columns, candidate keys, functional dependencies).
Soundness theorems explicitly require `cs.holds db`, keeping supplied catalog assumptions
strictly separated from unconditional `Analysis` derivations and statistical estimates.
-/

structure ConstrainedAnalysis (sources : Schemas) (cs : TableConstraints) (m : MultiRoot) where
  entries : List Analysis.Entry
  correct : entries = tabulate (Transfer.pair (Node.schema sources) (fusedFactsProperty cs).derive) m.graph

namespace ConstrainedAnalysis

def transfer (sources : Schemas) (cs : TableConstraints) : Transfer Analysis.Entry :=
  Transfer.pair (Node.schema sources) (fusedFactsProperty cs).derive

def build (sources : Schemas) (cs : TableConstraints) (m : MultiRoot) :
    ConstrainedAnalysis sources cs m :=
  ⟨tabulate (transfer sources cs) m.graph, rfl⟩

variable {sources : Schemas} {cs : TableConstraints} {m : MultiRoot}

instance : Subsingleton (ConstrainedAnalysis sources cs m) where
  allEq a b := by
    rcases a with ⟨_, rfl⟩
    rcases b with ⟨_, rfl⟩
    rfl

def refresh (a : ConstrainedAnalysis sources cs m) (u : MultiRoot) :
    ConstrainedAnalysis sources cs u :=
  ⟨Transfer.refresh (transfer sources cs) m.graph u.graph a.entries,
    Transfer.refresh_eq _ _ _ _ a.correct⟩

theorem refresh_eq (a : ConstrainedAnalysis sources cs m) (u : MultiRoot) :
    a.refresh u = build sources cs u := Subsingleton.elim _ _

def lookup (a : ConstrainedAnalysis sources cs m) (i : Nat) : Analysis.Entry :=
  read a.entries i

theorem lookup_eq (a : ConstrainedAnalysis sources cs m) (i : Nat) :
    a.lookup i = (read (tabulate (Node.schema sources) m.graph) i,
      read (tabulate (fusedFactsProperty cs).derive m.graph) i) := by
  rw [lookup, a.correct]
  exact Transfer.read_pair _ _ _ _

theorem lookup_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    (fusedFactsProperty cs).holds (a.lookup i).2 (read (tables db m.graph) i) := by
  rw [lookup_eq]
  exact (fusedFactsProperty cs).correct db hcs m.graph i

def validate (a : ConstrainedAnalysis sources cs m) : Option (List Schema) := do
  let schemas ← checkedSchemasFrom m.graph (a.entries.map Prod.fst)
  m.roots.mapM (read schemas)

theorem validate_eq (a : ConstrainedAnalysis sources cs m) : a.validate = m.validate sources := by
  unfold validate MultiRoot.validate checkedSchemas
  rw [a.correct, Transfer.map_pair_fst]

def schemaAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : Option Schema := (a.lookup i).1
def cardAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : CardBound := (a.lookup i).2.1
def widthAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : Option Nat := (a.lookup i).2.2.1
def predAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : Option Pred := (a.lookup i).2.2.2.1
def nodupAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : Bool := (a.lookup i).2.2.2.2.1
def relationalAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : RelationalFacts := (a.lookup i).2.2.2.2.2
def nonNullAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : NonNullCols := (a.relationalAt i).nonNull
def keysAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : KeySet := (a.relationalAt i).keys
def eqClassesAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : EqClasses := (a.relationalAt i).eqClasses
def fdsAt (a : ConstrainedAnalysis sources cs m) (i : Nat) : FDSet := (a.relationalAt i).fds

theorem cardAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    (a.cardAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).1

theorem widthAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    rowWidthProperty.holds (a.widthAt i) (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.1

theorem nonNullAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    (a.nonNullAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.2.2.2.1

theorem keysAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    (a.keysAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.2.2.2.2.1

theorem eqClassesAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    (a.eqClassesAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.2.2.2.2.2.1

theorem fdsAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    (a.fdsAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.2.2.2.2.2.2

/-- Certified join match bound using supplied `TableConstraints` (e.g., right-side PK/UNIQUE key). -/
def joinMatchBoundAt (a : ConstrainedAnalysis sources cs m) (leftIdx rightIdx : Nat) (p : Pred)
    (fetch : Option Nat := none) : MatchBound :=
  joinMatchBound (a.widthAt leftIdx) p (a.keysAt rightIdx) fetch

theorem joinMatchBoundAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db)
    (leftIdx rightIdx : Nat) (p : Pred) (fetch : Option Nat := none)
    (h : a.joinMatchBoundAt leftIdx rightIdx p fetch = .atMostOne) :
    ∀ x ∈ read (tables db m.graph) leftIdx,
      (limitRows fetch ((read (tables db m.graph) rightIdx).filter fun y => test p (x ++ y))).length ≤ 1 :=
  joinMatchBound_sound (a.widthAt_sound hcs leftIdx) (a.keysAt_sound hcs rightIdx) h

end ConstrainedAnalysis
end SummonDB.DAG
