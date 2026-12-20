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

/-- Structural-reuse refresh for `ConstrainedAnalysis`, generalizing common-suffix refresh
to insertions, replacements, compactions, and single-leaf edits with shifted indices. -/
def refreshReuse (a : ConstrainedAnalysis sources cs m) (u : MultiRoot) :
    ConstrainedAnalysis sources cs u :=
  ⟨tabulateReuse (transfer sources cs) a.entries u.graph (findReuseMap m.graph u.graph),
    tabulateReuse_eq (refRespecting_analysisTransfer sources cs)
      a.correct (findReuseMap_valid m.graph u.graph)⟩

theorem refreshReuse_eq (a : ConstrainedAnalysis sources cs m) (u : MultiRoot) :
    a.refreshReuse u = build sources cs u := Subsingleton.elim _ _

theorem refreshReuse_eq_refresh (a : ConstrainedAnalysis sources cs m) (u : MultiRoot) :
    a.refreshReuse u = a.refresh u := Subsingleton.elim _ _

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

theorem lookup_schema_sound_of (a : ConstrainedAnalysis sources cs m)
    (p : Property (Option Schema)) (hderive : p.derive = Node.schema sources)
    {db : DB} (hdb : p.requires db) (i : Nat) :
    p.holds (a.lookup i).1 (read (tables db m.graph) i) := by
  rw [lookup_eq, ← hderive]
  exact p.correct db hdb m.graph i

/-- Cached schema soundness for `ConstrainedAnalysis`: a successful cached schema at any node
describes its evaluated table on every conforming database `db.Conforms sources`. -/
theorem lookup_schema_sound (a : ConstrainedAnalysis sources cs m) {db : DB}
    (hdb : db.Conforms sources) (i : Nat) {s : Schema}
    (h : (a.lookup i).1 = some s) :
    (read (tables db m.graph) i).Conforms s :=
  a.lookup_schema_sound_of (schemaProperty sources) rfl hdb i s h

def validate (a : ConstrainedAnalysis sources cs m) : Option (List Schema) := do
  let schemas ← checkedSchemasFrom m.graph (a.entries.map Prod.fst)
  m.roots.mapM (read schemas)

theorem validate_eq (a : ConstrainedAnalysis sources cs m) : a.validate = m.validate sources := by
  unfold validate MultiRoot.validate checkedSchemas
  rw [a.correct, Transfer.map_pair_fst]

theorem validate_iff (a : ConstrainedAnalysis sources cs m) (ss : List Schema) :
    a.validate = some ss ↔ m.validate sources = some ss := by
  rw [a.validate_eq]

theorem validate_refresh_eq (a : ConstrainedAnalysis sources cs m) (u : MultiRoot) :
    (a.refresh u).validate = u.validate sources :=
  (a.refresh u).validate_eq

theorem validate_refreshReuse_eq (a : ConstrainedAnalysis sources cs m) (u : MultiRoot) :
    (a.refreshReuse u).validate = u.validate sources :=
  (a.refreshReuse u).validate_eq

theorem refresh_insert_lookup (a : ConstrainedAnalysis sources cs m)
    (xs : Graph) (roots : List Nat) (i : Nat) :
    (a.refresh ⟨xs ++ m.graph, roots⟩).lookup (i + xs.length) = a.lookup i := by
  rw [refresh_eq, lookup, build, read_tabulate_append, lookup, a.correct]; rfl

theorem refresh_replace_unaffected (a : ConstrainedAnalysis sources cs m) (r : Expansion)
    (targetId : NodeId) (hv : valid m.graph = true) (roots : List Nat)
    {p : Nat} (hp : p < m.graph.length)
    (hunaff : ∀ q, Reach m.graph p q → m.graph.length - 1 - q ≠ targetId) :
    let b := r.rebuild (some targetId) m.graph
    (a.refresh ⟨b.graph, roots⟩).lookup (b.translate p) = a.lookup p := by
  dsimp only
  rw [refresh_eq, lookup, build, lookup, a.correct]
  exact Expansion.rebuild_tabulate_unaffected
    (refRespecting_analysisTransfer sources cs)
    r targetId m.graph hv p hp hunaff

theorem refresh_compact_lookup (a : ConstrainedAnalysis sources cs m) {c : Compacted}
    (hc : m.compactChecked = some c) {p q : Nat} (hm : c.mapOffset p = some q) :
    (a.refresh c.plan).lookup q = a.lookup p := by
  rw [refresh_eq, lookup, build, lookup, a.correct]
  exact MultiRoot.compactChecked_tabulate
    (refRespecting_analysisTransfer sources cs) hc hm

theorem refresh_leaf_edit_unaffected (a : ConstrainedAnalysis sources cs m) (u : MultiRoot)
    (hlen : m.graph.length = u.graph.length) (hv : valid m.graph = true)
    (targets : List Nat)
    (hagree : ∀ p, p < m.graph.length → p ∉ targets → m.graph[p]? = u.graph[p]?)
    {p : Nat} (hp : p ∈ unaffectedNodes m.graph targets) :
    (a.refresh u).lookup p = a.lookup p := by
  rw [refresh_eq, lookup, build, lookup, a.correct]
  exact tabulate_congr_unaffected
    (refRespecting_analysisTransfer sources cs)
    hlen hv targets hagree hp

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

theorem schemaAt_eq (a : ConstrainedAnalysis sources cs m) (i : Nat) :
    a.schemaAt i = read (tabulate (Node.schema sources) m.graph) i :=
  congrArg Prod.fst (a.lookup_eq i)

theorem schemaAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB}
    (hdb : db.Conforms sources) (i : Nat) {s : Schema}
    (h : a.schemaAt i = some s) :
    (read (tables db m.graph) i).Conforms s :=
  a.lookup_schema_sound hdb i h

theorem cardAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    (a.cardAt i).holds (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).1

theorem widthAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    rowWidthProperty.holds (a.widthAt i) (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.1

theorem predAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    rowPredProperty.holds (a.predAt i) (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.2.1

theorem nodupAt_sound (a : ConstrainedAnalysis sources cs m) {db : DB} (hcs : cs.holds db) (i : Nat) :
    nodupTableProperty.holds (a.nodupAt i) (read (tables db m.graph) i) :=
  (a.lookup_sound hcs i).2.2.2.1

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
