import SummonDB.Metadata.Cache.Refresh
import SummonDB.Metadata.Cache.Reuse
import SummonDB.Metadata.Schema.Soundness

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

/-- Structural-reuse refresh generalizing common-suffix refresh to insertions,
replacements, compactions, and single-leaf edits with shifted indices. -/
def refreshReuse (a : Analysis sources m) (u : MultiRoot) : Analysis sources u :=
  ⟨tabulateReuse (transfer sources) a.entries u.graph (findReuseMap m.graph u.graph),
    tabulateReuse_eq (refRespecting_analysisTransfer sources TableConstraints.none)
      a.correct (findReuseMap_valid m.graph u.graph)⟩

theorem refreshReuse_eq (a : Analysis sources m) (u : MultiRoot) :
    a.refreshReuse u = build sources u := Subsingleton.elim _ _

theorem refreshReuse_eq_refresh (a : Analysis sources m) (u : MultiRoot) :
    a.refreshReuse u = a.refresh u := Subsingleton.elim _ _

/-- Count total, reused, and recomputed nodes when refreshing from `m` to `u` via `refreshReuse`. -/
def refreshReuseStats (m u : MultiRoot) : ReuseStats :=
  reuseStats (findReuseMap m.graph u.graph)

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

theorem lookup_schema_sound_of (a : Analysis sources m) (p : Property (Option Schema))
    (hderive : p.derive = Node.schema sources) {db : DB} (hdb : p.requires db) (i : Nat) :
    p.holds (a.lookup i).1 (read (tables db m.graph) i) := by
  rw [lookup_eq, ← hderive]
  exact p.correct db hdb m.graph i

/-- Cached schema soundness: a successful cached schema at any node describes its evaluated
table on every conforming database `db.Conforms sources`. -/
theorem lookup_schema_sound (a : Analysis sources m) {db : DB}
    (hdb : db.Conforms sources) (i : Nat) {s : Schema}
    (h : (a.lookup i).1 = some s) :
    (read (tables db m.graph) i).Conforms s :=
  a.lookup_schema_sound_of (schemaProperty sources) rfl hdb i s h

def validate (a : Analysis sources m) : Option (List Schema) := do
  let schemas ← checkedSchemasFrom m.graph (a.entries.map Prod.fst)
  m.roots.mapM (read schemas)

theorem validate_eq (a : Analysis sources m) : a.validate = m.validate sources := by
  unfold validate MultiRoot.validate checkedSchemas
  rw [a.correct, transfer, Transfer.map_pair_fst]

theorem validate_iff (a : Analysis sources m) (ss : List Schema) :
    a.validate = some ss ↔ m.validate sources = some ss := by
  rw [a.validate_eq]

theorem validate_refresh_eq (a : Analysis sources m) (u : MultiRoot) :
    (a.refresh u).validate = u.validate sources :=
  (a.refresh u).validate_eq

theorem validate_refreshReuse_eq (a : Analysis sources m) (u : MultiRoot) :
    (a.refreshReuse u).validate = u.validate sources :=
  (a.refreshReuse u).validate_eq

/-! ## Refresh Agreement Across Insertion, Replacement, Compaction, and Leaf Edits -/

/-- Refresh agreement after prepending/inserting `xs` above `m.graph` (indices shifted by `xs.length`). -/
theorem refresh_insert_lookup (a : Analysis sources m) (xs : Graph) (roots : List Nat) (i : Nat) :
    (a.refresh ⟨xs ++ m.graph, roots⟩).lookup (i + xs.length) = a.lookup i := by
  rw [refresh_eq, lookup, build, read_tabulate_append, lookup, a.correct]

/-- Refresh agreement after replacing `targetId` via `Expansion.rebuild` (with shifted indices
`b.translate p` and shared descendants unaffected by `targetId`). -/
theorem refresh_replace_unaffected (a : Analysis sources m) (r : Expansion)
    (targetId : NodeId) (hv : valid m.graph = true) (roots : List Nat)
    {p : Nat} (hp : p < m.graph.length)
    (hunaff : ∀ q, Reach m.graph p q → m.graph.length - 1 - q ≠ targetId) :
    let b := r.rebuild (some targetId) m.graph
    (a.refresh ⟨b.graph, roots⟩).lookup (b.translate p) = a.lookup p := by
  dsimp only
  rw [refresh_eq, lookup, build, lookup, a.correct]
  exact Expansion.rebuild_tabulate_unaffected
    (refRespecting_analysisTransfer sources TableConstraints.none)
    r targetId m.graph hv p hp hunaff

/-- Refresh agreement after dense compaction (`MultiRoot.compactChecked`), relating every
retained offset `p` to its compacted offset `q`. -/
theorem refresh_compact_lookup (a : Analysis sources m) {c : Compacted}
    (hc : m.compactChecked = some c) {p q : Nat} (hm : c.mapOffset p = some q) :
    (a.refresh c.plan).lookup q = a.lookup p := by
  rw [refresh_eq, lookup, build, lookup, a.correct]
  exact MultiRoot.compactChecked_tabulate
    (refRespecting_analysisTransfer sources TableConstraints.none) hc hm

/-- Refresh agreement on unaffected nodes after an equal-length edit (e.g., one leaf edit). -/
theorem refresh_leaf_edit_unaffected (a : Analysis sources m) (u : MultiRoot)
    (hlen : m.graph.length = u.graph.length) (hv : valid m.graph = true)
    (targets : List Nat)
    (hagree : ∀ p, p < m.graph.length → p ∉ targets → m.graph[p]? = u.graph[p]?)
    {p : Nat} (hp : p ∈ unaffectedNodes m.graph targets) :
    (a.refresh u).lookup p = a.lookup p := by
  rw [refresh_eq, lookup, build, lookup, a.correct]
  exact tabulate_congr_unaffected
    (refRespecting_analysisTransfer sources TableConstraints.none)
    hlen hv targets hagree hp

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

theorem schemaAt_sound (a : Analysis sources m) {db : DB}
    (hdb : db.Conforms sources) (i : Nat) {s : Schema}
    (h : a.schemaAt i = some s) :
    (read (tables db m.graph) i).Conforms s :=
  a.lookup_schema_sound hdb i h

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
