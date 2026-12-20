import SummonDB.Metadata.Cardinality.Basic
import SummonDB.Metadata.Cardinality.Join
import SummonDB.Metadata.Cardinality.Other

namespace SummonDB.DAG
open CardinalityLemmas
/-- Master per-node soundness theorem for `Node.cardBound`. -/
theorem Node.cardBound_sound (tb : TableBounds) (db : DB) (hdb : tb.holds db)
    (a : Nat → CardBound) (b : Nat → Table) (hab : ∀ i, (a i).holds (b i)) (n : Node) :
    (Node.cardBound tb a n).holds (n.exec db b) := by
  cases n with
  | scan name => exact hdb name
  | values _ rows => exact CardBound.holds_exact rows
  | tableFunctionScan fn =>
    cases fn with
    | search q t =>
      refine ⟨?_, fun u hu => ?_⟩
      · simp [Node.cardBound, Node.exec, TableFunction.run, SearchQuery.asRows, SearchQuery.count_eq, TableFunction.size, CardBound.exact]
      · simp only [Node.cardBound, CardBound.exact, Option.some.injEq] at hu
        subst hu
        simp [Node.exec, TableFunction.run, SearchQuery.asRows, SearchQuery.count_eq, TableFunction.size]
    | series x y d =>
      refine ⟨?_, fun u hu => ?_⟩
      · simp [Node.cardBound, Node.exec, TableFunction.run, CardBound.exact]
      · simp only [Node.cardBound, CardBound.exact, Option.some.injEq] at hu
        subst hu
        simp [Node.exec, TableFunction.run]
  | filter p i => exact filterCardBound_sound p (hab i)
  | project es i =>
    have hlen : ((b i).map (SummonDB.project es)).length = (b i).length := List.length_map ..
    exact ⟨hlen ▸ (hab i).1, fun u hu => hlen ▸ (hab i).2 u hu⟩
  | «calc» p es i =>
    have h := filterCardBound_sound p (hab i)
    have hlen : (((b i).filter (test p)).map (SummonDB.project es)).length =
        ((b i).filter (test p)).length := List.length_map ..
    exact ⟨hlen ▸ h.1, fun u hu => hlen ▸ h.2 u hu⟩
  | join k p i j => exact joinCardBound_sound k p none (hab i) (hab j)
  | correlate k p fetch i j => exact joinCardBound_sound k p fetch (hab i) (hab j)
  | aggregate spec i => exact aggregateCardBound_sound spec (hab i)
  | sort keys off fetch i => exact sortCardBound_sound keys off fetch (hab i)
  | window spec i =>
    have hlen := length_window_run spec (b i)
    exact ⟨hlen ▸ (hab i).1, fun u hu => hlen ▸ (hab i).2 u hu⟩
  | union all i j => exact unionCardBound_sound all (hab i) (hab j)
  | intersect all i j => exact intersectCardBound_sound all (hab i) (hab j)
  | minus all i j => exact minusCardBound_sound all (hab i) (hab j)
  | exchange _ i => exact hab i
  | sortExchange _ keys i =>
    have hlen := (orderRows_perm keys (b i)).length_eq
    exact ⟨hlen ▸ (hab i).1, fun u hu => hlen ▸ (hab i).2 u hu⟩
  | tableSpool i => exact hab i
  | uncollect c ord i =>
    simp only [Node.cardBound, Node.exec]
    split
    · rename_i hi0
      have hiu : (a i).upper = some 0 := by simpa using hi0
      have hnil : b i = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((hab i).2 0 hiu))
      rw [hnil]; exact CardBound.holds_exact []
    · exact CardBound.holds_unknown _
  | snapshot _ _ _ i =>
    exact ⟨Nat.zero_le _, fun u hu => Nat.le_trans (List.length_filter_le _ _) ((hab i).2 u hu)⟩
  | repeatUnion spec i j => exact repeatUnionCardBound_sound spec (hab i) (hab j)
  | matchRows ps i =>
    cases ps with
    | nil =>
      simp only [Node.exec, matchSequence_nil]
      exact CardBound.holds_exact []
    | cons p ps =>
      exact ⟨Nat.zero_le _, fun u hu =>
        Nat.le_trans (matchSequence_length_le _ (b i)) ((hab i).2 u hu)⟩
  | asofJoin spec i j => exact asofCardBound_sound spec (hab i) (hab j)
  | tableModify name op i => exact tableModifyCardBound_sound op (hdb name) (hab i)

/-! ## `Property` Instance and DAG Lifting -/

/-- Certified cardinality-bound `Property` parameterized by explicit `TableBounds`. -/
def cardProperty (tb : TableBounds := TableBounds.none) : Property CardBound where
  derive := Node.cardBound tb
  holds := CardBound.holds
  requires := tb.holds
  empty := CardBound.holds_default []
  sound := Node.cardBound_sound tb

/-- Tabulate certified cardinality bounds for every node in a relational DAG. -/
def cardBounds (tb : TableBounds := TableBounds.none) (g : Graph) : List CardBound :=
  tabulate (Node.cardBound tb) g

/-- Certified cardinality bound of the root node (offset 0) of a relational DAG. -/
def graphCardBound (tb : TableBounds := TableBounds.none) (g : Graph) : CardBound :=
  read (cardBounds tb g) 0

/-- DAG lifting: every node's derived bound holds on its materialized table. -/
theorem cardBounds_sound (tb : TableBounds) (db : DB) (h : tb.holds db) (g : Graph) (i : Nat) :
    (read (cardBounds tb g) i).holds (read (tables db g) i) :=
  (cardProperty tb).correct db h g i

/-- Root DAG lifting under explicit `TableBounds` assumptions. -/
theorem graphCardBound_sound (tb : TableBounds) (db : DB) (h : tb.holds db) (g : Graph) :
    (graphCardBound tb g).holds (eval db g) :=
  cardBounds_sound tb db h g 0

/-- Unconditional DAG lifting with no database assumptions (`TableBounds.none`). -/
theorem graphCardBound_unconditional (db : DB) (g : Graph) :
    (graphCardBound TableBounds.none g).holds (eval db g) :=
  graphCardBound_sound TableBounds.none db (TableBounds.holds_none db) g

/-! ## Proof-Producing Queries for Rule Authors -/

theorem eval_eq_nil_of_isEmpty {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (he : (graphCardBound tb g).isEmpty = true) : eval db g = [] :=
  CardBound.eq_nil_of_isEmpty he (graphCardBound_sound tb db h g)

theorem eval_ne_nil_of_isNonEmpty {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (hne : (graphCardBound tb g).isNonEmpty = true) : eval db g ≠ [] :=
  CardBound.ne_nil_of_isNonEmpty hne (graphCardBound_sound tb db h g)

theorem eval_length_le_one_of_atMostOne {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (h1 : (graphCardBound tb g).atMostOne = true) : (eval db g).length ≤ 1 :=
  CardBound.length_le_one_of_atMostOne h1 (graphCardBound_sound tb db h g)

theorem eval_length_eq_one_of_isSingleton {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (hs : (graphCardBound tb g).isSingleton = true) : (eval db g).length = 1 :=
  CardBound.length_eq_one_of_isSingleton hs (graphCardBound_sound tb db h g)

theorem eval_length_eq_of_exact? {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph} {n : Nat}
    (he : (graphCardBound tb g).exact? = some n) : (eval db g).length = n :=
  CardBound.length_eq_of_exact? he (graphCardBound_sound tb db h g)

end SummonDB.DAG
