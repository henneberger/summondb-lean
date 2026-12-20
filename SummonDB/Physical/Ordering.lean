import SummonDB.Physical.Join.Ordering
import SummonDB.Physical.Access.IndexScan
import SummonDB.Physical.Aggregate.Streaming
import SummonDB.Metadata.Properties.Core

namespace SummonDB.Physical

/-!
## Observable Order Preservation, Interesting Orders, and Certified `orderProperty`

Covers:
- `SortedBy keys t`: exact pairwise non-decreasing order under `compareRows`.
- Order preservation theorems for `filter`, `EquiIndex.pointScan`, `limitRows`,
  `joinRows .semi`, `joinRows .anti`, and `joinRows (.left w)`.
- Certified `DAG.Property` (`orderProperty`) propagating guaranteed sort order through
  order-preserving relational operators in a multi-root DAG.
- `orderSatisfiesGrouping`: recognizes when an input sort order satisfies a `Grouping`
  specification's column keys (enabling streaming ordered aggregation).
-/

/-- A table is sorted according to `keys` when every earlier row is `≤` every later row. -/
def SortedBy (keys : List SortKey) (t : Table) : Prop :=
  t.Pairwise fun a b => compareRows a b keys != .gt

theorem sortedBy_nil (keys : List SortKey) : SortedBy keys [] := .nil

theorem sortedBy_empty_keys (t : Table) : SortedBy [] t := by
  unfold SortedBy
  exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => by simp [compareRows]

theorem filter_preserves_sortedBy (keys : List SortKey) (p : Row → Bool) (t : Table)
    (h : SortedBy keys t) : SortedBy keys (t.filter p) :=
  h.filter p

theorem take_preserves_sortedBy (keys : List SortKey) (n : Nat) (t : Table)
    (h : SortedBy keys t) : SortedBy keys (t.take n) :=
  h.sublist (List.take_sublist n t)

theorem drop_preserves_sortedBy (keys : List SortKey) (n : Nat) (t : Table)
    (h : SortedBy keys t) : SortedBy keys (t.drop n) :=
  h.sublist (List.drop_sublist n t)

theorem limitRows_preserves_sortedBy (keys : List SortKey) (fetch : Option Nat) (t : Table)
    (h : SortedBy keys t) : SortedBy keys (limitRows fetch t) := by
  cases fetch with
  | none => exact h
  | some n => exact take_preserves_sortedBy keys n t h

theorem pointScan_preserves_sortedBy (idx : EquiIndex) (p : Pred) (t : Table)
    (keys : List SortKey)
    (hCols : idx.cols = (extractPointLookup p).cols)
    (hIdx : idx.Matches t)
    (hSorted : SortedBy keys t) :
    SortedBy keys (idx.pointScan (extractPointLookup p)) := by
  rw [idx.pointScan_extract_eq_filter p t hCols hIdx]
  exact filter_preserves_sortedBy keys (test p) t hSorted

theorem semiJoin_preserves_sortedBy (keys : List SortKey) (p : Pred) (left right : Table)
    (hSorted : SortedBy keys left) :
    SortedBy keys (joinRows .semi p left right) :=
  filter_preserves_sortedBy keys _ left hSorted

theorem antiJoin_preserves_sortedBy (keys : List SortKey) (p : Pred) (left right : Table)
    (hSorted : SortedBy keys left) :
    SortedBy keys (joinRows .anti p left right) :=
  filter_preserves_sortedBy keys _ left hSorted

theorem leftJoin_preserves_sortedBy (keys : List SortKey) (w : Nat) (p : Pred)
    (left right : Table) (leftWidth : Nat)
    (hWidth : ∀ a ∈ left, a.length = leftWidth)
    (hKeys : ∀ k ∈ keys, k.col < leftWidth)
    (hSorted : SortedBy keys left) :
    SortedBy keys (joinRows (.left w) p left right) := by
  unfold SortedBy at hSorted ⊢
  unfold joinRows limitRows
  induction left with
  | nil => exact .nil
  | cons a as ih =>
    rw [List.pairwise_cons] at hSorted
    rcases hSorted with ⟨hHead, hTail⟩
    have haLen : a.length = leftWidth := hWidth a List.mem_cons_self
    have hAsLen : ∀ x ∈ as, x.length = leftWidth :=
      fun x hx => hWidth x (List.mem_cons_of_mem a hx)
    simp only [List.flatMap_cons]
    rw [List.pairwise_append]
    have hExtMem : ∀ (x : Row) (r : Row),
        r ∈ SummonDB.extend x (some w) (right.filter fun b => test p (x ++ b)) →
        ∃ b, r = x ++ b := by
      intro x r hr
      unfold SummonDB.extend at hr
      cases h : right.filter (fun b => test p (x ++ b)) with
      | nil =>
        rw [h] at hr
        simp only [List.mem_singleton] at hr
        exact ⟨List.replicate w .null, hr⟩
      | cons b bs =>
        rw [h] at hr
        simp only [List.mem_map] at hr
        rcases hr with ⟨y, _, rfl⟩
        exact ⟨y, rfl⟩
    refine ⟨?_, ih hAsLen hTail, ?_⟩
    · unfold SummonDB.extend
      cases right.filter (fun b => test p (a ++ b)) with
      | nil => exact List.pairwise_singleton _ _
      | cons b bs =>
        rw [List.pairwise_map]
        apply List.Pairwise.imp (R := fun _ _ => True)
        · intro b₁ b₂ _
          rw [compareRows_append_left keys a a b₁ b₂
            (fun k hk => haLen ▸ hKeys k hk) (fun k hk => haLen ▸ hKeys k hk),
            compareRows_refl]
          decide
        · exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
    · intro r₁ hr₁ r₂ hr₂
      rcases hExtMem a r₁ hr₁ with ⟨b₁, rfl⟩
      simp only [List.mem_flatMap] at hr₂
      rcases hr₂ with ⟨a₂, ha₂, hr₂⟩
      rcases hExtMem a₂ r₂ hr₂ with ⟨b₂, rfl⟩
      have ha₂Len : a₂.length = leftWidth := hAsLen a₂ ha₂
      rw [compareRows_append_left keys a a₂ b₁ b₂
        (fun k hk => haLen ▸ hKeys k hk) (fun k hk => ha₂Len ▸ hKeys k hk)]
      exact hHead a₂ ha₂

/-- Certified `DAG.Property` propagating guaranteed output sort order across
    order-preserving relational operators. -/
def orderProperty : DAG.Property (List SortKey) where
  derive get
    | .filter _ i | .exchange _ i | .tableSpool i | .snapshot _ _ _ i => get i
    | .sort [] _ _ i => get i
    | .join .semi _ i _ | .join .anti _ i _ => get i
    | .correlate .semi _ _ i _ | .correlate .anti _ _ i _ => get i
    | _ => []
  holds keys t := SortedBy keys t
  empty := sortedBy_nil _
  sound := by
    intro db _ a b hab n
    cases n with
    | filter p i => exact filter_preserves_sortedBy (a i) (test p) (b i) (hab i)
    | exchange _ i => exact hab i
    | tableSpool i => exact hab i
    | snapshot _ _ _ i => exact filter_preserves_sortedBy (a i) _ (b i) (hab i)
    | sort keys offset fetch i =>
      cases keys with
      | nil =>
        exact limitRows_preserves_sortedBy (a i) fetch _
          (drop_preserves_sortedBy (a i) offset (b i) (hab i))
      | cons _ _ => exact sortedBy_empty_keys _
    | join kind p i j =>
      cases kind with
      | semi => exact semiJoin_preserves_sortedBy (a i) p (b i) (b j) (hab i)
      | anti => exact antiJoin_preserves_sortedBy (a i) p (b i) (b j) (hab i)
      | _ => exact sortedBy_empty_keys _
    | correlate kind p fetch i j =>
      cases kind with
      | semi => exact filter_preserves_sortedBy (a i) _ (b i) (hab i)
      | anti => exact filter_preserves_sortedBy (a i) _ (b i) (hab i)
      | _ => exact sortedBy_empty_keys _
    | _ => exact sortedBy_empty_keys _

/-- Extract column indices if all grouping keys are direct column references `.col c`. -/
def extractGroupCols? (keys : List Expr) : Option (List Nat) :=
  keys.mapM fun
    | .col c => some c
    | _ => none

/-- Check whether an available sort order `ord` provides a prefix matching `spec.keys`,
    which enables streaming ordered aggregation (`phys.output-requirements`). -/
def orderSatisfiesGrouping (ord : List SortKey) (spec : Grouping) : Bool :=
  if spec.sets.isSome || spec.keys.isEmpty then false
  else
    match extractGroupCols? spec.keys with
    | none => false
    | some cols =>
      cols.length ≤ ord.length &&
      (ord.take cols.length).map SortKey.col == cols

end SummonDB.Physical
