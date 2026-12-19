import SummonDB.Physical.Join.Keys

namespace SummonDB.Physical

/-!
## Reusable Indexed Equi-Join Operator and Exact Refinement Proofs
-/

/-- Reusable hash index over specific build-side column positions. -/
structure EquiIndex where
  cols : List Nat
  index : HashIndex (List Cell)

namespace EquiIndex

/-- Build an `EquiIndex` on `rightCols` over `right`, preserving bucket order. -/
def build (rightCols : List Nat) (right : Table) : EquiIndex :=
  ⟨rightCols, HashIndex.build (extractKey? rightCols) right⟩

/-- Look up the ordered bucket of build rows for a composite non-NULL key. -/
def lookup (idx : EquiIndex) (key : List Cell) : Table :=
  idx.index.lookup key

/-- Number of distinct non-NULL buckets in the index. -/
def bucketCount (idx : EquiIndex) : Nat :=
  idx.index.bucketCount

/-- Exact correspondence between an `EquiIndex` and a build table `right`. -/
def Matches (idx : EquiIndex) (right : Table) : Prop :=
  idx.index.Matches (extractKey? idx.cols) right

theorem build_matches (rightCols : List Nat) (right : Table) :
    (build rightCols right).Matches right :=
  HashIndex.build_matches (extractKey? rightCols) right

/-- Probe a prebuilt `EquiIndex` for an equi inner join (supports shared build). -/
def probeInner (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) : Table :=
  idx.index.probeInner (extractKey? spec.leftCols) spec.residual left

theorem probeInner_eq_joinRows (idx : EquiIndex) (spec : EquiJoinSpec) (left right : Table)
    (hCols : idx.cols = spec.rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    idx.probeInner spec left = joinRows .inner spec.toPred left right := by
  apply HashIndex.probeInner_eq_joinRows idx.index
    (extractKey? spec.leftCols) (extractKey? spec.rightCols) spec.residual spec.toPred left right
  · exact hCols ▸ hIdx
  · intro a ha b _
    rw [EquiJoinSpec.test_toPred]
    unfold EquiJoinSpec.keysPred EquiJoinSpec.leftCols EquiJoinSpec.rightCols
    rw [test_keysPred_eq spec.leftWidth spec.keys a b (hWidth a ha) hBounds]
    cases extractKey? (spec.keys.map EquiKey.leftCol) a <;> simp

theorem probeInner_extract_eq_joinRows (idx : EquiIndex) (leftWidth : Nat) (p : Pred)
    (left right : Table)
    (hCols : idx.cols = (extractEquiSpec leftWidth p).rightCols)
    (hIdx : idx.Matches right)
    (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    idx.probeInner (extractEquiSpec leftWidth p) left = joinRows .inner p left right := by
  rw [probeInner_eq_joinRows idx (extractEquiSpec leftWidth p) left right hCols hIdx hWidth
        (extractEquiSpec_bounds leftWidth p)]
  rw [← nestedLoopInnerJoin_eq_joinRows, ← nestedLoopInnerJoin_eq_joinRows]
  unfold nestedLoopInnerJoin
  congr 1; funext a
  congr 1; apply List.filter_congr; intro b _
  exact extractEquiSpec_test leftWidth p (a ++ b)

end EquiIndex

/-- Build a hash index on `right` and probe it with `left` for an equi inner join. -/
def indexedEquiInnerJoin (spec : EquiJoinSpec) (left right : Table) : Table :=
  (EquiIndex.build spec.rightCols right).probeInner spec left

theorem indexedEquiInnerJoin_eq_joinRows (spec : EquiJoinSpec) (left right : Table)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth) :
    indexedEquiInnerJoin spec left right = joinRows .inner spec.toPred left right :=
  EquiIndex.probeInner_eq_joinRows (EquiIndex.build spec.rightCols right) spec left right
    rfl (EquiIndex.build_matches spec.rightCols right) hWidth hBounds

theorem indexedEquiInnerJoin_extract_eq_joinRows (leftWidth : Nat) (p : Pred)
    (left right : Table) (hWidth : ∀ a ∈ left, a.length = leftWidth) :
    indexedEquiInnerJoin (extractEquiSpec leftWidth p) left right = joinRows .inner p left right :=
  EquiIndex.probeInner_extract_eq_joinRows
    (EquiIndex.build (extractEquiSpec leftWidth p).rightCols right) leftWidth p left right
    rfl (EquiIndex.build_matches _ right) hWidth

theorem schema_accepts_length (s : Schema) (l : Table) (hAcc : l.all s.accepts = true) :
    ∀ a ∈ l, a.length = s.length := by
  intro a ha
  have h := List.all_eq_true.mp hAcc a ha
  simp only [Schema.accepts, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.symm

theorem indexedEquiInnerJoin_of_schema (leftSchema : Schema) (p : Pred)
    (left right : Table) (hAcc : left.all leftSchema.accepts = true) :
    indexedEquiInnerJoin (extractEquiSpec leftSchema.length p) left right =
      joinRows .inner p left right :=
  indexedEquiInnerJoin_extract_eq_joinRows leftSchema.length p left right
    (schema_accepts_length leftSchema left hAcc)

theorem node_exec_join_inner_eq (db : DB) (get : Nat → Table) (leftSchema : Schema)
    (p : Pred) (i j : Nat) (hAcc : (get i).all leftSchema.accepts = true) :
    indexedEquiInnerJoin (extractEquiSpec leftSchema.length p) (get i) (get j) =
      (DAG.Node.join .inner p i j).exec db get :=
  indexedEquiInnerJoin_of_schema leftSchema p (get i) (get j) hAcc

end SummonDB.Physical
