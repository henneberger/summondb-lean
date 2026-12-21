import SummonDB.IR
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Rules.Aggregate.UnionPushdown
import SummonDB.Rules.Aggregate.Simplify
import SummonDB.Rules.Sort.Order
import SummonDB.Rules.Sort.Limit
import SummonDB.Rules.Sort.Eliminate
import SummonDB.Storage.Pruning.Ordering
import SummonDB.Storage.Pruning.Segments
import SummonDB.Metadata.Ordering.TopK
import SummonDB.Semantics.Evaluation.Windows

/-!
# Storage Subdivision Aggregation and Ordering Rules (#25–#32)

Certified transformations and soundness proofs for partitioned/subdivided storage:
- **#25** Partition-local aggregation (`partitionLocalAggregate`, `partitionLocalAggregate_sound`)
- **#26** Partial aggregate decomposition (`partialAggregateDecompose`, `partialAggregateDecompose_sound`,
  `partialAggStatesDecompose`, `partialAggStatesDecompose_sound`)
- **#27** Disjoint-domain aggregate combination (`ColZoneMap.disjoint`, `ColZoneMap.disjoint_sound`,
  `combineDisjointAggregates`, `combineDisjointAggregates_sound`)
- **#28** Ordered partition concatenation (`orderedPartitionConcat`, `orderedPartitionConcat_sound`,
  `presortedPartitionConcat_sound`, `ColZoneMap.orderedBefore`, `ColZoneMap.orderedBefore_sound`)
- **#29** Bound-driven Top-N elimination (`boundDrivenTopK`, `boundDrivenTopK_sound`,
  `ColZoneMap.worseThanRow`, `ColZoneMap.worseThanRow_sound`)
- **#30** Progressive limit planning (`progressiveLimit`, `progressiveLimit_sound`,
  `progressiveOrderedLimit`, `progressiveOrderedLimit_sound`)
- **#31** Partition-local window evaluation (`partitionLocalWindow`, `partitionLocalWindow_sound`,
  `disjointKeyDomains_of_col_mem_partitionBy`)
- **#32** Ordering-aware aggregate simplification (`orderedMinHead`, `orderedMinHead_sound`,
  `orderedMaxHead`, `orderedMaxHead_sound`, `orderedMinPartitions`, `orderedMinPartitions_sound`,
  `orderedMaxPartitions`, `orderedMaxPartitions_sound`, `simplifyOrderedAggCall_sound`)
- **#33** Per-group aggregate upper-bound pruning (`GroupScoreBound`, `kthLowerBound`,
  `pruneAggCandidates`, `pruneAggCandidates_cannot_enter_topK`, `pruneAggCandidates_topK_eq`,
  `pruneAggCandidates_retains_topK`, `canSkipDeltaFile`, `canSkipDeltaFile_sound`,
  `canSkipDeltaFileForGroup`, `canSkipDeltaFileForGroup_sound`,
  `skipGroupWithRemainingDeltas_topK_eq`, `skipUnaffectedDeltaFile_topK_eq`)
-/

namespace SummonDB.Storage

open SummonDB

/-! ## Shared helpers for disjoint key domains and partition ordering -/

/-- Two tables have disjoint key domains under key extractor `keyOf`. -/
def DisjointKeys (keyOf : Row → Row) (xs ys : Table) : Prop :=
  ∀ r₁ ∈ xs, ∀ r₂ ∈ ys, keyOf r₁ ≠ keyOf r₂

/-- A list of partitions has pairwise disjoint key domains under `keyOf`. -/
def DisjointKeyDomains (keyOf : Row → Row) (ps : List Table) : Prop :=
  ps.Pairwise (DisjointKeys keyOf)

private theorem eraseDups_append_of_disjoint {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (h : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    (xs ++ ys).eraseDups = xs.eraseDups ++ ys.eraseDups := by
  rw [SummonDB.eraseDups_append]
  have hfilt : ys.filter (fun y => !xs.elem y) = ys := by
    apply List.filter_eq_self.mpr
    intro y hy
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.elem_iff]
    intro hmem
    exact h y hmem y hy rfl
  rw [hfilt]

private theorem filter_key_nil_of_disjoint {keyOf : Row → Row} {xs ys : Table}
    (h : DisjointKeys keyOf xs ys) {k : Row} (hk : k ∈ xs.map keyOf) :
    ys.filter (fun r => keyOf r == k) = [] := by
  rcases List.mem_map.mp hk with ⟨r₁, hr₁, rfl⟩
  apply List.filter_eq_nil_iff.mpr
  intro r₂ hr₂ hbeq
  exact h r₁ hr₁ r₂ hr₂ (beq_iff_eq.mp hbeq).symm

private theorem filter_key_nil_of_disjoint_symm {keyOf : Row → Row} {xs ys : Table}
    (h : DisjointKeys keyOf xs ys) {k : Row} (hk : k ∈ ys.map keyOf) :
    xs.filter (fun r => keyOf r == k) = [] := by
  rcases List.mem_map.mp hk with ⟨r₂, hr₂, rfl⟩
  apply List.filter_eq_nil_iff.mpr
  intro r₁ hr₁ hbeq
  exact h r₁ hr₁ r₂ hr₂ (beq_iff_eq.mp hbeq)

private theorem disjointKeys_flatten_right {keyOf : Row → Row} {p : Table} {ps : List Table}
    (h : ∀ q ∈ ps, DisjointKeys keyOf p q) :
    DisjointKeys keyOf p ps.flatten := by
  intro r₁ hr₁ r₂ hr₂
  rcases List.mem_flatten.mp hr₂ with ⟨q, hq, hr₂q⟩
  exact h q hq r₁ hr₁ r₂ hr₂q

/-! ## #25 Partition-local aggregation -/

/-- Execute a grouped aggregation purely locally on each partition and concatenate
the results without a final merge/shuffle. -/
def partitionLocalAggregate (spec : Grouping) (ps : List Table) : Table :=
  (ps.map spec.run).flatten

/-- Two-partition disjoint-domain split lemma for `Grouping.run`. -/
theorem grouping_run_append_of_disjoint (spec : Grouping)
    (hsets : spec.sets = none) (hkeys : spec.keys ≠ [])
    {xs ys : Table} (hdisj : DisjointKeys (project spec.keys) xs ys) :
    spec.run xs ++ spec.run ys = spec.run (xs ++ ys) := by
  unfold Grouping.run
  simp only [hsets, Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hkey : ∀ r, ((project spec.keys r).zipIdx.map fun (x, i) =>
      if (List.range spec.keys.length).contains i then x else Cell.null) = project spec.keys r :=
    zipIdx_proj_range spec.keys
  have hne : (List.range spec.keys.length).isEmpty = false := by
    cases hk : spec.keys with
    | nil => exact absurd hk hkeys
    | cons _ _ => simp [List.range_succ]
  simp only [hkey, hne, Bool.false_eq_true, ↓reduceIte, List.map_append]
  have hmap_disj : ∀ x ∈ xs.map (project spec.keys), ∀ y ∈ ys.map (project spec.keys), x ≠ y := by
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨r₁, hr₁, rfl⟩
    rcases List.mem_map.mp hy with ⟨r₂, hr₂, rfl⟩
    exact hdisj r₁ hr₁ r₂ hr₂
  rw [eraseDups_append_of_disjoint hmap_disj, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hk' : k ∈ xs.map (project spec.keys) := SetEq.mem_eraseDups.mp hk
    rw [List.filter_append, filter_key_nil_of_disjoint hdisj hk', List.append_nil]
  · apply List.map_congr_left
    intro k hk
    have hk' : k ∈ ys.map (project spec.keys) := SetEq.mem_eraseDups.mp hk
    rw [List.filter_append, filter_key_nil_of_disjoint_symm hdisj hk', List.nil_append]

/-- **#25 Soundness**: When grouping keys are pairwise disjoint across storage partitions,
partition-local aggregation followed by concatenation is exact for any aggregate calls
(including `AVG`, `DISTINCT`, and filtered aggregates). -/
theorem partitionLocalAggregate_sound (spec : Grouping)
    (hsets : spec.sets = none) (hkeys : spec.keys ≠ [])
    {ps : List Table} (hdisj : DisjointKeyDomains (project spec.keys) ps) :
    partitionLocalAggregate spec ps = spec.run ps.flatten := by
  induction ps with
  | nil =>
    unfold partitionLocalAggregate Grouping.run
    have hne : (List.range spec.keys.length).isEmpty = false := by
      cases hk : spec.keys with
      | nil => exact absurd hk hkeys
      | cons _ _ => simp [List.range_succ]
    simp [hsets, hkeys, List.eraseDups, List.eraseDups.loop]
  | cons p ps ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hp, hps⟩
    simp only [partitionLocalAggregate, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih hps]
    exact grouping_run_append_of_disjoint spec hsets hkeys (disjointKeys_flatten_right hp)

/-! ## #26 Partial aggregate decomposition -/

/-- Decompose a pushable `Grouping` across partitions into partition-local partial
aggregations followed by `Grouping.finalRollup`. -/
def partialAggregateDecompose (spec : Grouping) : List Table → Table
  | [] => spec.run []
  | [p] => spec.run p
  | p :: ps => spec.finalRollup.run (spec.run p ++ partialAggregateDecompose spec ps)

/-- **#26 Soundness (Relational Grouping)**: For any `pushableThroughUnionAll` grouping
(global or grouped), partial per-partition aggregation rolled up via `Grouping.finalRollup`
equals `spec.run ps.flatten`. -/
theorem partialAggregateDecompose_sound (spec : Grouping)
    (hpush : spec.pushableThroughUnionAll = true) (ps : List Table) :
    partialAggregateDecompose spec ps = spec.run ps.flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [partialAggregateDecompose]
    | cons p₂ rest =>
      simp only [partialAggregateDecompose, List.flatten_cons] at ih ⊢
      rw [ih]
      exact Grouping.run_unionAll_pushdown spec hpush p (p₂ ++ rest.flatten)

/-- Algebraic partial-state decomposition for global aggregates (including `AVG`)
across arbitrary partitions, reusing `AggState.combinePartitions`. -/
def partialAggStatesDecompose (fs : List Aggregate) (ps : List Table) : List (Option ℚ) :=
  fs.map fun a => AggState.finish a (AggState.combinePartitions a ps)

/-- **#26 Soundness (Algebraic `AggState` including `AVG`)**: Combining per-partition
`AggState`s and finishing equals evaluating each aggregate directly on `ps.flatten`. -/
theorem partialAggStatesDecompose_sound (fs : List Aggregate) (ps : List Table) :
    partialAggStatesDecompose fs ps = fs.map (fun a => a.eval ps.flatten) := by
  unfold partialAggStatesDecompose
  apply List.map_congr_left
  intro a _
  exact AggState.multiPartition_sound a ps

/-! ## #27 Disjoint-domain aggregate combination -/

/-- Computable zone-map disjointness certificate for two segments on a column:
at most one segment may contain NULLs, and whenever both contain non-NULL values,
their `[lo, hi]` intervals are strictly separated (`hi₁ < lo₂` or `hi₂ < lo₁`). -/
def ColZoneMap.disjoint (zm₁ zm₂ : ColZoneMap) : Bool :=
  !(zm₁.hasNull && zm₂.hasNull) &&
  match zm₁.bounds, zm₂.bounds with
  | some (lo₁, hi₁), some (lo₂, hi₂) => cellGt lo₂ hi₁ || cellGt lo₁ hi₂
  | _, _ => true

/-- **#27 Certificate Soundness**: Valid disjoint zone maps certify that no row in `p₁`
has the same value at column `c` as any row in `p₂`. -/
theorem ColZoneMap.disjoint_sound {c : Nat} {zm₁ zm₂ : ColZoneMap} {p₁ p₂ : Table}
    (hv₁ : zm₁.Valid c p₁) (hv₂ : zm₂.Valid c p₂)
    (hdisj : ColZoneMap.disjoint zm₁ zm₂ = true) :
    ∀ r₁ ∈ p₁, ∀ r₂ ∈ p₂, Row.atCol r₁ c ≠ Row.atCol r₂ c := by
  unfold ColZoneMap.disjoint at hdisj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdisj
  rcases hdisj with ⟨hnull, hb⟩
  intro r₁ hr₁ r₂ hr₂ heq
  have h1 := hv₁ r₁ hr₁
  have h2 := hv₂ r₂ hr₂
  dsimp only at h1 h2
  by_cases hn : Row.atCol r₁ c = .null
  · rw [hn] at h1 heq
    have hn₂ : Row.atCol r₂ c = .null := heq.symm
    rw [hn₂] at h2
    simp only [↓reduceIte] at h1 h2
    simp [h1, h2] at hnull
  · have hn₂ : Row.atCol r₂ c ≠ .null := by rwa [← heq]
    simp only [hn, hn₂, ↓reduceIte] at h1 h2
    rcases h1 with ⟨⟨lo₁, hi₁⟩, hb₁, hlo₁, hhi₁⟩
    rcases h2 with ⟨⟨lo₂, hi₂⟩, hb₂, hlo₂, hhi₂⟩
    rw [hb₁, hb₂] at hb
    simp only [Bool.or_eq_true] at hb
    rcases hb with hgt | hgt
    · have hgt' : cellGt (Row.atCol r₂ c) hi₁ = true :=
        cellGt_of_cellLe_of_cellGt hlo₂ hgt
      have hgt'' : cellGt (Row.atCol r₂ c) (Row.atCol r₁ c) = true :=
        cellGt_of_cellGt_of_cellLe hgt' hhi₁
      exact ne_of_cellGt hgt'' heq.symm
    · have hgt' : cellGt (Row.atCol r₁ c) hi₂ = true :=
        cellGt_of_cellLe_of_cellGt hlo₁ hgt
      have hgt'' : cellGt (Row.atCol r₁ c) (Row.atCol r₂ c) = true :=
        cellGt_of_cellGt_of_cellLe hgt' hhi₂
      exact ne_of_cellGt hgt'' heq

/-- Combine two partial grouped aggregates from disjoint key domains by simple
concatenation without re-aggregation. -/
def combineDisjointAggregates (spec : Grouping) (p₁ p₂ : Table) : Table :=
  spec.run p₁ ++ spec.run p₂

/-- **#27 Soundness (Disjoint-Domain Combination)**: Concatenating partial grouped
aggregates from disjoint domains equals aggregating the union directly. -/
theorem combineDisjointAggregates_sound (spec : Grouping)
    (hsets : spec.sets = none) (hkeys : spec.keys ≠ [])
    {p₁ p₂ : Table} (hdisj : DisjointKeys (project spec.keys) p₁ p₂) :
    combineDisjointAggregates spec p₁ p₂ = spec.run (p₁ ++ p₂) :=
  grouping_run_append_of_disjoint spec hsets hkeys hdisj

/-- **#27 Soundness (Zone-Map Certified Single-Key Disjoint Combination)**:
When column `c` appears as a grouping key and has valid disjoint zone maps on `p₁` and `p₂`,
combining their aggregates by concatenation is exact. -/
theorem combineDisjointAggregates_zoneMap_sound (spec : Grouping)
    (hsets : spec.sets = none) {c : Nat} (hcol : Expr.col c ∈ spec.keys)
    {zm₁ zm₂ : ColZoneMap} {p₁ p₂ : Table}
    (hv₁ : zm₁.Valid c p₁) (hv₂ : zm₂.Valid c p₂)
    (hdisj : ColZoneMap.disjoint zm₁ zm₂ = true) :
    combineDisjointAggregates spec p₁ p₂ = spec.run (p₁ ++ p₂) := by
  have hkeys : spec.keys ≠ [] := List.ne_nil_of_mem hcol
  apply combineDisjointAggregates_sound spec hsets hkeys
  intro r₁ hr₁ r₂ hr₂ heq
  have hval := ColZoneMap.disjoint_sound hv₁ hv₂ hdisj r₁ hr₁ r₂ hr₂
  rcases List.mem_iff_getElem.mp hcol with ⟨idx, hidx, hget⟩
  have hproj := congrArg (fun row => row[idx]?) heq
  simp [project, List.getElem?_eq_getElem hidx, hget, Expr.eval] at hproj
  exact hval hproj

/-! ## #28 Ordered partition concatenation -/

/-- Two tables are cross-ordered under `keys` when every row of `xs` precedes or ties
every row of `ys`. -/
def OrderedBefore (keys : List SortKey) (xs ys : Table) : Prop :=
  ∀ r₁ ∈ xs, ∀ r₂ ∈ ys, (compareRows r₁ r₂ keys != .gt) = true

/-- A list of partitions is globally ordered under `keys`. -/
def PartitionsOrdered (keys : List SortKey) (ps : List Table) : Prop :=
  ps.Pairwise (OrderedBefore keys)

/-- Sort each partition locally and concatenate without a global sort or merge. -/
def orderedPartitionConcat (keys : List SortKey) (ps : List Table) : Table :=
  (ps.map (orderRows keys)).flatten

private theorem insertSorted_perm_sub {α : Type} (le : α → α → Bool) (x : α) (acc : List α) :
    (TopFetch.insertSorted le x acc).Perm (x :: acc) := by
  induction acc with
  | nil => exact .refl _
  | cons y ys ihy =>
    unfold TopFetch.insertSorted
    split
    · exact (List.Perm.cons y ihy).trans (List.Perm.swap x y ys)
    · exact .refl _

private theorem insertSorted_sorted_sub {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (x : α) {acc : List α} (hacc : acc.Pairwise (fun a b => le a b = true)) :
    (TopFetch.insertSorted le x acc).Pairwise (fun a b => le a b = true) := by
  induction acc with
  | nil => simp [TopFetch.insertSorted]
  | cons y ys ihy =>
    rcases List.pairwise_cons.mp hacc with ⟨hy_all, hys_pw⟩
    unfold TopFetch.insertSorted
    cases hle : le y x with
    | true =>
      simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨?_, ihy hys_pw⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertSorted_perm_sub le x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzy
      · exact hle
      · exact hy_all z hzy
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hxy : le x y = true := by
        have ht := htotal y x; rw [hle] at ht; simpa using ht
      refine ⟨?_, hy_all, hys_pw⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact htrans x y z hxy (hy_all z hzy)

private theorem insertSorted_filter_eqv_sub {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (p x : α) {acc : List α} (hacc : acc.Pairwise (fun a b => le a b = true)) :
    (TopFetch.insertSorted le x acc).filter (TopFetch.eqv le p) =
      acc.filter (TopFetch.eqv le p) ++ [x].filter (TopFetch.eqv le p) := by
  induction acc with
  | nil => simp [TopFetch.insertSorted]
  | cons y ys ihy =>
    have hys_pw := (List.pairwise_cons.mp hacc).2
    unfold TopFetch.insertSorted
    cases hle : le y x with
    | true =>
      simp only [↓reduceIte, List.filter_cons, ihy hys_pw]
      split <;> simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases heqv : TopFetch.eqv le p x with
      | false => simp [List.filter_cons, heqv]
      | true =>
        have hnil : (y :: ys).filter (TopFetch.eqv le p) = [] := by
          rw [List.filter_eq_nil_iff]
          intro w hw hpw
          simp only [TopFetch.eqv, Bool.and_eq_true] at heqv hpw
          have hyw : le y w = true := by
            rcases List.mem_cons.mp hw with rfl | hmem
            · have ht := htotal w w; simpa using ht
            · exact (List.pairwise_cons.mp hacc).1 w hmem
          have hwx : le w x = true := htrans w p x hpw.2 heqv.1
          have hyx : le y x = true := htrans y w x hyw hwx
          rw [hle] at hyx; cases hyx
        rw [List.filter_cons, heqv]
        simp [hnil, heqv]

private theorem mergeSort_filter_eqv_sub {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (p : α) (xs : List α) :
    (xs.mergeSort le).filter (TopFetch.eqv le p) = xs.filter (TopFetch.eqv le p) := by
  rw [← TopFetch.stableInsertionSort_eq_mergeSort htrans htotal]
  have hgo : ∀ (l acc : List α),
      acc.Pairwise (fun a b => le a b = true) →
      (l.foldl (fun a x => TopFetch.insertSorted le x a) acc).filter (TopFetch.eqv le p) =
        acc.filter (TopFetch.eqv le p) ++ l.filter (TopFetch.eqv le p) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons x l ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      rw [ih _ (insertSorted_sorted_sub htrans htotal x hacc),
          insertSorted_filter_eqv_sub htrans htotal p x hacc, List.append_assoc]
      congr 1
      simp only [List.filter_cons]
      split <;> simp
  simpa [TopFetch.stableInsertionSort] using hgo xs [] .nil

private theorem eq_of_sorted_perm_filter_eqv_sub {α : Type} {le : α → α → Bool}
    (htotal : ∀ a b, (le a b || le b a) = true) :
    ∀ {l₁ l₂ : List α},
      l₁.Pairwise (fun a b => le a b = true) →
      l₂.Pairwise (fun a b => le a b = true) →
      l₁.Perm l₂ →
      (∀ p, l₁.filter (TopFetch.eqv le p) = l₂.filter (TopFetch.eqv le p)) →
      l₁ = l₂
  | [], l₂, _, _, hp, _ => hp.nil_eq
  | _ :: _, [], _, _, hp, _ => by cases hp.symm.nil_eq
  | a :: as, b :: bs, h₁, h₂, hp, hfilt => by
    have hrefl : ∀ x, le x x = true := fun x => by have ht := htotal x x; simpa using ht
    have hab : le a b = true := by
      rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hmem
      · exact hrefl _
      · exact (List.pairwise_cons.mp h₁).1 b hmem
    have hba : le b a = true := by
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | hmem
      · exact hrefl _
      · exact (List.pairwise_cons.mp h₂).1 a hmem
    have haa : TopFetch.eqv le a a = true := by simp [TopFetch.eqv, hrefl a]
    have hab_eqv : TopFetch.eqv le a b = true := by simp [TopFetch.eqv, hab, hba]
    have hfa := hfilt a
    simp only [List.filter_cons, haa, hab_eqv, ↓reduceIte, List.cons.injEq] at hfa
    rcases hfa with ⟨rfl, _⟩
    congr 1
    apply eq_of_sorted_perm_filter_eqv_sub htotal
      (List.pairwise_cons.mp h₁).2
      (List.pairwise_cons.mp h₂).2
      hp.cons_inv
    intro p
    have hfp := hfilt p
    simp only [List.filter_cons] at hfp
    split at hfp
    · exact (List.cons.inj hfp).2
    · exact hfp

/-- Two-partition ordered concatenation theorem (exact list equality including ties). -/
theorem orderRows_append_of_orderedBefore {keys : List SortKey}
    {xs ys : Table}
    (hc : KeysComparable (· ∈ xs ++ ys) keys)
    (hord : OrderedBefore keys xs ys) :
    orderRows keys xs ++ orderRows keys ys = orderRows keys (xs ++ ys) := by
  cases keys with
  | nil => simp [orderRows]
  | cons k ks =>
    let keys' := k :: ks
    simp only [orderRows, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    let Sub := { r : Row // r ∈ xs ++ ys }
    let leSub : Sub → Sub → Bool := fun a b => compareRows a.val b.val keys' != .gt
    let leRow : Row → Row → Bool := fun a b => compareRows a b keys' != .gt
    have htp := compareRows_totalPreorderOn hc
    have htrans : ∀ a b c : Sub, leSub a b = true → leSub b c = true → leSub a c = true := by
      intro a b c hab hbc
      simp only [leSub, bne_iff_ne, ne_eq] at hab hbc ⊢
      exact htp.trans a.val b.val c.val a.property b.property c.property hab hbc
    have htotal : ∀ a b : Sub, (leSub a b || leSub b a) = true := by
      intro a b
      simp only [leSub, Bool.or_eq_true, bne_iff_ne, ne_eq]
      rw [compareRows_swap keys' b.val a.val]
      cases compareRows b.val a.val keys' <;> simp [Ordering.swap]
    let liftL : List Sub := xs.pmap (fun r hr => ⟨r, List.mem_append_left ys hr⟩) (fun _ h => h)
    let liftR : List Sub := ys.pmap (fun r hr => ⟨r, List.mem_append_right xs hr⟩) (fun _ h => h)
    have hmapL : liftL.map Subtype.val = xs := by
      simp [liftL, List.map_pmap]
    have hmapR : liftR.map Subtype.val = ys := by
      simp [liftR, List.map_pmap]
    have hmsL : (liftL.mergeSort leSub).map Subtype.val = xs.mergeSort leRow := by
      rw [List.mergeSort_map_comm Subtype.val leSub leRow (fun _ _ => rfl), hmapL]
    have hmsR : (liftR.mergeSort leSub).map Subtype.val = ys.mergeSort leRow := by
      rw [List.mergeSort_map_comm Subtype.val leSub leRow (fun _ _ => rfl), hmapR]
    have hmsLR : ((liftL ++ liftR).mergeSort leSub).map Subtype.val = (xs ++ ys).mergeSort leRow := by
      rw [List.mergeSort_map_comm Subtype.val leSub leRow (fun _ _ => rfl), List.map_append,
        hmapL, hmapR]
    have hsub_eq : liftL.mergeSort leSub ++ liftR.mergeSort leSub = (liftL ++ liftR).mergeSort leSub := by
      apply eq_of_sorted_perm_filter_eqv_sub htotal
      · rw [List.pairwise_append]
        refine ⟨List.sorted_mergeSort htrans htotal liftL,
                List.sorted_mergeSort htrans htotal liftR, ?_⟩
        intro a ha b hb
        have ha' : a.val ∈ xs := by
          have hamem := (List.mergeSort_perm liftL leSub).subset ha
          have : a.val ∈ liftL.map Subtype.val := List.mem_map.mpr ⟨a, hamem, rfl⟩
          rwa [hmapL] at this
        have hb' : b.val ∈ ys := by
          have hbmem := (List.mergeSort_perm liftR leSub).subset hb
          have : b.val ∈ liftR.map Subtype.val := List.mem_map.mpr ⟨b, hbmem, rfl⟩
          rwa [hmapR] at this
        exact hord a.val ha' b.val hb'
      · exact List.sorted_mergeSort htrans htotal (liftL ++ liftR)
      · exact ((List.mergeSort_perm liftL leSub).append (List.mergeSort_perm liftR leSub)).trans
          (List.mergeSort_perm (liftL ++ liftR) leSub).symm
      · intro p
        rw [List.filter_append, mergeSort_filter_eqv_sub htrans htotal p liftL,
            mergeSort_filter_eqv_sub htrans htotal p liftR,
            mergeSort_filter_eqv_sub htrans htotal p (liftL ++ liftR), List.filter_append]
    rw [← hmsL, ← hmsR, ← List.map_append, hsub_eq, hmsLR]

private theorem orderedBefore_flatten_right {keys : List SortKey} {p : Table} {ps : List Table}
    (h : ∀ q ∈ ps, OrderedBefore keys p q) :
    OrderedBefore keys p ps.flatten := by
  intro r₁ hr₁ r₂ hr₂
  rcases List.mem_flatten.mp hr₂ with ⟨q, hq, hr₂q⟩
  exact h q hq r₁ hr₁ r₂ hr₂q

/-- **#28 Soundness (Ordered Partition Concatenation)**: Sorting globally ordered partitions
locally and concatenating them produces the exact same output (including stable tie order)
as sorting `ps.flatten` globally. -/
theorem orderedPartitionConcat_sound {keys : List SortKey} {ps : List Table}
    (hc : KeysComparable (· ∈ ps.flatten) keys)
    (hord : PartitionsOrdered keys ps) :
    orderedPartitionConcat keys ps = orderRows keys ps.flatten := by
  induction ps with
  | nil => simp [orderedPartitionConcat, orderRows]
  | cons p ps ih =>
    rcases List.pairwise_cons.mp hord with ⟨hp, hps⟩
    simp only [orderedPartitionConcat, List.map_cons, List.flatten_cons] at ih ⊢
    have hc_tail : KeysComparable (· ∈ ps.flatten) keys :=
      hc.mono (fun r hr => List.mem_append_right p hr)
    rw [ih hc_tail hps]
    exact orderRows_append_of_orderedBefore hc (orderedBefore_flatten_right hp)

/-- **#28 Corollary (Pre-sorted Partitions — Zero Sort)**: When each partition is already
locally sorted and partitions are globally ordered, plain concatenation equals `orderRows`. -/
theorem presortedPartitionConcat_sound {keys : List SortKey} {ps : List Table}
    (hc : KeysComparable (· ∈ ps.flatten) keys)
    (hord : PartitionsOrdered keys ps)
    (hlocal : ∀ p ∈ ps, orderRows keys p = p) :
    ps.flatten = orderRows keys ps.flatten := by
  rw [← orderedPartitionConcat_sound hc hord]
  unfold orderedPartitionConcat
  congr 1
  rw [List.map_congr_left (g := id) hlocal, List.map_id]

/-- Computable zone-map certificate that every row in segment 1 precedes every row in segment 2
under leading sort key `k` (strict separation when `hasSuffix = true`, or `≤` when `hasSuffix = false`). -/
def ColZoneMap.orderedBefore (k : SortKey) (hasSuffix : Bool) (zm₁ zm₂ : ColZoneMap) : Bool :=
  let nullOk :=
    if k.nullsFirst then
      !zm₂.hasNull || (!zm₁.bounds.isSome && !hasSuffix)
    else
      !zm₁.hasNull || (!zm₂.bounds.isSome && !hasSuffix)
  let boundsOk :=
    match zm₁.bounds, zm₂.bounds with
    | some (lo₁, hi₁), some (lo₂, hi₂) =>
      if k.descending then
        if hasSuffix then cellGt lo₁ hi₂ else cellLe hi₂ lo₁
      else
        if hasSuffix then cellGt lo₂ hi₁ else cellLe hi₁ lo₂
    | _, _ => true
  nullOk && boundsOk

/-- **#28 Zone-Map Certificate Soundness**: Valid zone maps satisfying
`ColZoneMap.orderedBefore k (!ks.isEmpty) zm₁ zm₂` certify `OrderedBefore (k :: ks) p₁ p₂`. -/
theorem ColZoneMap.orderedBefore_sound {k : SortKey} {ks : List SortKey}
    {zm₁ zm₂ : ColZoneMap} {p₁ p₂ : Table}
    (hv₁ : zm₁.Valid k.col p₁) (hv₂ : zm₂.Valid k.col p₂)
    (hcert : ColZoneMap.orderedBefore k (!ks.isEmpty) zm₁ zm₂ = true) :
    OrderedBefore (k :: ks) p₁ p₂ := by
  unfold ColZoneMap.orderedBefore at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨hnullOk, hboundsOk⟩
  intro r₁ hr₁ r₂ hr₂
  have h1 := hv₁ r₁ hr₁
  have h2 := hv₂ r₂ hr₂
  dsimp only at h1 h2
  set v₁ := Row.atCol r₁ k.col
  set v₂ := Row.atCol r₂ k.col
  by_cases hn₁ : v₁ = .null
  · by_cases hn₂ : v₂ = .null
    · -- Both NULL
      rw [hn₁] at h1; rw [hn₂] at h2
      simp only [↓reduceIte] at h1 h2
      cases ks with
      | nil =>
        simp [compareRows, SortKey.compareRows, v₁, v₂, hn₁, hn₂]
      | cons k₂ ks₂ =>
        simp only [List.isEmpty_cons, Bool.not_false, h1, h2] at hnullOk
        cases hnf : k.nullsFirst <;> simp [hnf] at hnullOk
    · -- v₁ = null, v₂ ≠ null
      rw [hn₁] at h1; simp only [↓reduceIte] at h1
      simp only [hn₂, ↓reduceIte] at h2
      rcases h2 with ⟨b₂, hb₂, _, _⟩
      cases hnf : k.nullsFirst with
      | true =>
        simp [compareRows, SortKey.compareRows, v₁, v₂, hn₁, Ne.symm hn₂, hnf]
      | false =>
        simp [hnf, h1, hb₂] at hnullOk
  · by_cases hn₂ : v₂ = .null
    · -- v₁ ≠ null, v₂ = null
      simp only [hn₁, ↓reduceIte] at h1
      rcases h1 with ⟨b₁, hb₁, _, _⟩
      rw [hn₂] at h2; simp only [↓reduceIte] at h2
      cases hnf : k.nullsFirst with
      | false =>
        simp [compareRows, SortKey.compareRows, v₁, v₂, hn₁, hn₂, hnf]
      | true =>
        simp [hnf, h2, hb₁] at hnullOk
    · -- Both non-NULL
      simp only [hn₁, hn₂, ↓reduceIte] at h1 h2
      rcases h1 with ⟨⟨lo₁, hi₁⟩, hb₁, hlo₁, hhi₁⟩
      rcases h2 with ⟨⟨lo₂, hi₂⟩, hb₂, hlo₂, hhi₂⟩
      rw [hb₁, hb₂] at hboundsOk
      cases hdesc : k.descending with
      | false =>
        simp only [hdesc, Bool.false_eq_true, ↓reduceIte] at hboundsOk
        cases ks with
        | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hboundsOk
          have hle : cellLe v₁ v₂ = true := cellLe_trans (cellLe_trans hhi₁ hboundsOk) hlo₂
          unfold cellLe at hle
          cases hcmp : v₁.compare? v₂ with
          | none => rw [hcmp] at hle; cases hle
          | some o =>
            rw [hcmp] at hle
            have hne_gt : o ≠ .gt := by intro ho; rw [ho] at hle; cases hle
            simp only [compareRows, SortKey.compareRows, v₁, v₂, hn₁, hn₂, hdesc,
              Bool.false_eq_true, ↓reduceIte, hcmp, Option.getD_some]
            split
            · rfl
            · cases o with
              | lt => split <;> rfl
              | eq => split <;> rfl
              | gt => exact absurd rfl hne_gt
        | cons k₂ ks₂ =>
          simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte] at hboundsOk
          have hgt : cellGt v₂ v₁ = true :=
            cellGt_of_cellGt_of_cellLe (cellGt_of_cellLe_of_cellGt hlo₂ hboundsOk) hhi₁
          have hne : v₁ ≠ v₂ := (ne_of_cellGt hgt).symm
          have hcmp_gt : v₂.compare? v₁ = some .gt := eq_of_beq hgt
          have hcmp_lt : v₁.compare? v₂ = some .lt := by
            rw [cell_compare?_swap v₂ v₁, hcmp_gt]; rfl
          simp [compareRows, SortKey.compareRows, v₁, v₂, hne, hn₁, hn₂, hdesc, hcmp_lt]
      | true =>
        simp only [hdesc, ↓reduceIte] at hboundsOk
        cases ks with
        | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hboundsOk
          have hle : cellLe v₂ v₁ = true := cellLe_trans (cellLe_trans hhi₂ hboundsOk) hlo₁
          unfold cellLe at hle
          cases hcmp : v₂.compare? v₁ with
          | none => rw [hcmp] at hle; cases hle
          | some o =>
            rw [hcmp] at hle
            have hne_gt : o ≠ .gt := by intro ho; rw [ho] at hle; cases hle
            simp only [compareRows, SortKey.compareRows, v₁, v₂, hn₁, hn₂, hdesc,
              ↓reduceIte, hcmp, Option.getD_some]
            split
            · rfl
            · cases o with
              | lt => split <;> rfl
              | eq => split <;> rfl
              | gt => exact absurd rfl hne_gt
        | cons k₂ ks₂ =>
          simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte] at hboundsOk
          have hgt : cellGt v₁ v₂ = true :=
            cellGt_of_cellGt_of_cellLe (cellGt_of_cellLe_of_cellGt hlo₁ hboundsOk) hhi₂
          have hne : v₁ ≠ v₂ := ne_of_cellGt hgt
          have hcmp_gt : v₁.compare? v₂ = some .gt := eq_of_beq hgt
          have hcmp_lt : v₂.compare? v₁ = some .lt := by
            rw [cell_compare?_swap v₁ v₂, hcmp_gt]; rfl
          simp [compareRows, SortKey.compareRows, v₁, v₂, hne, hn₁, hn₂, hdesc, hcmp_lt]

/-! ## #29 Bound-driven Top-N elimination -/

/-- A certified partition carrying a `ColZoneMap` on the leading sort key column. -/
structure BoundedPartition (col : Nat) where
  rows : Table
  zoneMap : ColZoneMap
  valid : zoneMap.Valid col rows

/-- Computable certificate that every row in a partition with zone map `zm` is at least
as bad as threshold row `bound` under `k :: ks` (so it cannot displace `bound` or any
better element in a full Top-K buffer). -/
def ColZoneMap.worseThanRow (k : SortKey) (hasSuffix : Bool)
    (bound : Row) (zm : ColZoneMap) : Bool :=
  let v := Row.atCol bound k.col
  let boundZm : ColZoneMap :=
    if v == .null then { bounds := none, hasNull := true }
    else { bounds := some (v, v), hasNull := false }
  ColZoneMap.orderedBefore k hasSuffix boundZm zm

/-- **#29 Certificate Soundness**: If `ColZoneMap.worseThanRow k (!ks.isEmpty) bound zm = true`
and `zm.Valid k.col p`, then every row `r ∈ p` satisfies `compareRows bound r (k :: ks) ≠ .gt`. -/
theorem ColZoneMap.worseThanRow_sound {k : SortKey} {ks : List SortKey}
    {bound : Row} {zm : ColZoneMap} {p : Table}
    (hv : zm.Valid k.col p)
    (hcomp : Row.atCol bound k.col ≠ .null → cellLe (Row.atCol bound k.col) (Row.atCol bound k.col) = true)
    (hcert : ColZoneMap.worseThanRow k (!ks.isEmpty) bound zm = true) :
    ∀ r ∈ p, (compareRows bound r (k :: ks) != .gt) = true := by
  unfold ColZoneMap.worseThanRow at hcert
  set v := Row.atCol bound k.col
  have hbv : (if v == .null then { bounds := none, hasNull := true }
      else { bounds := some (v, v), hasNull := false : ColZoneMap }).Valid k.col [bound] := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    by_cases hn : v = .null
    · simp [v, hn]
    · simp only [beq_iff_eq, hn, ↓reduceIte, v]
      exact ⟨(v, v), rfl, hcomp hn, hcomp hn⟩
  have hord := ColZoneMap.orderedBefore_sound (ks := ks) hbv hv hcert
  intro r hr
  exact hord bound List.mem_cons_self r hr

/-- Bound-driven Top-K scanner over bounded partitions: once the buffer reaches size `k`,
any subsequent partition whose zone map certifies that all its rows are worse than the
current `k`-th threshold row is skipped completely without scanning its rows. -/
def boundDrivenTopK (k : SortKey) (ks : List SortKey) (n : Nat)
    (parts : List (BoundedPartition k.col)) : Table :=
  let le := fun a b => compareRows a b (k :: ks) != .gt
  parts.foldl (fun acc part =>
    if acc.length == n then
      match acc.getLast? with
      | some thresh =>
        if ColZoneMap.worseThanRow k (!ks.isEmpty) thresh part.zoneMap then acc
        else part.rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc
      | none => acc
    else
      part.rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc) []

private theorem insertTopK_eq_self_of_all_le {α : Type} (le : α → α → Bool)
    (n : Nat) (x : α) (acc : List α)
    (hlen : acc.length = n) (hall : ∀ a ∈ acc, le a x = true) :
    TopFetch.insertTopK le n x acc = acc := by
  induction n generalizing acc with
  | zero =>
    cases acc with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases acc with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [TopFetch.insertTopK, hall y List.mem_cons_self, ↓reduceIte]
      congr 1
      exact ih ys hlen (fun a ha => hall a (List.mem_cons_of_mem y ha))

private theorem foldl_insertTopK_eq_self {α : Type} (le : α → α → Bool)
    (n : Nat) (rows acc : List α)
    (hlen : acc.length = n) (hall : ∀ r ∈ rows, ∀ a ∈ acc, le a r = true) :
    rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc = acc := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [insertTopK_eq_self_of_all_le le n x acc hlen (hall x List.mem_cons_self)]
    exact ih (fun r hr => hall r (List.mem_cons_of_mem x hr))

private theorem mem_insertTopK {α : Type} (le : α → α → Bool) (n : Nat) (x : α) (acc : List α)
    {z : α} (hz : z ∈ TopFetch.insertTopK le n x acc) : z = x ∨ z ∈ acc := by
  induction n generalizing acc with
  | zero => simp [TopFetch.insertTopK] at hz
  | succ m ih =>
    cases acc with
    | nil =>
      simp only [TopFetch.insertTopK, List.mem_singleton] at hz
      exact .inl hz
    | cons y ys =>
      unfold TopFetch.insertTopK at hz
      split at hz
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact .inr List.mem_cons_self
        · rcases ih ys hmem with rfl | hys
          · exact .inl rfl
          · exact .inr (List.mem_cons_of_mem y hys)
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact .inl rfl
        · exact .inr (List.mem_of_mem_take hmem)

private theorem insertTopK_pairwise {α : Type} {P : α → Prop} {le : α → α → Bool}
    (htrans : ∀ a b c, P a → P b → P c → le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, P a → P b → (le a b || le b a) = true)
    (n : Nat) {x : α} (hx : P x) {acc : List α}
    (haccP : ∀ a ∈ acc, P a)
    (hpw : acc.Pairwise (fun a b => le a b = true)) :
    (TopFetch.insertTopK le n x acc).Pairwise (fun a b => le a b = true) := by
  induction n generalizing acc with
  | zero => simp [TopFetch.insertTopK]
  | succ m ih =>
    cases acc with
    | nil => simp [TopFetch.insertTopK]
    | cons y ys =>
      rcases List.pairwise_cons.mp hpw with ⟨hy_all, hys_pw⟩
      have hyP : P y := haccP y List.mem_cons_self
      have hysP : ∀ a ∈ ys, P a := fun a ha => haccP a (List.mem_cons_of_mem y ha)
      unfold TopFetch.insertTopK
      cases hle : le y x with
      | true =>
        simp only [↓reduceIte, List.pairwise_cons]
        refine ⟨?_, ih hysP hys_pw⟩
        intro z hz
        rcases mem_insertTopK le m x ys hz with rfl | hmem
        · exact hle
        · exact hy_all z hmem
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hxy : le x y = true := by
          have ht := htotal y x hyP hx; rw [hle] at ht; simpa using ht
        refine ⟨?_, List.Pairwise.sublist (List.take_sublist m (y :: ys))
          (List.pairwise_cons.mpr ⟨hy_all, hys_pw⟩)⟩
        intro z hz
        have hmem := List.mem_of_mem_take hz
        rcases List.mem_cons.mp hmem with rfl | hzy
        · exact hxy
        · exact htrans x y z hx hyP (hysP z hzy) hxy (hy_all z hzy)

private theorem pairwise_le_getLast {α : Type} {le : α → α → Bool}
    {l : List α} (hrefl : ∀ a, a ∈ l → le a a = true)
    (hpw : l.Pairwise (fun a b => le a b = true))
    {last : α} (hlast : l.getLast? = some last) :
    ∀ a ∈ l, le a last = true := by
  induction l with
  | nil => simp at hlast
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact hrefl a List.mem_cons_self
    | cons z zs =>
      simp only [List.getLast?_cons_cons] at hlast
      rcases List.pairwise_cons.mp hpw with ⟨hy_all, hys_pw⟩
      have hlast_mem : last ∈ z :: zs := List.mem_of_getLast? hlast
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hy_all last hlast_mem
      · exact ih (fun b hb => hrefl b (List.mem_cons_of_mem y hb)) hys_pw hlast a hmem

/-- **#29 Soundness (Bound-Driven Top-N Elimination)**: Skipping any partition whose
zone map is certified worse than the current `n`-th threshold produces the exact same
result as `(orderRows (k :: ks) (parts.map (·.rows)).flatten).take n`. -/
theorem boundDrivenTopK_sound (k : SortKey) (ks : List SortKey) (n : Nat)
    (parts : List (BoundedPartition k.col))
    (hc : KeysComparable (· ∈ (parts.map (·.rows)).flatten) (k :: ks)) :
    boundDrivenTopK k ks n parts =
      (orderRows (k :: ks) (parts.map (·.rows)).flatten).take n := by
  let allRows := (parts.map (·.rows)).flatten
  let le := fun a b => compareRows a b (k :: ks) != .gt
  have htp := compareRows_totalPreorderOn hc
  have htrans : ∀ a b c, a ∈ allRows → b ∈ allRows → c ∈ allRows →
      le a b = true → le b c = true → le a c = true := by
    intro a b c ha hb hc' hab hbc
    simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
    exact htp.trans a b c ha hb hc' hab hbc
  have htotal : ∀ a b, a ∈ allRows → b ∈ allRows → (le a b || le b a) = true := by
    intro a b _ _
    simp only [le, Bool.or_eq_true, bne_iff_ne, ne_eq]
    rw [compareRows_swap (k :: ks) b a]
    cases compareRows b a (k :: ks) <;> simp [Ordering.swap]
  have hrefl : ∀ a, le a a = true := fun a => by simp [le, compareRows_self]
  have hcomp_self : ∀ a ∈ allRows,
      Row.atCol a k.col ≠ .null → cellLe (Row.atCol a k.col) (Row.atCol a k.col) = true := by
    intro a ha hnn
    have hkc := hc k List.mem_cons_self a a ha ha hnn hnn
    cases hcmp : (Row.atCol a k.col).compare? (Row.atCol a k.col) with
    | none => simp [hcmp] at hkc
    | some o => exact cellLe_refl_of_compare? hcmp
  -- Step function equivalence preserving sortedness and membership in `allRows`
  have hfold : ∀ (ps : List (BoundedPartition k.col)) (acc : Table),
      (∀ p ∈ ps, ∀ r ∈ p.rows, r ∈ allRows) →
      (∀ a ∈ acc, a ∈ allRows) →
      acc.Pairwise (fun a b => le a b = true) →
      ps.foldl (fun acc part =>
        if acc.length == n then
          match acc.getLast? with
          | some thresh =>
            if ColZoneMap.worseThanRow k (!ks.isEmpty) thresh part.zoneMap then acc
            else part.rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc
          | none => acc
        else
          part.rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc) acc =
      (ps.map (·.rows)).flatten.foldl (fun a x => TopFetch.insertTopK le n x a) acc := by
    intro ps
    induction ps with
    | nil => intro acc _ _ _; rfl
    | cons part rest ih =>
      intro acc hps_mem hacc_mem hacc_pw
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.foldl_append]
      have hpart_mem : ∀ r ∈ part.rows, r ∈ allRows := hps_mem part List.mem_cons_self
      have hrest_mem : ∀ p ∈ rest, ∀ r ∈ p.rows, r ∈ allRows :=
        fun p hp => hps_mem p (List.mem_cons_of_mem part hp)
      have hstep_inv : ∀ (rows : Table) (a₀ : Table),
          (∀ r ∈ rows, r ∈ allRows) →
          (∀ a ∈ a₀, a ∈ allRows) →
          a₀.Pairwise (fun a b => le a b = true) →
          (∀ a ∈ rows.foldl (fun a x => TopFetch.insertTopK le n x a) a₀, a ∈ allRows) ∧
          (rows.foldl (fun a x => TopFetch.insertTopK le n x a) a₀).Pairwise (fun a b => le a b = true) := by
        intro rows
        induction rows with
        | nil => intro a₀ _ hm hp; exact ⟨hm, hp⟩
        | cons x xs ihx =>
          intro a₀ hxm ham hap
          simp only [List.foldl_cons]
          apply ihx
          · intro r hr; exact hxm r (List.mem_cons_of_mem x hr)
          · intro z hz
            rcases mem_insertTopK le n x a₀ hz with rfl | hmem
            · exact hxm z List.mem_cons_self
            · exact ham z hmem
          · exact insertTopK_pairwise htrans htotal n (hxm x List.mem_cons_self) ham hap
      have hstep_eq :
          (if acc.length == n then
            match acc.getLast? with
            | some thresh =>
              if ColZoneMap.worseThanRow k (!ks.isEmpty) thresh part.zoneMap then acc
              else part.rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc
            | none => acc
          else
            part.rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc) =
          part.rows.foldl (fun a x => TopFetch.insertTopK le n x a) acc := by
        split
        · next hlen_beq =>
          have hlen : acc.length = n := eq_of_beq hlen_beq
          cases hlast : acc.getLast? with
          | none =>
            simp only
            have hnil : acc = [] := List.getLast?_eq_none_iff.mp hlast
            subst hnil
            have hn0 : n = 0 := by simpa using hlen.symm
            subst hn0
            exact (foldl_insertTopK_eq_self le 0 part.rows [] rfl (by simp)).symm
          | some thresh =>
            simp only
            split
            · next hcert =>
              have hthresh_mem : thresh ∈ acc := List.mem_of_getLast? hlast
              have hthresh_all : thresh ∈ allRows := hacc_mem thresh hthresh_mem
              have hworse := ColZoneMap.worseThanRow_sound (ks := ks) part.valid
                (hcomp_self thresh hthresh_all) hcert
              have hle_last := pairwise_le_getLast (fun a _ => hrefl a) hacc_pw hlast
              symm
              apply foldl_insertTopK_eq_self le n part.rows acc hlen
              intro r hr a ha
              exact htrans a thresh r (hacc_mem a ha) hthresh_all (hpart_mem r hr)
                (hle_last a ha) (hworse r hr)
            · rfl
        · rfl
      rw [hstep_eq]
      have ⟨hm', hp'⟩ := hstep_inv part.rows acc hpart_mem hacc_mem hacc_pw
      exact ih _ hrest_mem hm' hp'
  unfold boundDrivenTopK
  rw [hfold parts [] (fun p hp r hr => List.mem_flatten.mpr ⟨p.rows, List.mem_map.mpr ⟨p, hp, rfl⟩, hr⟩)
      (by simp) .nil]
  exact boundedTopK_orderRows_eq (List.cons_ne_nil k ks) n allRows hc

/-! ## #30 Progressive limit planning -/

/-- Progressively scan partitions for `OFFSET offset FETCH fetch`, skipping partitions
wholly covered by `offset` and stopping immediately once `fetch` rows are emitted. -/
def progressiveLimit (offset fetch : Nat) : List Table → Table
  | [] => []
  | p :: ps =>
    if fetch == 0 then []
    else if p.length ≤ offset then
      progressiveLimit (offset - p.length) fetch ps
    else
      let taken := (p.drop offset).take fetch
      let rem := fetch - taken.length
      if rem == 0 then taken
      else taken ++ progressiveLimit 0 rem ps

/-- **#30 Soundness (Progressive Limit)**: Progressive partition-by-partition limit
planning produces the exact same rows as `limitRows (some fetch) (ps.flatten.drop offset)`. -/
theorem progressiveLimit_sound (offset fetch : Nat) (ps : List Table) :
    progressiveLimit offset fetch ps = limitRows (some fetch) (ps.flatten.drop offset) := by
  induction ps generalizing offset fetch with
  | nil => simp [progressiveLimit, limitRows]
  | cons p ps ih =>
    unfold progressiveLimit
    cases fetch with
    | zero => simp [limitRows]
    | succ m =>
      simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        List.flatten_cons, limitRows]
      by_cases hle : p.length ≤ offset
      · simp only [hle, ↓reduceIte]
        rw [ih, List.drop_append_eq_append_drop, List.drop_eq_nil_of_le hle, List.nil_append]
        rfl
      · simp only [hle, ↓reduceIte]
        have hlt : offset < p.length := Nat.lt_of_not_le hle
        rw [List.drop_append_eq_append_drop, Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt),
            List.drop_zero, List.take_append_eq_append_take]
        have hlen_drop : (p.drop offset).length = p.length - offset := List.length_drop
        split
        · next hrem =>
          have hge : m + 1 ≤ (p.drop offset).length := by
            simp only [List.length_take] at hrem
            omega
          have hzero : m + 1 - (p.drop offset).length = 0 := Nat.sub_eq_zero_of_le hge
          rw [hzero]
          simp
        · next hrem =>
          have hlt2 : (p.drop offset).length < m + 1 := by
            simp only [List.length_take] at hrem
            omega
          have hlen_take : ((p.drop offset).take (m + 1)).length = (p.drop offset).length := by
            simp only [List.length_take]; omega
          rw [hlen_take, ih]
          simp [limitRows]

/-- Progressive ordered limit over globally ordered partitions: sorts only partitions
needed to satisfy `(offset, fetch)` and stops immediately once `fetch` rows are emitted. -/
def progressiveOrderedLimit (keys : List SortKey) (offset fetch : Nat) : List Table → Table
  | [] => []
  | p :: ps =>
    if fetch == 0 then []
    else if p.length ≤ offset then
      progressiveOrderedLimit keys (offset - p.length) fetch ps
    else
      let taken := ((orderRows keys p).drop offset).take fetch
      let rem := fetch - taken.length
      if rem == 0 then taken
      else taken ++ progressiveOrderedLimit keys 0 rem ps

private theorem progressiveOrderedLimit_eq_progressiveLimit (keys : List SortKey)
    (offset fetch : Nat) (ps : List Table) :
    progressiveOrderedLimit keys offset fetch ps =
      progressiveLimit offset fetch (ps.map (orderRows keys)) := by
  induction ps generalizing offset fetch with
  | nil => rfl
  | cons p ps ih =>
    simp only [progressiveOrderedLimit, progressiveLimit, List.map_cons,
      (orderRows_perm keys p).length_eq]
    split
    · rfl
    · split
      · exact ih _ _
      · split
        · rfl
        · rw [ih]

/-- **#30 Soundness (Progressive Ordered Limit)**: On globally ordered partitions,
progressive ordered limit planning equals `limitRows (some fetch) ((orderRows keys ps.flatten).drop offset)`
without sorting or scanning partitions past the limit. -/
theorem progressiveOrderedLimit_sound {keys : List SortKey} (offset fetch : Nat)
    {ps : List Table}
    (hc : KeysComparable (· ∈ ps.flatten) keys)
    (hord : PartitionsOrdered keys ps) :
    progressiveOrderedLimit keys offset fetch ps =
      limitRows (some fetch) ((orderRows keys ps.flatten).drop offset) := by
  rw [progressiveOrderedLimit_eq_progressiveLimit, progressiveLimit_sound,
      ← orderedPartitionConcat_sound hc hord]
  rfl

/-! ## #31 Partition-local window evaluation -/

/-- Evaluate a window specification purely locally on each storage partition and
concatenate the outputs without cross-partition shuffling. -/
def partitionLocalWindow (w : Window) (ps : List Table) : Table :=
  (ps.map w.run).flatten

/-- Two-partition disjoint-domain split lemma for `Window.run`. -/
theorem window_run_append_of_disjoint (w : Window) {xs ys : Table}
    (hdisj : DisjointKeys (fun r => w.partitionBy.map (Row.atCol r)) xs ys) :
    w.run xs ++ w.run ys = w.run (xs ++ ys) := by
  unfold Window.run
  dsimp only
  let key := fun r => w.partitionBy.map (Row.atCol r)
  have hmap_disj : ∀ x ∈ xs.map key, ∀ y ∈ ys.map key, x ≠ y := by
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨r₁, hr₁, rfl⟩
    rcases List.mem_map.mp hy with ⟨r₂, hr₂, rfl⟩
    exact hdisj r₁ hr₁ r₂ hr₂
  rw [List.map_append, eraseDups_append_of_disjoint hmap_disj, List.flatMap_append]
  congr 1
  · apply List.flatMap_congr
    intro k hk
    have hk' : k ∈ xs.map key := SetEq.mem_eraseDups.mp hk
    rw [List.filter_append, filter_key_nil_of_disjoint hdisj hk', List.append_nil]
  · apply List.flatMap_congr
    intro k hk
    have hk' : k ∈ ys.map key := SetEq.mem_eraseDups.mp hk
    rw [List.filter_append, filter_key_nil_of_disjoint_symm hdisj hk', List.nil_append]

/-- **#31 Soundness (Partition-Local Window Evaluation)**: When storage partitions have
pairwise disjoint `w.partitionBy` domains, evaluating `w` independently on each partition
and concatenating equals `w.run ps.flatten`. -/
theorem partitionLocalWindow_sound (w : Window) {ps : List Table}
    (hdisj : DisjointKeyDomains (fun r => w.partitionBy.map (Row.atCol r)) ps) :
    partitionLocalWindow w ps = w.run ps.flatten := by
  induction ps with
  | nil => simp [partitionLocalWindow, Window.run, List.eraseDups, List.eraseDups.loop]
  | cons p ps ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hp, hps⟩
    simp only [partitionLocalWindow, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih hps]
    exact window_run_append_of_disjoint w (disjointKeys_flatten_right hp)

/-- Storage partitioning on any single column `c ∈ w.partitionBy` suffices to certify
disjoint window-partition key domains. -/
theorem disjointKeyDomains_of_col_mem_partitionBy {w : Window} {c : Nat}
    (hc : c ∈ w.partitionBy) {ps : List Table}
    (hcol : DisjointKeyDomains (fun r => [Row.atCol r c]) ps) :
    DisjointKeyDomains (fun r => w.partitionBy.map (Row.atCol r)) ps := by
  apply List.Pairwise.imp _ hcol
  intro p₁ p₂ h r₁ hr₁ r₂ hr₂ heq
  rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, hget⟩
  have hval := congrArg (fun row => row[idx]?) heq
  simp [List.getElem?_eq_getElem hidx, hget] at hval
  exact h r₁ hr₁ r₂ hr₂ (congrArg (fun v => [v]) hval)

/-! ## #32 Ordering-aware aggregate simplification -/

/-- O(1) head-row `MIN` / `MAX` reader for a table sorted with `NULLS LAST` on column `c`. -/
def orderedHeadNum (c : Nat) (t : Table) : Option ℚ :=
  match t with
  | [] => none
  | r :: _ => (Row.atCol r c).number?

private theorem min?_cons_of_le_all {q : ℚ} {qs : List ℚ} (h : ∀ x ∈ qs, q ≤ x) :
    (q :: qs).min? = some q := by
  rw [List.min?_cons']
  have hfold : ∀ (l : List ℚ), (∀ x ∈ l, q ≤ x) → l.foldl Min.min q = q := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      simp only [List.foldl_cons, min_eq_left (hx x List.mem_cons_self)]
      exact ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
  rw [hfold qs h]

private theorem max?_cons_of_ge_all {q : ℚ} {qs : List ℚ} (h : ∀ x ∈ qs, x ≤ q) :
    (q :: qs).max? = some q := by
  rw [List.max?_cons']
  have hfold : ∀ (l : List ℚ), (∀ x ∈ l, x ≤ q) → l.foldl Max.max q = q := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      simp only [List.foldl_cons, max_eq_left (hx x List.mem_cons_self)]
      exact ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
  rw [hfold qs h]

private theorem rat_le_of_sortKey_asc {c : Nat} {nf : Bool} {r₁ r₂ : Row} {q₁ q₂ : ℚ}
    (h1 : (Row.atCol r₁ c).number? = some q₁)
    (h2 : (Row.atCol r₂ c).number? = some q₂)
    (hle : (compareRows r₁ r₂ [{ col := c, descending := false, nullsFirst := nf }] != .gt) = true) :
    q₁ ≤ q₂ := by
  have hc1 : Row.atCol r₁ c = .num q₁ := by
    cases hv : Row.atCol r₁ c with
    | scalar a => cases a <;> simp [hv, Cell.number?] at h1; subst h1; rfl
    | array _ | record _ | map _ => simp [hv, Cell.number?] at h1
  have hc2 : Row.atCol r₂ c = .num q₂ := by
    cases hv : Row.atCol r₂ c with
    | scalar a => cases a <;> simp [hv, Cell.number?] at h2; subst h2; rfl
    | array _ | record _ | map _ => simp [hv, Cell.number?] at h2
  simp only [compareRows, SortKey.compareRows, hc1, hc2, Cell.num, Cell.null, Bool.false_eq_true,
    ↓reduceIte, Cell.compare?, reduceCtorEq] at hle
  by_contra hnot
  have hgt : q₂ < q₁ := lt_of_not_ge hnot
  have hne : q₁ ≠ q₂ := ne_of_gt hgt
  have hnotlt : ¬ q₁ < q₂ := not_lt_of_gt hgt
  simp [hne, hnotlt] at hle

private theorem rat_ge_of_sortKey_desc {c : Nat} {nf : Bool} {r₁ r₂ : Row} {q₁ q₂ : ℚ}
    (h1 : (Row.atCol r₁ c).number? = some q₁)
    (h2 : (Row.atCol r₂ c).number? = some q₂)
    (hle : (compareRows r₁ r₂ [{ col := c, descending := true, nullsFirst := nf }] != .gt) = true) :
    q₂ ≤ q₁ := by
  have hc1 : Row.atCol r₁ c = .num q₁ := by
    cases hv : Row.atCol r₁ c with
    | scalar a => cases a <;> simp [hv, Cell.number?] at h1; subst h1; rfl
    | array _ | record _ | map _ => simp [hv, Cell.number?] at h1
  have hc2 : Row.atCol r₂ c = .num q₂ := by
    cases hv : Row.atCol r₂ c with
    | scalar a => cases a <;> simp [hv, Cell.number?] at h2; subst h2; rfl
    | array _ | record _ | map _ => simp [hv, Cell.number?] at h2
  simp only [compareRows, SortKey.compareRows, hc1, hc2, Cell.num, Cell.null, ↓reduceIte,
    Cell.compare?, reduceCtorEq] at hle
  by_contra hnot
  have hgt : q₁ < q₂ := lt_of_not_ge hnot
  have hne : q₁ ≠ q₂ := ne_of_lt hgt
  have hne' : q₂ ≠ q₁ := hne.symm
  have hnotlt : ¬ q₂ < q₁ := not_lt_of_gt hgt
  simp [hne, hne', hnotlt] at hle

/-- **#32 Soundness (O(1) `MIN` from ASC `NULLS LAST` Sorted Table)**: When `t` is sorted
ascending with `NULLS LAST` on column `c` and column `c` holds numbers or NULLs,
`(Aggregate.min (.col c)).eval t` equals `orderedHeadNum c t` (reading only the head row). -/
theorem orderedMinHead_sound (c : Nat) (t : Table)
    (hnumOrNull : ∀ r ∈ t, Row.atCol r c = .null ∨ (Row.atCol r c).number?.isSome = true)
    (hsorted : t.Pairwise (fun a b =>
      (compareRows a b [{ col := c, descending := false, nullsFirst := false }] != .gt) = true)) :
    orderedHeadNum c t = (Aggregate.min (.col c)).eval t := by
  cases t with
  | nil => rfl
  | cons r rs =>
    rcases List.pairwise_cons.mp hsorted with ⟨hr_all, _⟩
    rcases hnumOrNull r List.mem_cons_self with hnull | hnum
    · -- Head row is NULL; with NULLS LAST, every subsequent row is also NULL.
      have hall_null : ∀ r' ∈ rs, Row.atCol r' c = .null := by
        intro r' hr'
        have hle := hr_all r' hr'
        by_contra hne
        simp [compareRows, SortKey.compareRows, hnull, Ne.symm hne] at hle
      have hnums : numbers (.col c) (r :: rs) = [] := by
        simp only [numbers, List.filterMap_cons, Expr.eval, hnull, Cell.null, Cell.number?,
          List.filterMap_eq_nil_iff]
        intro r' hr'
        simp [hall_null r' hr', Cell.null, Cell.number?]
      simp [orderedHeadNum, hnull, Cell.null, Cell.number?, Aggregate.eval, hnums]
    · cases hq : (Row.atCol r c).number? with
      | none => simp [hq] at hnum
      | some q =>
        simp only [orderedHeadNum, hq, Aggregate.eval, numbers, List.filterMap_cons, Expr.eval]
        symm
        apply min?_cons_of_le_all
        intro x hx
        rcases List.mem_filterMap.mp hx with ⟨r', hr', hq'⟩
        exact rat_le_of_sortKey_asc hq hq' (hr_all r' hr')

/-- **#32 Soundness (O(1) `MAX` from DESC `NULLS LAST` Sorted Table)**: When `t` is sorted
descending with `NULLS LAST` on column `c` and column `c` holds numbers or NULLs,
`(Aggregate.max (.col c)).eval t` equals `orderedHeadNum c t` (reading only the head row). -/
theorem orderedMaxHead_sound (c : Nat) (t : Table)
    (hnumOrNull : ∀ r ∈ t, Row.atCol r c = .null ∨ (Row.atCol r c).number?.isSome = true)
    (hsorted : t.Pairwise (fun a b =>
      (compareRows a b [{ col := c, descending := true, nullsFirst := false }] != .gt) = true)) :
    orderedHeadNum c t = (Aggregate.max (.col c)).eval t := by
  cases t with
  | nil => rfl
  | cons r rs =>
    rcases List.pairwise_cons.mp hsorted with ⟨hr_all, _⟩
    rcases hnumOrNull r List.mem_cons_self with hnull | hnum
    · have hall_null : ∀ r' ∈ rs, Row.atCol r' c = .null := by
        intro r' hr'
        have hle := hr_all r' hr'
        by_contra hne
        simp [compareRows, SortKey.compareRows, hnull, Ne.symm hne] at hle
      have hnums : numbers (.col c) (r :: rs) = [] := by
        simp only [numbers, List.filterMap_cons, Expr.eval, hnull, Cell.null, Cell.number?,
          List.filterMap_eq_nil_iff]
        intro r' hr'
        simp [hall_null r' hr', Cell.null, Cell.number?]
      simp [orderedHeadNum, hnull, Cell.null, Cell.number?, Aggregate.eval, hnums]
    · cases hq : (Row.atCol r c).number? with
      | none => simp [hq] at hnum
      | some q =>
        simp only [orderedHeadNum, hq, Aggregate.eval, numbers, List.filterMap_cons, Expr.eval]
        symm
        apply max?_cons_of_ge_all
        intro x hx
        rcases List.mem_filterMap.mp hx with ⟨r', hr', hq'⟩
        exact rat_ge_of_sortKey_desc hq hq' (hr_all r' hr')

/-- Find the first non-empty partition's head numeric value (for `MIN` on ASC-ordered
or `MAX` on DESC-ordered `NULLS LAST` partitions). -/
def orderedFirstPartitionNum (c : Nat) : List Table → Option ℚ
  | [] => none
  | p :: ps =>
    match p with
    | [] => orderedFirstPartitionNum c ps
    | r :: _ => (Row.atCol r c).number?

private theorem pairwise_flatten_of_ordered {keys : List SortKey} {ps : List Table}
    (hord : PartitionsOrdered keys ps)
    (hlocal : ∀ p ∈ ps, p.Pairwise (fun a b => (compareRows a b keys != .gt) = true)) :
    ps.flatten.Pairwise (fun a b => (compareRows a b keys != .gt) = true) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rcases List.pairwise_cons.mp hord with ⟨hp, hps⟩
    simp only [List.flatten_cons, List.pairwise_append]
    refine ⟨hlocal p List.mem_cons_self,
            ih hps (fun q hq => hlocal q (List.mem_cons_of_mem p hq)), ?_⟩
    exact orderedBefore_flatten_right hp

private theorem orderedFirstPartitionNum_eq_head (c : Nat) (ps : List Table) :
    orderedFirstPartitionNum c ps = orderedHeadNum c ps.flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | nil => simpa [orderedFirstPartitionNum] using ih
    | cons r rs => rfl

/-- **#32 Soundness (Partitioned Ordered `MIN`)**: On globally ASC `NULLS LAST` ordered
and locally sorted partitions, `MIN(col c)` is read in O(1) from the first non-empty partition. -/
theorem orderedMinPartitions_sound (c : Nat) (ps : List Table)
    (hnumOrNull : ∀ r ∈ ps.flatten, Row.atCol r c = .null ∨ (Row.atCol r c).number?.isSome = true)
    (hord : PartitionsOrdered [{ col := c, descending := false, nullsFirst := false }] ps)
    (hlocal : ∀ p ∈ ps, p.Pairwise (fun a b =>
      (compareRows a b [{ col := c, descending := false, nullsFirst := false }] != .gt) = true)) :
    orderedFirstPartitionNum c ps = (Aggregate.min (.col c)).eval ps.flatten := by
  rw [orderedFirstPartitionNum_eq_head]
  exact orderedMinHead_sound c ps.flatten hnumOrNull (pairwise_flatten_of_ordered hord hlocal)

/-- **#32 Soundness (Partitioned Ordered `MAX`)**: On globally DESC `NULLS LAST` ordered
and locally sorted partitions, `MAX(col c)` is read in O(1) from the first non-empty partition. -/
theorem orderedMaxPartitions_sound (c : Nat) (ps : List Table)
    (hnumOrNull : ∀ r ∈ ps.flatten, Row.atCol r c = .null ∨ (Row.atCol r c).number?.isSome = true)
    (hord : PartitionsOrdered [{ col := c, descending := true, nullsFirst := false }] ps)
    (hlocal : ∀ p ∈ ps, p.Pairwise (fun a b =>
      (compareRows a b [{ col := c, descending := true, nullsFirst := false }] != .gt) = true)) :
    orderedFirstPartitionNum c ps = (Aggregate.max (.col c)).eval ps.flatten := by
  rw [orderedFirstPartitionNum_eq_head]
  exact orderedMaxHead_sound c ps.flatten hnumOrNull (pairwise_flatten_of_ordered hord hlocal)

/-- **#32 Soundness (Intra-Aggregate Order & Redundant Distinct Elimination)**:
Reuses `AggCall.simplify_sound` from `SummonDB.Rules.Aggregate.Simplify` to eliminate
redundant intra-aggregate `ORDER BY` (and `DISTINCT` on `MIN`/`MAX`) over partitioned tables. -/
theorem simplifyOrderedAggCall_sound (c : AggCall) (ps : List Table) :
    c.simplify.run ps.flatten = c.run ps.flatten :=
  c.simplify_sound ps.flatten

/-! ## #33 Per-group aggregate upper-bound pruning -/

/-- Partial aggregate state carrying a group key and certified lower/upper bounds
`[lower, upper]` on its true final aggregate score `final(groupKey)`. -/
structure GroupScoreBound where
  groupKey : Row
  lower : ℚ
  upper : ℚ
  deriving Repr, DecidableEq

/-- Validity of a group's certified score interval with respect to `final`. -/
def GroupScoreBound.Valid (final : Row → ℚ) (g : GroupScoreBound) : Prop :=
  g.lower ≤ final g.groupKey ∧ final g.groupKey ≤ g.upper

/-- Descending comparator on rational scores (`b ≤ a`). -/
def ratDescLe (a b : ℚ) : Bool := decide (b ≤ a)

/-- Descending comparator on `GroupScoreBound` induced by an actual score function `final`. -/
def scoreDescLe (final : Row → ℚ) (a b : GroupScoreBound) : Bool :=
  decide (final b.groupKey ≤ final a.groupKey)

private theorem ratDescLe_trans (a b c : ℚ)
    (hab : ratDescLe a b = true) (hbc : ratDescLe b c = true) :
    ratDescLe a c = true := by
  simp only [ratDescLe, decide_eq_true_eq] at hab hbc ⊢
  exact le_trans hbc hab

private theorem ratDescLe_total (a b : ℚ) :
    (ratDescLe a b || ratDescLe b a) = true := by
  simp only [ratDescLe, Bool.or_eq_true, decide_eq_true_eq]
  exact le_total b a

private theorem scoreDescLe_trans (final : Row → ℚ) (a b c : GroupScoreBound)
    (hab : scoreDescLe final a b = true) (hbc : scoreDescLe final b c = true) :
    scoreDescLe final a c = true := by
  simp only [scoreDescLe, decide_eq_true_eq] at hab hbc ⊢
  exact le_trans hbc hab

private theorem scoreDescLe_total (final : Row → ℚ) (a b : GroupScoreBound) :
    (scoreDescLe final a b || scoreDescLe final b a) = true := by
  simp only [scoreDescLe, Bool.or_eq_true, decide_eq_true_eq]
  exact le_total (final b.groupKey) (final a.groupKey)

/-- Compute the `k`-th highest certified lower bound `L_k` among `gs`
(1-indexed: returns `none` when `k = 0` or `k > gs.length`). -/
def kthLowerBound (k : Nat) (gs : List GroupScoreBound) : Option ℚ :=
  if k == 0 then none
  else (gs.map (·.lower) |>.mergeSort ratDescLe)[k - 1]?

/-- Filter out any candidate group `g` whose certified upper bound is strictly below
the `k`-th highest certified lower bound `L_k` (`g.upper < L_k`). When `L_k` is `none`,
all candidates are retained. -/
def pruneAggCandidates (k : Nat) (gs : List GroupScoreBound) : List GroupScoreBound :=
  match kthLowerBound k gs with
  | none => gs
  | some lk => gs.filter (fun g => decide (lk ≤ g.upper))

/-- Key specification lemma for `kthLowerBound`: if `L_k = some lk`, then `0 < k ≤ gs.length`
and at least `k` groups in `gs` have certified lower bound `≥ lk`. -/
theorem kthLowerBound_spec {k : Nat} {gs : List GroupScoreBound} {lk : ℚ}
    (hk : kthLowerBound k gs = some lk) :
    0 < k ∧ k ≤ gs.length ∧
      k ≤ (gs.filter (fun g => decide (lk ≤ g.lower))).length := by
  unfold kthLowerBound at hk
  by_cases h0 : k == 0
  · simp [h0] at hk
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hk
    have hkpos : 0 < k := by
      have hne : k ≠ 0 := by simpa using h0
      omega
    set sorted := (gs.map (·.lower)).mergeSort ratDescLe
    have hperm : sorted.Perm (gs.map (·.lower)) :=
      List.mergeSort_perm (gs.map (·.lower)) ratDescLe
    have hpw : sorted.Pairwise (fun a b => ratDescLe a b = true) :=
      List.sorted_mergeSort ratDescLe_trans ratDescLe_total (gs.map (·.lower))
    have hlen_sorted : sorted.length = gs.length := by
      simpa using hperm.length_eq
    rcases List.getElem?_eq_some_iff.mp hk with ⟨hlt, hget⟩
    have hkle : k ≤ gs.length := by omega
    have htake_len : (sorted.take k).length = k := by
      rw [List.length_take]; omega
    have htake_all : ∀ x ∈ sorted.take k, decide (lk ≤ x) = true := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi_lt : i < k := by omega
      have hidx_le : i ≤ k - 1 := by omega
      simp only [decide_eq_true_eq]
      rcases Nat.eq_or_lt_of_le hidx_le with rfl | hlt_idx
      · rw [hget]
      · have hrel := List.pairwise_iff_getElem.mp hpw i (k - 1) (by omega) hlt hlt_idx
        simp only [ratDescLe, decide_eq_true_eq, hget] at hrel
        exact hrel
    have htake_filt : (sorted.take k).filter (fun x => decide (lk ≤ x)) = sorted.take k :=
      List.filter_eq_self.mpr htake_all
    have hsub : List.Sublist (sorted.take k) sorted := List.take_sublist k sorted
    have hcount_sorted : k ≤ (sorted.filter (fun x => decide (lk ≤ x))).length := by
      calc k = (sorted.take k).length := htake_len.symm
        _ = ((sorted.take k).filter (fun x => decide (lk ≤ x))).length := by rw [htake_filt]
        _ ≤ (sorted.filter (fun x => decide (lk ≤ x))).length := (hsub.filter _).length_le
    have hcount_map :
        (sorted.filter (fun x => decide (lk ≤ x))).length =
          ((gs.map (·.lower)).filter (fun x => decide (lk ≤ x))).length :=
      (hperm.filter (fun x => decide (lk ≤ x))).length_eq
    have hfilt_map :
        ((gs.map (·.lower)).filter (fun x => decide (lk ≤ x))).length =
          (gs.filter (fun g => decide (lk ≤ g.lower))).length := by
      rw [List.filter_map, List.length_map]; rfl
    exact ⟨hkpos, hkle, by rw [← hfilt_map, ← hcount_map]; exact hcount_sorted⟩

private theorem mergeSort_filter_eq_filter_mergeSort {α : Type} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (Q : α → Bool)
    (xs : List α) :
    (xs.mergeSort le).filter Q = (xs.filter Q).mergeSort le := by
  apply eq_of_sorted_perm_filter_eqv_sub htotal
  · exact (List.sorted_mergeSort htrans htotal xs).filter Q
  · exact List.sorted_mergeSort htrans htotal (xs.filter Q)
  · exact ((List.mergeSort_perm xs le).filter Q).trans
      (List.mergeSort_perm (xs.filter Q) le).symm
  · intro p
    rw [List.filter_filter]
    have hcomm : ∀ l : List α,
        l.filter (fun a => TopFetch.eqv le p a && Q a) =
          (l.filter (TopFetch.eqv le p)).filter Q := by
      intro l; simp [List.filter_filter, Bool.and_comm]
    rw [hcomm, mergeSort_filter_eqv_sub htrans htotal p xs, ← hcomm]
    rw [mergeSort_filter_eqv_sub htrans htotal p (xs.filter Q), List.filter_filter]

private theorem pairwise_filter_append_of_threshold {final : Row → ℚ} {lk : ℚ}
    {l : List GroupScoreBound}
    (hpw : l.Pairwise (fun a b => scoreDescLe final a b = true)) :
    l = l.filter (fun g => decide (lk ≤ final g.groupKey)) ++
        l.filter (fun g => !decide (lk ≤ final g.groupKey)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hx_all, hxs_pw⟩
    have ih' := ih hxs_pw
    by_cases hge : lk ≤ final x.groupKey
    · simp only [List.filter_cons, decide_eq_true hge, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.cons_append]
      congr 1
    · have hlt : final x.groupKey < lk := lt_of_not_ge hge
      have hnil : xs.filter (fun g => decide (lk ≤ final g.groupKey)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        have hxy := hx_all y hy
        simp only [scoreDescLe, decide_eq_true_eq] at hxy
        exact not_le_of_gt (lt_of_le_of_lt hxy hlt)
      simp only [List.filter_cons, decide_eq_false hge, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte, hnil, List.nil_append]
      congr 1
      rw [hnil] at ih'
      simpa [List.nil_append] using ih'

private theorem take_eq_filter_take_of_threshold {final : Row → ℚ} {lk : ℚ} {k : Nat}
    {l : List GroupScoreBound}
    (hpw : l.Pairwise (fun a b => scoreDescLe final a b = true))
    (hcount : k ≤ (l.filter (fun g => decide (lk ≤ final g.groupKey))).length) :
    l.take k = (l.filter (fun g => decide (lk ≤ final g.groupKey))).take k := by
  conv_lhs => rw [pairwise_filter_append_of_threshold (lk := lk) hpw]
  rw [List.take_append_eq_append_take, Nat.sub_eq_zero_of_le hcount, List.take_zero,
    List.append_nil]

private theorem filter_length_mono {α : Type} {p q : α → Bool} {l : List α}
    (himp : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hxs := ih (fun a ha => himp a (List.mem_cons_of_mem x ha))
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases hq : q x <;> simp <;> omega
    | true =>
      have hq : q x = true := himp x List.mem_cons_self hp
      simp [hq]; omega

private theorem mem_topK_ge_of_kthLowerBound {k : Nat} {gs : List GroupScoreBound}
    {final : Row → ℚ} {lk : ℚ}
    (hk : kthLowerBound k gs = some lk)
    (hlow : ∀ g ∈ gs, g.lower ≤ final g.groupKey) :
    ∀ g ∈ (gs.mergeSort (scoreDescLe final)).take k, lk ≤ final g.groupKey := by
  have ⟨_, _, hcnt_low⟩ := kthLowerBound_spec hk
  have hcnt_final_gs : k ≤ (gs.filter (fun g => decide (lk ≤ final g.groupKey))).length :=
    le_trans hcnt_low (filter_length_mono fun g hg hge => by
      simp only [decide_eq_true_eq] at hge ⊢
      exact le_trans hge (hlow g hg))
  have hpw := List.sorted_mergeSort (scoreDescLe_trans final) (scoreDescLe_total final) gs
  have hperm := List.mergeSort_perm gs (scoreDescLe final)
  have hcnt_sorted :
      k ≤ ((gs.mergeSort (scoreDescLe final)).filter (fun g => decide (lk ≤ final g.groupKey))).length := by
    rwa [(hperm.filter _).length_eq]
  rw [take_eq_filter_take_of_threshold hpw hcnt_sorted]
  intro g hg
  have hf := List.mem_of_mem_take hg
  exact of_decide_eq_true (List.mem_filter.mp hf).2

private theorem pruneByUpper_topK_eq {k : Nat} {gs : List GroupScoreBound}
    {final : Row → ℚ} {lk : ℚ} (upperBound : GroupScoreBound → ℚ)
    (hk : kthLowerBound k gs = some lk)
    (hlow : ∀ g ∈ gs, g.lower ≤ final g.groupKey)
    (hup : ∀ g ∈ gs, final g.groupKey ≤ upperBound g) :
    ((gs.filter (fun g => decide (lk ≤ upperBound g))).mergeSort (scoreDescLe final)).take k =
      (gs.mergeSort (scoreDescLe final)).take k := by
  let Q : GroupScoreBound → Bool := fun g => decide (lk ≤ final g.groupKey)
  let keep : GroupScoreBound → Bool := fun g => decide (lk ≤ upperBound g)
  have ⟨_, _, hcnt_low⟩ := kthLowerBound_spec hk
  have hcnt_Q : k ≤ (gs.filter Q).length :=
    le_trans hcnt_low (filter_length_mono fun h hh hge => by
      simp only [Q, decide_eq_true_eq] at hge ⊢
      exact le_trans hge (hlow h hh))
  have hkeep_filter : (gs.filter keep).filter Q = gs.filter Q := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro h hh
    simp only [Q, keep]
    by_cases hge : lk ≤ final h.groupKey
    · simp [decide_eq_true hge, decide_eq_true (le_trans hge (hup h hh))]
    · simp [decide_eq_false hge]
  have hperm_orig := List.mergeSort_perm gs (scoreDescLe final)
  have hperm_pruned := List.mergeSort_perm (gs.filter keep) (scoreDescLe final)
  have hpw_orig := List.sorted_mergeSort (scoreDescLe_trans final) (scoreDescLe_total final) gs
  have hpw_pruned := List.sorted_mergeSort (scoreDescLe_trans final) (scoreDescLe_total final) (gs.filter keep)
  have hcnt_orig : k ≤ ((gs.mergeSort (scoreDescLe final)).filter Q).length := by
    rwa [(hperm_orig.filter Q).length_eq]
  have hcnt_pruned : k ≤ (((gs.filter keep).mergeSort (scoreDescLe final)).filter Q).length := by
    rw [(hperm_pruned.filter Q).length_eq, hkeep_filter]
    exact hcnt_Q
  rw [take_eq_filter_take_of_threshold hpw_pruned hcnt_pruned,
      take_eq_filter_take_of_threshold hpw_orig hcnt_orig,
      mergeSort_filter_eq_filter_mergeSort (scoreDescLe_trans final) (scoreDescLe_total final) Q,
      mergeSort_filter_eq_filter_mergeSort (scoreDescLe_trans final) (scoreDescLe_total final) Q,
      hkeep_filter]

/-- **#33 Cannot-Enter-Top-K Lemma**: Every group pruned by `g.upper < L_k` has at least
`k` groups in `gs` with strictly higher final score, and cannot appear in the true Top-K. -/
theorem pruneAggCandidates_cannot_enter_topK {k : Nat} {gs : List GroupScoreBound}
    {final : Row → ℚ} {lk : ℚ} {g : GroupScoreBound}
    (hk : kthLowerBound k gs = some lk)
    (hvalid : ∀ h ∈ gs, h.Valid final)
    (hg : g ∈ gs) (hprune : g.upper < lk) :
    k ≤ (gs.filter (fun h => decide (final g.groupKey < final h.groupKey))).length ∧
      g ∉ (gs.mergeSort (scoreDescLe final)).take k := by
  have ⟨_, _, hcnt_low⟩ := kthLowerBound_spec hk
  have hg_lt : final g.groupKey < lk := lt_of_le_of_lt (hvalid g hg).2 hprune
  constructor
  · refine le_trans hcnt_low (filter_length_mono ?_)
    intro h hh hge
    simp only [decide_eq_true_eq] at hge ⊢
    exact lt_of_lt_of_le hg_lt (le_trans hge (hvalid h hh).1)
  · intro hmem
    have hge : lk ≤ final g.groupKey :=
      mem_topK_ge_of_kthLowerBound hk (fun h hh => (hvalid h hh).1) g hmem
    exact not_lt_of_ge hge hg_lt

/-- **#33 Main Soundness Theorem**: Pruning every candidate group with `g.upper < L_k`
preserves the exact Top-K result (including stable tie order) for any final score
function consistent with the certified `[lower, upper]` bounds. -/
theorem pruneAggCandidates_topK_eq (k : Nat) (gs : List GroupScoreBound)
    (final : Row → ℚ) (hvalid : ∀ g ∈ gs, g.Valid final) :
    ((pruneAggCandidates k gs).mergeSort (scoreDescLe final)).take k =
      (gs.mergeSort (scoreDescLe final)).take k := by
  unfold pruneAggCandidates
  cases hk : kthLowerBound k gs with
  | none => rfl
  | some lk =>
    exact pruneByUpper_topK_eq (·.upper) hk
      (fun g hg => (hvalid g hg).1) (fun g hg => (hvalid g hg).2)

/-- **#33 Winner Retention Corollary**: Every group in the true Top-K is retained by
`pruneAggCandidates k gs`. -/
theorem pruneAggCandidates_retains_topK (k : Nat) (gs : List GroupScoreBound)
    (final : Row → ℚ) (hvalid : ∀ g ∈ gs, g.Valid final) :
    ∀ g ∈ (gs.mergeSort (scoreDescLe final)).take k, g ∈ pruneAggCandidates k gs := by
  intro g hg
  rw [← pruneAggCandidates_topK_eq k gs final hvalid] at hg
  exact (List.mergeSort_perm (pruneAggCandidates k gs) (scoreDescLe final)).subset
    (List.mem_of_mem_take hg)

/-- File-level delta-skip predicate: given a delta file whose certified maximum
non-negative contribution to any group is `delta ≥ 0`, returns `true` when `L_k` exists
and every group currently below `L_k` still satisfies `g.upper + delta < L_k`, so the
file cannot push any outside group into the Top-K. -/
def canSkipDeltaFile (k : Nat) (gs : List GroupScoreBound) (delta : ℚ) : Bool :=
  match kthLowerBound k gs with
  | none => false
  | some lk =>
    decide (0 ≤ delta) &&
    gs.all (fun g => decide (lk ≤ g.lower) || decide (g.upper + delta < lk))

/-- Per-group delta-file skip predicate: returns `true` when a group's current upper
bound plus the sum of remaining delta file upper bounds is strictly below `L_k`. -/
def canSkipDeltaFileForGroup (k : Nat) (gs : List GroupScoreBound)
    (g : GroupScoreBound) (remDeltas : List ℚ) : Bool :=
  match kthLowerBound k gs with
  | none => false
  | some lk => decide (g.upper + remDeltas.sum < lk)

/-- Prune all candidate groups whose current upper bound plus the sum of remaining
delta file upper bounds `remDeltas.sum` is strictly below `L_k`. -/
def pruneAggCandidatesWithDelta (k : Nat) (gs : List GroupScoreBound)
    (remDeltas : List ℚ) : List GroupScoreBound :=
  match kthLowerBound k gs with
  | none => gs
  | some lk => gs.filter (fun g => decide (lk ≤ g.upper + remDeltas.sum))

/-- **#33 File-Level Delta Skip Soundness**: When `canSkipDeltaFile k gs delta = true`
and a delta file contributes between `0` and `delta` to each group's score
(`preScore ≤ final ≤ preScore + delta`), then:
1. No group with `g.lower < L_k` can enter the Top-K of `final`.
2. Every Top-K winner under both `final` and `preScore` lies in
   `gs.filter (fun g => decide (L_k ≤ g.lower))`.
3. Whenever exactly `k` groups already satisfy `L_k ≤ g.lower`, skipping the delta file
   yields the exact same set of Top-K winners (a permutation of `final`'s Top-K). -/
theorem canSkipDeltaFile_sound {k : Nat} {gs : List GroupScoreBound} {delta : ℚ} {lk : ℚ}
    {preScore final : Row → ℚ}
    (hk : kthLowerBound k gs = some lk)
    (hskip : canSkipDeltaFile k gs delta = true)
    (hvalid : ∀ g ∈ gs, g.Valid preScore)
    (hdelta : ∀ g ∈ gs,
      preScore g.groupKey ≤ final g.groupKey ∧
      final g.groupKey ≤ preScore g.groupKey + delta) :
    (∀ g ∈ (gs.mergeSort (scoreDescLe final)).take k, lk ≤ g.lower) ∧
    (∀ g ∈ (gs.mergeSort (scoreDescLe preScore)).take k, lk ≤ g.lower) ∧
    ((gs.filter (fun g => decide (lk ≤ g.lower))).length = k →
      ((gs.mergeSort (scoreDescLe final)).take k).Perm
        ((gs.mergeSort (scoreDescLe preScore)).take k)) := by
  unfold canSkipDeltaFile at hskip
  rw [hk] at hskip
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hskip
  rcases hskip with ⟨hdelta_nn, hall⟩
  have hlow_final : ∀ g ∈ gs, g.lower ≤ final g.groupKey :=
    fun g hg => le_trans (hvalid g hg).1 (hdelta g hg).1
  have hsub_final : ∀ g ∈ (gs.mergeSort (scoreDescLe final)).take k, lk ≤ g.lower := by
    intro g hg_top
    have hg_mem : g ∈ gs :=
      (List.mergeSort_perm gs (scoreDescLe final)).subset (List.mem_of_mem_take hg_top)
    rcases hall g hg_mem with hge | hlt
    · exact hge
    · have hf_le : final g.groupKey ≤ g.upper + delta :=
        le_trans (hdelta g hg_mem).2 (add_le_add_right (hvalid g hg_mem).2 delta)
      have hf_lt : final g.groupKey < lk := lt_of_le_of_lt hf_le hlt
      have hf_ge : lk ≤ final g.groupKey := mem_topK_ge_of_kthLowerBound hk hlow_final g hg_top
      exact absurd hf_lt (not_lt_of_ge hf_ge)
  have hsub_pre : ∀ g ∈ (gs.mergeSort (scoreDescLe preScore)).take k, lk ≤ g.lower := by
    intro g hg_top
    have hg_mem : g ∈ gs :=
      (List.mergeSort_perm gs (scoreDescLe preScore)).subset (List.mem_of_mem_take hg_top)
    rcases hall g hg_mem with hge | hlt
    · exact hge
    · have hp_le : preScore g.groupKey ≤ g.upper + delta :=
        le_trans (hvalid g hg_mem).2 (le_add_of_nonneg_right hdelta_nn)
      have hp_lt : preScore g.groupKey < lk := lt_of_le_of_lt hp_le hlt
      have hp_ge : lk ≤ preScore g.groupKey :=
        mem_topK_ge_of_kthLowerBound hk (fun h hh => (hvalid h hh).1) g hg_top
      exact absurd hp_lt (not_lt_of_ge hp_ge)
  refine ⟨hsub_final, hsub_pre, ?_⟩
  intro hcard
  have hperm_to_S : ∀ (f : Row → ℚ),
      (∀ g ∈ (gs.mergeSort (scoreDescLe f)).take k, lk ≤ g.lower) →
      ((gs.mergeSort (scoreDescLe f)).take k).Perm
        (gs.filter (fun g => decide (lk ≤ g.lower))) := by
    intro f hf_sub
    let P : GroupScoreBound → Bool := fun g => decide (lk ≤ g.lower)
    have hperm_f := List.mergeSort_perm gs (scoreDescLe f)
    have hlen_f : ((gs.mergeSort (scoreDescLe f)).take k).length = k := by
      rw [List.length_take, hperm_f.length_eq]
      exact Nat.min_eq_left (kthLowerBound_spec hk).2.1
    have hsublist :
        List.Sublist ((gs.mergeSort (scoreDescLe f)).take k)
          ((gs.mergeSort (scoreDescLe f)).filter P) := by
      have hf_eq : ((gs.mergeSort (scoreDescLe f)).take k).filter P =
          (gs.mergeSort (scoreDescLe f)).take k :=
        List.filter_eq_self.mpr (fun g hg => decide_eq_true (hf_sub g hg))
      rw [← hf_eq]
      exact (List.take_sublist k _).filter P
    have hlen_eq : ((gs.mergeSort (scoreDescLe f)).take k).length =
        ((gs.mergeSort (scoreDescLe f)).filter P).length := by
      rw [hlen_f, (hperm_f.filter P).length_eq, hcard]
    have heq : (gs.mergeSort (scoreDescLe f)).take k = (gs.mergeSort (scoreDescLe f)).filter P :=
      List.Sublist.eq_of_length hsublist hlen_eq
    rw [heq]
    exact hperm_f.filter P
  exact (hperm_to_S final hsub_final).trans (hperm_to_S preScore hsub_pre).symm

/-- **#33 Group Remaining-Delta Skip Soundness**: If a group's current upper bound plus
the sum of remaining delta file upper bounds is strictly below `L_k`, that group cannot
enter the true Top-K. -/
theorem canSkipDeltaFileForGroup_sound {k : Nat} {gs : List GroupScoreBound}
    {final : Row → ℚ} {g : GroupScoreBound} {remDeltas : List ℚ}
    (hlow : ∀ h ∈ gs, h.lower ≤ final h.groupKey)
    (hup : ∀ h ∈ gs, final h.groupKey ≤ h.upper + remDeltas.sum)
    (hg : g ∈ gs)
    (hskip : canSkipDeltaFileForGroup k gs g remDeltas = true) :
    g ∉ (gs.mergeSort (scoreDescLe final)).take k := by
  unfold canSkipDeltaFileForGroup at hskip
  cases hk : kthLowerBound k gs with
  | none => simp [hk] at hskip
  | some lk =>
    rw [hk] at hskip
    simp only [decide_eq_true_eq] at hskip
    intro hmem
    have hge : lk ≤ final g.groupKey := mem_topK_ge_of_kthLowerBound hk hlow g hmem
    exact not_lt_of_ge hge (lt_of_le_of_lt (hup g hg) hskip)

/-- **#33 Remaining-Delta Pruning Soundness (Exact Top-K Equality)**: Pruning all groups
whose current upper bound plus `remDeltas.sum` is strictly below `L_k` preserves the
exact Top-K list (including stable ties). -/
theorem skipGroupWithRemainingDeltas_topK_eq (k : Nat) (gs : List GroupScoreBound)
    (final : Row → ℚ) (remDeltas : List ℚ)
    (hlow : ∀ g ∈ gs, g.lower ≤ final g.groupKey)
    (hup : ∀ g ∈ gs, final g.groupKey ≤ g.upper + remDeltas.sum) :
    ((pruneAggCandidatesWithDelta k gs remDeltas).mergeSort (scoreDescLe final)).take k =
      (gs.mergeSort (scoreDescLe final)).take k := by
  unfold pruneAggCandidatesWithDelta
  cases hk : kthLowerBound k gs with
  | none => rfl
  | some lk =>
    exact pruneByUpper_topK_eq (fun g => g.upper + remDeltas.sum) hk hlow hup

/-- **#33 Unaffected-Winners Delta File Skip (Exact Top-K List Equality)**: If a delta
file with bound `delta ≥ 0` can only affect groups whose upper bound plus `delta` remains
strictly below `L_k`, leaving every other group unchanged, then skipping the file yields
the exact same Top-K list including stable ties. -/
theorem skipUnaffectedDeltaFile_topK_eq {k : Nat} {gs : List GroupScoreBound} {delta : ℚ}
    {lk : ℚ} {preScore final : Row → ℚ}
    (hk : kthLowerBound k gs = some lk)
    (hvalid : ∀ g ∈ gs, g.Valid preScore)
    (hbound : ∀ g ∈ gs,
      (g.upper + delta < lk → final g.groupKey ≤ g.upper + delta) ∧
      (lk ≤ g.upper + delta → final g.groupKey = preScore g.groupKey))
    (hdelta_nn : 0 ≤ delta) :
    (gs.mergeSort (scoreDescLe final)).take k =
      (gs.mergeSort (scoreDescLe preScore)).take k := by
  let Q : GroupScoreBound → Bool := fun g => decide (lk ≤ preScore g.groupKey)
  have hQ_final : ∀ g ∈ gs, decide (lk ≤ final g.groupKey) = Q g := by
    intro g hg
    by_cases hlt : g.upper + delta < lk
    · have h1 : final g.groupKey < lk := lt_of_le_of_lt ((hbound g hg).1 hlt) hlt
      have h2 : preScore g.groupKey < lk :=
        lt_of_le_of_lt (le_trans (hvalid g hg).2 (le_add_of_nonneg_right hdelta_nn)) hlt
      simp [Q, not_le_of_gt h1, not_le_of_gt h2]
    · have heq := (hbound g hg).2 (le_of_not_gt hlt)
      simp [Q, heq]
  have hQ_eq_scores : ∀ g ∈ gs, Q g = true → final g.groupKey = preScore g.groupKey := by
    intro g hg hq
    simp only [Q, decide_eq_true_eq] at hq
    have hge : lk ≤ g.upper + delta :=
      le_trans hq (le_trans (hvalid g hg).2 (le_add_of_nonneg_right hdelta_nn))
    exact (hbound g hg).2 hge
  have ⟨_, _, hcnt_low⟩ := kthLowerBound_spec hk
  have hcnt_Q : k ≤ (gs.filter Q).length :=
    le_trans hcnt_low (filter_length_mono fun h hh hge => by
      simp only [Q, decide_eq_true_eq] at hge ⊢
      exact le_trans hge (hvalid h hh).1)
  have hfilt_eq : gs.filter (fun g => decide (lk ≤ final g.groupKey)) = gs.filter Q :=
    List.filter_congr (fun g hg => hQ_final g hg)
  have hpw_pre := List.sorted_mergeSort (scoreDescLe_trans preScore) (scoreDescLe_total preScore) gs
  have hpw_fin := List.sorted_mergeSort (scoreDescLe_trans final) (scoreDescLe_total final) gs
  have hperm_pre := List.mergeSort_perm gs (scoreDescLe preScore)
  have hperm_fin := List.mergeSort_perm gs (scoreDescLe final)
  have hcnt_pre : k ≤ ((gs.mergeSort (scoreDescLe preScore)).filter Q).length := by
    rwa [(hperm_pre.filter Q).length_eq]
  have hcnt_fin : k ≤ ((gs.mergeSort (scoreDescLe final)).filter (fun g => decide (lk ≤ final g.groupKey))).length := by
    rw [(hperm_fin.filter _).length_eq, hfilt_eq]; exact hcnt_Q
  rw [take_eq_filter_take_of_threshold hpw_fin hcnt_fin,
      take_eq_filter_take_of_threshold hpw_pre hcnt_pre,
      mergeSort_filter_eq_filter_mergeSort (scoreDescLe_trans final) (scoreDescLe_total final) _,
      mergeSort_filter_eq_filter_mergeSort (scoreDescLe_trans preScore) (scoreDescLe_total preScore) Q,
      hfilt_eq]
  congr 1
  let Sub := { g : GroupScoreBound // g ∈ gs.filter Q }
  let leFin : Sub → Sub → Bool := fun a b => scoreDescLe final a.val b.val
  let lePre : Sub → Sub → Bool := fun a b => scoreDescLe preScore a.val b.val
  have hle_eq : leFin = lePre := by
    funext a b
    have ha := List.mem_filter.mp a.property
    have hb := List.mem_filter.mp b.property
    simp [leFin, lePre, scoreDescLe, hQ_eq_scores a.val ha.1 ha.2, hQ_eq_scores b.val hb.1 hb.2]
  have hattach : (gs.filter Q).attach.map Subtype.val = gs.filter Q := by
    rw [List.map_attach_eq_pmap]; simp
  calc (gs.filter Q).mergeSort (scoreDescLe final)
      = ((gs.filter Q).attach.mergeSort leFin).map Subtype.val := by
          rw [List.mergeSort_map_comm Subtype.val leFin (scoreDescLe final) (fun _ _ => rfl), hattach]
    _ = ((gs.filter Q).attach.mergeSort lePre).map Subtype.val := by rw [hle_eq]
    _ = (gs.filter Q).mergeSort (scoreDescLe preScore) := by
          rw [List.mergeSort_map_comm Subtype.val lePre (scoreDescLe preScore) (fun _ _ => rfl), hattach]

end SummonDB.Storage
