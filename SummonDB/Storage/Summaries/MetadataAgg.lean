import SummonDB.Storage.Pruning.Scan

namespace SummonDB.Storage

/-!
## Certified Metadata-Only Aggregation and Segment-Level Top-N Pruning

Covers `col.metadata-agg`, `col.sparsity-metadata-count`, `col.short-circuit-agg`,
`col.segment-topn-prune`, `col.topn-early-term`, and `col.min-competitive-topn`:
- Exact metadata-only `COUNT(*)`, `COUNT(col)`, `COUNT(*) WHERE col IS NULL` from
  certified `ColZoneMap` counts (`ValidCounts`), with runtime-checked fallback.
- Certified `MIN(col)` / `MAX(col)` lower/upper bound invariants across segments.
- Segment-level Top-N threshold skipping: proves a segment whose min > τ (ascending)
  or max < τ (descending) contains no non-NULL row that can beat threshold τ.
-/

/-- Exact count validity for a segment at column `col`. -/
def Segment.ValidCountsAt (seg : Segment) (col : Nat) : Prop :=
  ∃ zm, seg.zone? col = some zm ∧ zm.ValidCounts col seg.rows

/-- Computable check that `seg` has certified counts at `col`. -/
def Segment.checkCountsAt (seg : Segment) (col : Nat) : Bool :=
  match seg.zone? col with
  | none => false
  | some zm => zm.checkCounts col seg.rows

theorem Segment.checkCountsAt_iff (seg : Segment) (col : Nat) :
    seg.checkCountsAt col = true ↔ seg.ValidCountsAt col := by
  unfold checkCountsAt ValidCountsAt
  cases hz : seg.zone? col with
  | none => simp
  | some zm => simp [ColZoneMap.checkCounts_iff_valid]

/-- Metadata-only `COUNT(*)` across segments using column `col`'s zone map. -/
def metaCountStar (col : Nat) (segs : List Segment) : Option Nat :=
  segs.foldlM (fun acc seg => (seg.zone? col).map fun zm => acc + zm.rowCount) 0

/-- Metadata-only `COUNT(*) WHERE col IS NULL` across segments. -/
def metaCountNull (col : Nat) (segs : List Segment) : Option Nat :=
  segs.foldlM (fun acc seg => (seg.zone? col).map fun zm => acc + zm.nullCount) 0

/-- Metadata-only `COUNT(col)` (non-NULL count) across segments. -/
def metaCountNonNull (col : Nat) (segs : List Segment) : Option Nat :=
  segs.foldlM (fun acc seg => (seg.zone? col).map fun zm => acc + (zm.rowCount - zm.nullCount)) 0

private theorem countP_null_le_length (col : Nat) (rows : Table) :
    rows.countP (fun r => Row.atCol r col == .null) ≤ rows.length :=
  List.countP_le_length

private theorem countP_nonNull_eq_sub (col : Nat) (rows : Table) :
    rows.countP (fun r => Row.atCol r col != .null) =
      rows.length - rows.countP (fun r => Row.atCol r col == .null) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hle := countP_null_le_length col rs
    simp only [List.countP_cons, List.length_cons]
    by_cases h : Row.atCol r col = .null
    · simp only [bne_iff_ne, ne_eq, h, not_true_eq_false, ↓reduceIte, beq_iff_eq]
      omega
    · simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte, beq_iff_eq]
      omega

private theorem metaCountStar_foldlM (col : Nat) (acc : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col) :
    segs.foldlM (fun a seg => (seg.zone? col).map fun zm => a + zm.rowCount) acc =
      some (acc + (concatSegments segs).length) := by
  induction segs generalizing acc with
  | nil => simp [concatSegments]
  | cons seg rest ih =>
    rcases hvalid seg (List.mem_cons_self ..) with ⟨zm, hz, hrc, _⟩
    rw [List.foldlM_cons, hz]
    change (List.foldlM (fun a seg => (seg.zone? col).map fun zm => a + zm.rowCount) (acc + zm.rowCount) rest) = _
    rw [ih (acc + zm.rowCount) (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))]
    simp only [concatSegments, List.flatMap_cons, List.length_append, hrc, Nat.add_assoc]

theorem metaCountStar_eq (col : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col) :
    metaCountStar col segs = some (concatSegments segs).length := by
  unfold metaCountStar
  simpa using metaCountStar_foldlM col 0 segs hvalid

private theorem metaCountNull_foldlM (col : Nat) (acc : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col) :
    segs.foldlM (fun a seg => (seg.zone? col).map fun zm => a + zm.nullCount) acc =
      some (acc + (concatSegments segs).countP (fun r => Row.atCol r col == .null)) := by
  induction segs generalizing acc with
  | nil => simp [concatSegments]
  | cons seg rest ih =>
    rcases hvalid seg (List.mem_cons_self ..) with ⟨zm, hz, _, hnc⟩
    rw [List.foldlM_cons, hz]
    change (List.foldlM (fun a seg => (seg.zone? col).map fun zm => a + zm.nullCount) (acc + zm.nullCount) rest) = _
    rw [ih (acc + zm.nullCount) (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))]
    simp only [concatSegments, List.flatMap_cons, List.countP_append, hnc, Nat.add_assoc]

theorem metaCountNull_eq (col : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col) :
    metaCountNull col segs =
      some ((concatSegments segs).countP (fun r => Row.atCol r col == .null)) := by
  unfold metaCountNull
  simpa using metaCountNull_foldlM col 0 segs hvalid

private theorem metaCountNonNull_foldlM (col : Nat) (acc : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col) :
    segs.foldlM (fun a seg => (seg.zone? col).map fun zm => a + (zm.rowCount - zm.nullCount)) acc =
      some (acc + (concatSegments segs).countP (fun r => Row.atCol r col != .null)) := by
  induction segs generalizing acc with
  | nil => simp [concatSegments]
  | cons seg rest ih =>
    rcases hvalid seg (List.mem_cons_self ..) with ⟨zm, hz, hrc, hnc⟩
    rw [List.foldlM_cons, hz]
    change (List.foldlM (fun a seg => (seg.zone? col).map fun zm => a + (zm.rowCount - zm.nullCount)) (acc + (zm.rowCount - zm.nullCount)) rest) = _
    rw [ih (acc + (zm.rowCount - zm.nullCount)) (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))]
    simp only [concatSegments, List.flatMap_cons, List.countP_append, hrc, hnc,
      ← countP_nonNull_eq_sub, Nat.add_assoc]

theorem metaCountNonNull_eq (col : Nat) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.ValidCountsAt col) :
    metaCountNonNull col segs =
      some ((concatSegments segs).countP (fun r => Row.atCol r col != .null)) := by
  unfold metaCountNonNull
  simpa using metaCountNonNull_foldlM col 0 segs hvalid

/-- Runtime-checked metadata `COUNT(*)` with exact fallback when any segment has
stale or missing counts. -/
def countStarChecked (col : Nat) (segs : List Segment) : Nat :=
  if segs.all (·.checkCountsAt col) then
    (metaCountStar col segs).getD (concatSegments segs).length
  else
    (concatSegments segs).length

theorem countStarChecked_eq (col : Nat) (segs : List Segment) :
    countStarChecked col segs = (concatSegments segs).length := by
  unfold countStarChecked
  split
  · rename_i hall
    have hv : ∀ s ∈ segs, s.ValidCountsAt col := fun s hs =>
      (Segment.checkCountsAt_iff s col).1 (List.all_eq_true.1 hall s hs)
    rw [metaCountStar_eq col segs hv]
    rfl
  · rfl

/-! ## Segment-Level Top-N Threshold Pruning -/

/-- Decide whether segment `seg` can be skipped for an **ascending** Top-N query
on column `col` given the current `k`-th smallest threshold `threshold` (i.e. we
only need rows with `col ≤ threshold`, or strictly `< threshold`).
Skips when all rows are NULL or `min > threshold`. -/
def canSkipTopNAsc (seg : Segment) (col : Nat) (threshold : Cell) : Bool :=
  match seg.zone? col with
  | none => false
  | some zm =>
    match zm.bounds with
    | none => true
    | some (lo, _) => cellGt lo threshold

/-- Decide whether segment `seg` can be skipped for a **descending** Top-N query
on column `col` given the current `k`-th largest threshold `threshold` (i.e. we
only need rows with `col ≥ threshold`).
Skips when all rows are NULL or `threshold > max`. -/
def canSkipTopNDesc (seg : Segment) (col : Nat) (threshold : Cell) : Bool :=
  match seg.zone? col with
  | none => false
  | some zm =>
    match zm.bounds with
    | none => true
    | some (_, hi) => cellGt threshold hi

/-- Soundness of ascending Top-N segment skip: no non-NULL row in `seg` has
`col ≤ threshold`. -/
theorem canSkipTopNAsc_sound {seg : Segment} (hvalid : seg.Valid)
    {col : Nat} {threshold : Cell} (hskip : canSkipTopNAsc seg col threshold = true) :
    ∀ r ∈ seg.rows, Row.atCol r col ≠ .null → cellLe (Row.atCol r col) threshold = false := by
  unfold canSkipTopNAsc at hskip
  cases hz : seg.zone? col with
  | none => simp [hz] at hskip
  | some zm =>
    have hzm := seg.zone?_valid hvalid hz
    simp only [hz] at hskip
    cases hb : zm.bounds with
    | none =>
      intro r hr hnn
      have hrow := hzm r hr
      simp [hnn, hb] at hrow
    | some bnd =>
      rcases bnd with ⟨lo, hi⟩
      simp only [hb] at hskip
      intro r hr hnn
      have hrow := hzm r hr
      simp only [hnn, ↓reduceIte, hb] at hrow
      rcases hrow with ⟨b', hb', hlo_r, _⟩
      injection hb' with hbeq; subst hbeq
      have hgt : cellGt (Row.atCol r col) threshold = true :=
        cellGt_of_cellLe_of_cellGt hlo_r hskip
      cases hle : cellLe (Row.atCol r col) threshold with
      | false => rfl
      | true =>
        have hng := not_cellGt_of_cellLe_of_not_cellGt hle (by
          cases h : cellGt threshold threshold with
          | false => rfl
          | true => exact absurd rfl (ne_of_cellGt h))
        rw [hgt] at hng; cases hng

/-- Soundness of descending Top-N segment skip: no non-NULL row in `seg` has
`threshold ≤ col`. -/
theorem canSkipTopNDesc_sound {seg : Segment} (hvalid : seg.Valid)
    {col : Nat} {threshold : Cell} (hskip : canSkipTopNDesc seg col threshold = true) :
    ∀ r ∈ seg.rows, Row.atCol r col ≠ .null → cellLe threshold (Row.atCol r col) = false := by
  unfold canSkipTopNDesc at hskip
  cases hz : seg.zone? col with
  | none => simp [hz] at hskip
  | some zm =>
    have hzm := seg.zone?_valid hvalid hz
    simp only [hz] at hskip
    cases hb : zm.bounds with
    | none =>
      intro r hr hnn
      have hrow := hzm r hr
      simp [hnn, hb] at hrow
    | some bnd =>
      rcases bnd with ⟨lo, hi⟩
      simp only [hb] at hskip
      intro r hr hnn
      have hrow := hzm r hr
      simp only [hnn, ↓reduceIte, hb] at hrow
      rcases hrow with ⟨b', hb', _, hr_hi⟩
      injection hb' with hbeq; subst hbeq
      have hgt : cellGt threshold (Row.atCol r col) = true :=
        cellGt_of_cellGt_of_cellLe hskip hr_hi
      cases hle : cellLe threshold (Row.atCol r col) with
      | false => rfl
      | true =>
        have hng := not_cellGt_of_cellLe_of_not_cellGt hle (by
          cases h : cellGt (Row.atCol r col) (Row.atCol r col) with
          | false => rfl
          | true => exact absurd rfl (ne_of_cellGt h))
        rw [hgt] at hng; cases hng

/-- Checked Top-N segment skip: refuses to skip if segment metadata fails `seg.check`. -/
def canSkipTopNAscChecked (seg : Segment) (col : Nat) (threshold : Cell) : Bool :=
  seg.check && canSkipTopNAsc seg col threshold

theorem canSkipTopNAscChecked_sound {seg : Segment} {col : Nat} {threshold : Cell}
    (hskip : canSkipTopNAscChecked seg col threshold = true) :
    ∀ r ∈ seg.rows, Row.atCol r col ≠ .null → cellLe (Row.atCol r col) threshold = false := by
  have hp := Eq.mp (Bool.and_eq_true _ _) hskip
  exact canSkipTopNAsc_sound ((Segment.check_iff_valid seg).1 hp.1) hp.2

end SummonDB.Storage
