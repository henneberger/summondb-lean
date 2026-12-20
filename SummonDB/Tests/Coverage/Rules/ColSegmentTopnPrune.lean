import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Verification.Coverage

/-!
## `col.segment-topn-prune` — Segment-level min/max Top-N pruning

-- GAP: no registry rule (and no optimizer-visible rewrite) exists for this topic. The
-- production surface is the certified segment-pruning API `canSkipTopNAsc` /
-- `canSkipTopNDesc` / `canSkipTopNAscChecked` in
-- `SummonDB.Storage.Summaries.MetadataAgg`, built on `Segment.zone?`,
-- `Segment.Valid`, `Segment.check` and `concatSegments` from
-- `SummonDB.Storage.Pruning.Segments`. So this file is an executable contract test on
-- those real primitives rather than an `Optimizer.optimize` end-to-end test, and no
-- `Evidence` is emitted for the unsupported optimizer scope.
-/

namespace SummonDB.Tests.Coverage.ColSegmentTopnPrune

open SummonDB
open SummonDB.Storage

/-! ## Test segments

Four certified segments over one column. `segAllNull` has no non-NULL value in
column 0 (so `bounds = none`), `segLow`/`segHigh` are disjoint numeric ranges and
`segWide` spans everything, which makes the range ordering of the metadata explicit.
-/

private def segAllNull : Segment := Segment.ofRows [[.null], [.null]] [0] 32
private def segLow : Segment := Segment.ofRows [[1], [2], [3]] [0] 96
private def segHigh : Segment := Segment.ofRows [[20], [25]] [0] 64
private def segWide : Segment := Segment.ofRows [[1], [50]] [0] 64
private def segEmpty : Segment := Segment.ofRows [] [0] 0

private def allSegs : List Segment := [segAllNull, segLow, segHigh, segWide]

/-! ## Provenance of the metadata actually inspected

These facts are what license every boundary assertion below: pruning reads the zone
map at column `0` of the segments built by `Segment.ofRows`, and that zone map is
sound for the segment's rows (`Segment.ofRows_valid`).
-/

private theorem zone_allNull : segAllNull.zone? 0 = some { bounds := none, hasNull := true,
    rowCount := 2, nullCount := 2 } := by decide

private theorem zone_low : segLow.zone? 0 = some { bounds := some (Cell.num 1, Cell.num 3),
    hasNull := false, rowCount := 3, nullCount := 0 } := by decide

private theorem zone_high : segHigh.zone? 0 = some { bounds := some (Cell.num 20, Cell.num 25),
    hasNull := false, rowCount := 2, nullCount := 0 } := by decide

private theorem zone_none_of_empty : segEmpty.zone? 0 = some { bounds := none, hasNull := false,
    rowCount := 0, nullCount := 0 } := by decide

private theorem allSegs_valid : ∀ seg ∈ allSegs, seg.Valid := by
  intro seg hseg
  simp only [allSegs, List.mem_cons, List.mem_singleton] at hseg
  rcases hseg with rfl | rfl | rfl | rfl
  · exact Segment.ofRows_valid _ _ _
  · exact Segment.ofRows_valid _ _ _
  · exact Segment.ofRows_valid _ _ _
  · exact Segment.ofRows_valid _ _ _

/-! ## Ascending / descending skip boundaries with explicit expected tables

Each `#guard` pins both the boolean answer and the concrete rows reachable through
`scanSegments` for the residual predicate, so a flipped prune decision also flips a
row set.
-/

private def ascPred (t : Cell) : Pred := .gt (.lit t) (.col 0)
private def descPred (t : Cell) : Pred := .gt (.col 0) (.lit t)

-- `min = 1 > 0`: nothing in the low segment can have `col < 0`
#guard canSkipTopNAsc segLow 0 0 == true
-- boundary: `threshold = min` → must NOT skip (ties still qualify)
#guard canSkipTopNAsc segLow 0 1 == false
#guard canSkipTopNAsc segLow 0 3 == false
-- past the max: every row is smaller than the threshold
#guard canSkipTopNAsc segLow 0 4 == true
-- all-NULL segment has no non-NULL row that can beat any threshold
#guard canSkipTopNAsc segAllNull 0 0 == true
#guard canSkipTopNAsc segAllNull 0 1 == true
-- empty segment likewise has no candidate row
#guard canSkipTopNAsc segEmpty 0 1 == true

-- descending: skip when `threshold > max`
#guard canSkipTopNDesc segHigh 0 25 == false
#guard canSkipTopNDesc segHigh 0 26 == true
#guard canSkipTopNDesc segHigh 0 19 == false
#guard canSkipTopNDesc segAllNull 0 0 == true
#guard canSkipTopNDesc segEmpty 0 0 == true

-- duplicate-preserving, segment-order-preserving row sets for the residual predicate
#guard scanSegments (ascPred 1) allSegs == [[1]]
#guard scanSegments (ascPred 3) allSegs == [[1], [2]]
#guard scanSegments (ascPred 2) allSegs == [[1]]
#guard scanSegments (ascPred 26) allSegs ==
  (concatSegments allSegs).filter (test (ascPred 26))
#guard scanSegments (descPred 19) allSegs == [[20], [25], [50]]
#guard scanSegments (descPred 25) allSegs == [[50]]

/-! ## Zone-map absence must never license a skip

A segment with no zone map for the requested column is not pruneable: `canSkip*`
returns `false`, in contrast to the `bounds = none` (all-NULL) case which prunes.
-/

private def segUnmapped : Segment :=
  { rows := [[1], [2]], zones := [(7, { bounds := some (Cell.num 1, Cell.num 2),
      hasNull := false, rowCount := 2, nullCount := 0 })] }

private def segUntrusted : Segment :=
  { rows := [[1], [25]],
    zones := [(0, { bounds := some (Cell.num 20, Cell.num 25), hasNull := false,
      rowCount := 2, nullCount := 0 })] }

#guard segUnmapped.check == true
#guard segUnmapped.zone? 0 == none
#guard canSkipTopNAsc segUnmapped 0 10 == false
#guard canSkipTopNDesc segUnmapped 0 0 == false

-- stale bounds: the raw decision skips, the runtime-checked decision refuses
#guard canSkipTopNAsc segUntrusted 0 10 == true
#guard canSkipTopNAscChecked segUntrusted 0 10 == false
-- same for descending
#guard canSkipTopNDesc segUntrusted 0 30 == true
#guard canSkipTopNDescChecked segUntrusted 0 30 == false
-- and a certified segment keeps the checked skip
#guard canSkipTopNAscChecked segHigh 0 10 == true
#guard canSkipTopNAscChecked segLow 0 0 == true
#guard canSkipTopNDescChecked segHigh 0 30 == true
-- checked skip refuses when zone metadata is absent entirely
#guard canSkipTopNAscChecked segUnmapped 0 10 == false

/-! ## Soundness: a skipped segment contributes exactly nothing to the Top-N candidate set

`can_skip_asc_excludes_all` / `can_skip_desc_excludes_all` state, for an arbitrary valid
segment and threshold, that the skipped segment's rows are disjoint from the qualifying
row set of the residual predicate. `checked_skip_sound` restates this for the
runtime-checked entry point, which is the one an engine would call, and it needs no
caller-side metadata assumption.
-/

private theorem can_skip_asc_excludes_all (seg : Segment) (hvalid : seg.Valid)
    (t : Cell) (hskip : canSkipTopNAsc seg 0 t = true) :
    ∀ r ∈ seg.rows, test (ascPred t) r = false := by
  intro r hr
  have h := canSkipTopNAsc_sound hvalid hskip r hr
  by_cases hnull : Row.atCol r 0 = .null
  · -- NULL never satisfies `t > col`
    unfold test ascPred Pred.eval
    simp [Expr.eval, hnull, Cell.sqlGt, Atom.null]
  · have hle : cellLe (Row.atCol r 0) t = false := h hnull
    -- `cellLe col t = false` means the comparison is missing or not `≤`
    cases hc : t.compare? (Row.atCol r 0) with
    | none =>
      unfold test ascPred Pred.eval
      simp [Expr.eval, Cell.sqlGt, hc]
    | some o =>
      cases o with
      | gt =>
        -- `t > col` gives `col ≤ t`, contradicting `hle`
        have hswap := cell_compare?_swap t (Row.atCol r 0)
        rw [hc] at hswap
        have : cellLe (Row.atCol r 0) t = true := by
          unfold cellLe; rw [hswap]; rfl
        rw [this] at hle; cases hle
      | eq =>
        have hswap := cell_compare?_swap t (Row.atCol r 0)
        rw [hc] at hswap
        have : cellLe (Row.atCol r 0) t = true := by
          unfold cellLe; rw [hswap]; rfl
        rw [this] at hle; cases hle
      | lt =>
        unfold test ascPred Pred.eval
        simp [Expr.eval, Cell.sqlGt, hc]

private theorem can_skip_desc_excludes_all (seg : Segment) (hvalid : seg.Valid)
    (t : Cell) (hskip : canSkipTopNDesc seg 0 t = true) :
    ∀ r ∈ seg.rows, test (descPred t) r = false := by
  intro r hr
  have h := canSkipTopNDesc_sound hvalid hskip r hr
  by_cases hnull : Row.atCol r 0 = .null
  · unfold test descPred Pred.eval
    simp [Expr.eval, hnull, Cell.sqlGt, Atom.null]
  · have hle : cellLe t (Row.atCol r 0) = false := h hnull
    cases hc : (Row.atCol r 0).compare? t with
    | none =>
      unfold test descPred Pred.eval
      simp [Expr.eval, Cell.sqlGt, hc]
    | some o =>
      cases o with
      | gt =>
        have : cellLe t (Row.atCol r 0) = true := by
          unfold cellLe
          have hswap := cell_compare?_swap (Row.atCol r 0) t
          rw [hc] at hswap
          rw [hswap]; rfl
        rw [this] at hle; cases hle
      | eq =>
        have : cellLe t (Row.atCol r 0) = true := by
          unfold cellLe
          have hswap := cell_compare?_swap (Row.atCol r 0) t
          rw [hc] at hswap
          rw [hswap]; rfl
        rw [this] at hle; cases hle
      | lt =>
        unfold test descPred Pred.eval
        simp [Expr.eval, Cell.sqlGt, hc]

private theorem checked_skip_sound (seg : Segment) (t : Cell)
    (hskip : canSkipTopNAscChecked seg 0 t = true) :
    ∀ r ∈ seg.rows, test (ascPred t) r = false := by
  have hp := Eq.mp (Bool.and_eq_true _ _) hskip
  exact can_skip_asc_excludes_all seg
    ((Segment.check_iff_valid seg).1 hp.1) t hp.2

/-- Consequence contract: pruning is invisible in the qualifying row set — keeping only
the non-pruned segments and keeping all segments yield the same qualifying rows, in the
same order and with the same multiplicity. -/
private theorem prune_preserves_qualifying_rows (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) (t : Cell) :
    (concatSegments (segs.filter (fun seg => !canSkipTopNAsc seg 0 t))).filter
        (test (ascPred t)) =
      (concatSegments segs).filter (test (ascPred t)) := by
  induction segs with
  | nil => simp [concatSegments]
  | cons seg rest ih =>
    have hseg : seg.Valid := hvalid seg (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s.Valid := fun s hs => hvalid s (List.mem_cons_of_mem _ hs)
    simp only [concatSegments, List.flatMap_cons, List.filter_append]
    by_cases hskip : canSkipTopNAsc seg 0 t = true
    · -- the skipped segment contributes no qualifying row
      have hnil : seg.rows.filter (test (ascPred t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        simp [can_skip_asc_excludes_all seg hseg t hskip r hr]
      have hf : (List.filter (fun s => !canSkipTopNAsc s 0 t) (seg :: rest)).flatMap
          Segment.rows =
          (List.filter (fun s => !canSkipTopNAsc s 0 t) rest).flatMap Segment.rows := by
        simp [hskip]
      rw [hnil, List.nil_append, hf]
      exact ih hrest
    · have hcons : (List.filter (fun s => !canSkipTopNAsc s 0 t) (seg :: rest)).flatMap
          Segment.rows = seg.rows ++
            (List.filter (fun s => !canSkipTopNAsc s 0 t) rest).flatMap Segment.rows := by
        simp [hskip]
      rw [hcons, List.filter_append, ih hrest]

/-! ## Disabled / no-metadata baseline and shared consumers

`pruneDecision` is the engine-shaped selector: it consults the runtime-checked decision
when pruning is enabled and leaves the segment untouched when the feature is disabled.
The row sets below are explicit, and the disabled branch must equal the full scan.
-/

private def pruneDecision (enabled : Bool) (seg : Segment) (t : Cell) : Bool :=
  if enabled then canSkipTopNAscChecked seg 0 t else false

private def keptRows (enabled : Bool) (t : Cell) (segs : List Segment) : Table :=
  (segs.filter (fun seg => !pruneDecision enabled seg t)).flatMap Segment.rows

private def expectedKept (t : Cell) (segs : List Segment) : Table :=
  (concatSegments segs).filter (test (ascPred t))

-- enabled: the untouched segments are exactly the non-pruned ones
#guard keptRows true 10 allSegs == [[1], [2], [3], [1], [50]]
#guard keptRows true 2 allSegs == [[1], [2], [3], [1], [50]]
#guard keptRows true 1 allSegs == [[1], [2], [3], [1], [50]]
#guard keptRows true 0 allSegs == [[1], [2], [3], [1], [50]]
-- disabled baseline: all four segments are scanned
#guard keptRows false 10 allSegs == concatSegments allSegs
#guard pruneDecision false segHigh 10 == false
-- and the filtered result agrees with the expected qualifying set on both branches
#guard (keptRows true 10 allSegs).filter (test (ascPred 10)) == expectedKept 10 allSegs
#guard (keptRows false 10 allSegs).filter (test (ascPred 10)) == expectedKept 10 allSegs
#guard (keptRows true 25 allSegs).filter (test (ascPred 25)) == expectedKept 25 allSegs
#guard (keptRows true 25 allSegs).filter (test (ascPred 25)) == [[1], [2], [3], [1], [50]]

-- empty data keeps the contract
#guard scanSegments (ascPred 0) [] == []
#guard keptRows true 0 [] == []
-- NULL-only data keeps the contract
#guard keptRows true 0 [segAllNull] == []
#guard ((keptRows true 5 [segAllNull]).filter (test (ascPred 5))) == expectedKept 5 [segAllNull]

-- shared consumer: the concatenated scan result is read twice (a plain row count and a
-- predicate-filtered count) and both consumers see the same rows
#guard (scanSegments (ascPred 30) allSegs).length == 7
#guard (scanSegments (ascPred 30) allSegs).length ==
    ((concatSegments allSegs).filter (test (ascPred 30))).length
#guard (scanSegments (descPred 19) allSegs).length == 3
#guard (concatSegments allSegs).length == 9

-- duplicate rows are preserved through pruning
private def dupSegs : List Segment :=
  [Segment.ofRows [[5], [5], [5]] [0] 48, Segment.ofRows [[7]] [0] 16]
#guard scanSegments (ascPred 8) dupSegs == [[5], [5], [5], [7]]
#guard keptRows true 3 dupSegs == [[5], [5], [5]]
#guard (keptRows true 3 dupSegs).filter (test (ascPred 3)) == [[5], [5], [5]]

/-! ## Regression: the exact prune boundary on concrete production segments -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    canSkipTopNAsc segLow 0 0 = true ∧
    canSkipTopNAsc segLow 0 1 = false ∧
    canSkipTopNAsc segLow 0 3 = false ∧
    canSkipTopNAsc segLow 0 4 = true ∧
    canSkipTopNAsc segAllNull 0 0 = true ∧
    canSkipTopNAsc segEmpty 0 1 = true ∧
    canSkipTopNAsc segUnmapped 0 10 = false ∧
    canSkipTopNAsc segUntrusted 0 10 = true ∧
    canSkipTopNAscChecked segUntrusted 0 10 = false ∧
    canSkipTopNAscChecked segHigh 0 10 = true ∧
    canSkipTopNDesc segHigh 0 25 = false ∧
    canSkipTopNDesc segHigh 0 26 = true ∧
    canSkipTopNDesc segAllNull 0 0 = true ∧
    scanSegments (ascPred 3) allSegs = [[1], [2]] ∧
    scanSegments (descPred 19) allSegs = [[20], [25], [50]] := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression_metadata :
    segAllNull.zone? 0 = some { bounds := none, hasNull := true, rowCount := 2, nullCount := 2 } ∧
    segLow.zone? 0 = some { bounds := some (Cell.num 1, Cell.num 3), hasNull := false,
      rowCount := 3, nullCount := 0 } ∧
    segHigh.zone? 0 = some { bounds := some (Cell.num 20, Cell.num 25), hasNull := false,
      rowCount := 2, nullCount := 0 } ∧
    segUnmapped.zone? 0 = none ∧
    segUntrusted.check = false := by decide

end SummonDB.Tests.Coverage.ColSegmentTopnPrune
