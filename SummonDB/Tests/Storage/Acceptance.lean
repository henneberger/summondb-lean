import SummonDB.Storage.Pruning
import SummonDB.Tests.Storage.Columnar

namespace SummonDB.Tests.Storage

open SummonDB
open SummonDB.Storage

/-! ## Fixtures -/

private def segLow : Segment :=
  Segment.ofRows [[1], [4], [4], [10]] [0] 128

private def segMidWithNulls : Segment :=
  Segment.ofRows [[.null], [10], [12], [.null], [15], [15]] [0] 192

private def segAllNull : Segment :=
  Segment.ofRows [[.null], [.null], [.null]] [0] 96

private def segHigh : Segment :=
  Segment.ofRows [[20], [25], [25], [30]] [0] 128

private def segEmpty : Segment :=
  Segment.ofRows [] [0] 0

private def allSegs : List Segment :=
  [segLow, segMidWithNulls, segAllNull, segHigh, segEmpty]

private def allRows : Table :=
  concatSegments allSegs

/-! ## 1. Certified construction and check validation -/

#guard segLow.check == true
#guard segMidWithNulls.check == true
#guard segAllNull.check == true
#guard segHigh.check == true
#guard segEmpty.check == true

#guard segLow.zone? 0 == some { bounds := some (1, 10), hasNull := false, rowCount := 4, nullCount := 0 }
#guard segMidWithNulls.zone? 0 == some { bounds := some (10, 15), hasNull := true, rowCount := 6, nullCount := 2 }
#guard segAllNull.zone? 0 == some { bounds := none, hasNull := true, rowCount := 3, nullCount := 3 }
#guard segHigh.zone? 0 == some { bounds := some (20, 30), hasNull := false, rowCount := 4, nullCount := 0 }
#guard segEmpty.zone? 0 == some { bounds := none, hasNull := false, rowCount := 0, nullCount := 0 }

/-! ## 2. Boundary values, skipping, accept-all, and exact residual for `gt` -/

private def gt10 : Pred := .gt (.col 0) (.lit 10)
private def gt15 : Pred := .gt (.col 0) (.lit 15)
private def gt19 : Pred := .gt (.col 0) (.lit 19)
private def gt20 : Pred := .gt (.col 0) (.lit 20)
private def lt10 : Pred := .gt (.lit 10) (.col 0)
private def lt20 : Pred := .gt (.lit 20) (.col 0)

-- Boundary: max == 10 skips `col > 10`
#guard decideGt segLow (.col 0) (.lit 10) == .skip
-- Overlap + NULLs: [10, 15] with NULLs requires exact residual for `col > 10`
#guard decideGt segMidWithNulls (.col 0) (.lit 10) == .residual gt10
-- All-NULL segment skips every `gt`
#guard decideGt segAllNull (.col 0) (.lit 10) == .skip
#guard decideGt segAllNull (.lit 100) (.col 0) == .skip
-- No NULLs and min 20 > 10 accepts all without residual row filtering
#guard decideGt segHigh (.col 0) (.lit 10) == .acceptAll
-- Boundary: min == 20 does NOT acceptAll for `col > 20` (20 > 20 is false!)
#guard decideGt segHigh (.col 0) (.lit 20) == .residual gt20
-- Empty segment skips `gt`
#guard decideGt segEmpty (.col 0) (.lit 10) == .skip

-- Partial-NULL segment NEVER takes acceptAll even when min > threshold (10 > 0)
#guard decideGt segMidWithNulls (.col 0) (.lit 0) == .residual (.gt (.col 0) (.lit 0))
#guard scanSegment (.gt (.col 0) (.lit 0)) segMidWithNulls == [[10], [12], [15], [15]]

-- Reversed `gt` (`lit > col`, i.e., `col < lit`)
-- Boundary: min == 10 skips `10 > col`
#guard decideGt segMidWithNulls (.lit 10) (.col 0) == .skip
#guard decideGt segHigh (.lit 20) (.col 0) == .skip
-- No NULLs and 20 > max(10) accepts all for `20 > col`
#guard decideGt segLow (.lit 20) (.col 0) == .acceptAll
-- NULLs prevent acceptAll even when 20 > max(15)
#guard decideGt segMidWithNulls (.lit 20) (.col 0) == .residual lt20

/-! ## 3. Concatenated segments, duplicates, and exact equivalence with `Pred.eval` -/

#guard scanSegments gt10 allSegs == [[12], [15], [15], [20], [25], [25], [30]]
#guard scanSegments gt10 allSegs == allRows.filter (test gt10)
#guard (scanSegments gt10 allSegs).count [15] == 2
#guard (scanSegments gt10 allSegs).count [25] == 2

#guard scanSegments gt15 allSegs == allRows.filter (test gt15)
#guard scanSegments gt19 allSegs == allRows.filter (test gt19)
#guard scanSegments gt20 allSegs == allRows.filter (test gt20)
#guard scanSegments lt10 allSegs == allRows.filter (test lt10)
#guard scanSegments lt20 allSegs == allRows.filter (test lt20)

-- NULL literal skips every segment with a zone map
private def gtNull : Pred := .gt (.col 0) (.lit .null)
private def nullGt : Pred := .gt (.lit .null) (.col 0)
#guard decideGt segHigh (.col 0) (.lit .null) == .skip
#guard decideGt segHigh (.lit .null) (.col 0) == .skip
#guard scanSegments gtNull allSegs == []
#guard scanSegments nullGt allSegs == []
#guard scanSegments gtNull allSegs == allRows.filter (test gtNull)

-- Short rows: missing column evaluates to Cell.null via Row.atCol
private def segShortRows : Segment :=
  Segment.ofRows [[], [5], [], [8]] [0] 64
#guard segShortRows.check == true
#guard segShortRows.zone? 0 == some { bounds := some (5, 8), hasNull := true, rowCount := 4, nullCount := 2 }
#guard decideGt segShortRows (.col 0) (.lit 0) == .residual (.gt (.col 0) (.lit 0))
#guard scanSegment (.gt (.col 0) (.lit 0)) segShortRows == [[5], [8]]

/-! ## 4. Measured rows and bytes skipped vs full decoding -/

private def resGt15 := scanSegmentsWithMetrics gt15 allSegs
#guard resGt15.1 == allRows.filter (test gt15)
#guard resGt15.2.segmentsTotal == 5
-- segLow (max 10 ≤ 15), segMidWithNulls (max 15 ≤ 15), segAllNull, segEmpty are ALL skipped!
#guard resGt15.2.segmentsSkipped == 4
#guard resGt15.2.segmentsAcceptedAll == 1
#guard resGt15.2.segmentsResidual == 0
#guard resGt15.2.rowsTotal == 17
#guard resGt15.2.rowsSkipped == 13
#guard resGt15.2.rowsAcceptedAll == 4
#guard resGt15.2.rowsResidualEvaluated == 0
#guard resGt15.2.rowsOutput == 4
#guard resGt15.2.bytesTotal == 544
#guard resGt15.2.bytesSkipped == 416

private def resGt10 := scanSegmentsWithMetrics gt10 allSegs
#guard resGt10.1 == allRows.filter (test gt10)
#guard resGt10.2.segmentsSkipped == 3
#guard resGt10.2.segmentsAcceptedAll == 1
#guard resGt10.2.segmentsResidual == 1
#guard resGt10.2.rowsSkipped == 7
#guard resGt10.2.rowsAcceptedAll == 4
#guard resGt10.2.rowsResidualEvaluated == 6
#guard resGt10.2.bytesSkipped == 224

/-! ## 5. Adversarial cases: stale metadata, false positives, negation with NULLs, mixed types -/

-- Stale metadata (too-tight upper bound):
-- rows actually contain [25], but stale zone map claims max = 5
private def staleBoundSeg : Segment :=
  { rows := [[1], [5], [25]]
    zones := [(0, { bounds := some (1, 5), hasNull := false, rowCount := 3, nullCount := 0 })]
    byteSize := 96 }

-- Certificate check rejects stale metadata!
#guard staleBoundSeg.check == false
-- Unchecked pruning WOULD falsely skip [25] (proving Valid premise is non-vacuous!)
#guard scanSegment gt10 staleBoundSeg == []
#guard staleBoundSeg.rows.filter (test gt10) == [[25]]
-- Checked pruning detects stale metadata and falls back to exact residual filtering!
#guard scanSegmentChecked gt10 staleBoundSeg == [[25]]
#guard scanSegmentsChecked gt10 [segLow, staleBoundSeg, segHigh] ==
  (concatSegments [segLow, staleBoundSeg, segHigh]).filter (test gt10)

-- Stale metadata (missing NULL flag):
-- rows contain .null, but stale zone map claims hasNull = false
private def staleNullFlagSeg : Segment :=
  { rows := [[.null], [20], [25]]
    zones := [(0, { bounds := some (20, 25), hasNull := false, rowCount := 3, nullCount := 0 })]
    byteSize := 96 }

#guard staleNullFlagSeg.check == false
-- Unchecked pruning WOULD wrongly acceptAll including [.null]
#guard scanSegment gt10 staleNullFlagSeg == [[.null], [20], [25]]
-- Checked pruning catches stale hasNull flag and excludes [.null]
#guard scanSegmentChecked gt10 staleNullFlagSeg == [[20], [25]]

-- False positive (valid but overly conservative wider bounds [0, 100] on {10, 20})
private def falsePositiveSeg : Segment :=
  { rows := [[10], [20]]
    zones := [(0, { bounds := some (0, 100), hasNull := false, rowCount := 2, nullCount := 0 })]
    byteSize := 64 }

#guard falsePositiveSeg.check == true
#guard decideGt falsePositiveSeg (.col 0) (.lit 50) == .residual (.gt (.col 0) (.lit 50))
#guard scanSegment (.gt (.col 0) (.lit 50)) falsePositiveSeg == []
#guard scanSegment (.gt (.col 0) (.lit 50)) falsePositiveSeg ==
  falsePositiveSeg.rows.filter (test (.gt (.col 0) (.lit 50)))

-- Negation with NULLs (SQL 3VL trap):
-- `gt (.col 0) (.lit 20)` is `.skip` on segMidWithNulls, so `neg` MUST NOT be `.acceptAll`!
private def notGt20 : Pred := .neg (.gt (.col 0) (.lit 20))
#guard decideSegment segMidWithNulls notGt20 == .residual notGt20
#guard scanSegment notGt20 segMidWithNulls == [[10], [12], [15], [15]]
#guard scanSegment notGt20 segMidWithNulls == segMidWithNulls.rows.filter (test notGt20)
-- Conversely, when inner `gt` IS `.acceptAll` (no NULLs, all > 10), `neg` IS `.skip`!
#guard decideSegment segHigh (.neg gt10) == .skip
#guard scanSegment (.neg gt10) segHigh == []

-- Mixed scalar types in one column: zone map safely omitted, residual handles exactly
private def mixedTypeSeg : Segment :=
  Segment.ofRows [[1], [Cell.text "z"], [20], [.null]] [0] 128

#guard ColZoneMap.ofRows 0 mixedTypeSeg.rows == none
#guard mixedTypeSeg.zone? 0 == none
#guard mixedTypeSeg.check == true
#guard decideGt mixedTypeSeg (.col 0) (.lit 10) == .residual gt10
#guard scanSegment gt10 mixedTypeSeg == [[20]]
#guard scanSegment gt10 mixedTypeSeg == mixedTypeSeg.rows.filter (test gt10)

-- Type mismatch literal on homogeneous numeric segment: safely skipped!
private def gtTextA : Pred := .gt (.col 0) (.lit (Cell.text "a"))
#guard decideGt segHigh (.col 0) (.lit (Cell.text "a")) == .skip
#guard scanSegments gtTextA allSegs == []
#guard scanSegments gtTextA allSegs == allRows.filter (test gtTextA)

/-! ## 6. Non-numeric scalar types, multi-column `gt`, and compound residuals -/

private def segTextLow : Segment :=
  Segment.ofRows [[Cell.text "apple"], [Cell.text "banana"]] [0] 64

private def segTextHigh : Segment :=
  Segment.ofRows [[Cell.text "mango"], [Cell.text "pear"]] [0] 64

private def gtCherry : Pred := .gt (.col 0) (.lit (Cell.text "cherry"))
#guard decideGt segTextLow (.col 0) (.lit (Cell.text "cherry")) == .skip
#guard decideGt segTextHigh (.col 0) (.lit (Cell.text "cherry")) == .acceptAll
#guard scanSegments gtCherry [segTextLow, segTextHigh] ==
  (concatSegments [segTextLow, segTextHigh]).filter (test gtCherry)

-- Multi-column segment: column-vs-column `gt` and compound `and` residual simplification
private def multiColSeg1 : Segment :=
  Segment.ofRows [[1, 10], [2, 20]] [0, 1] 128

private def multiColSeg2 : Segment :=
  Segment.ofRows [[30, 5], [40, 15]] [0, 1] 128

private def multiColSeg3 : Segment :=
  Segment.ofRows [[25, 10], [25, 30], [35, .null]] [0, 1] 192

private def col0GtCol1 : Pred := .gt (.col 0) (.col 1)
#guard decideGt multiColSeg1 (.col 0) (.col 1) == .skip
#guard decideGt multiColSeg2 (.col 0) (.col 1) == .acceptAll
#guard decideGt multiColSeg3 (.col 0) (.col 1) == .residual col0GtCol1
#guard scanSegments col0GtCol1 [multiColSeg1, multiColSeg2, multiColSeg3] ==
  (concatSegments [multiColSeg1, multiColSeg2, multiColSeg3]).filter (test col0GtCol1)

-- Compound `and`: acceptAll conjunct is eliminated from residual predicate!
private def compoundAnd : Pred := .and (.gt (.col 0) (.lit 20)) (.gt (.col 1) (.lit 12))
#guard decideSegment multiColSeg1 compoundAnd == .skip
-- On multiColSeg2, col 0 ∈ [30, 40] satisfies `col 0 > 20` (acceptAll), leaving exact residual `col 1 > 12`!
#guard decideSegment multiColSeg2 compoundAnd == .residual (.gt (.col 1) (.lit 12))
#guard scanSegments compoundAnd [multiColSeg1, multiColSeg2, multiColSeg3] ==
  (concatSegments [multiColSeg1, multiColSeg2, multiColSeg3]).filter (test compoundAnd)

-- Compound `or`: skipped disjunct is eliminated from residual predicate!
private def compoundOr : Pred := .or (.gt (.col 0) (.lit 100)) (.gt (.col 1) (.lit 12))
#guard decideSegment multiColSeg2 compoundOr == .residual (.gt (.col 1) (.lit 12))
#guard scanSegments compoundOr [multiColSeg1, multiColSeg2, multiColSeg3] ==
  (concatSegments [multiColSeg1, multiColSeg2, multiColSeg3]).filter (test compoundOr)

/-! ## 7. Shared-consumer DAG consistency and formal theorem examples -/

private def segDB : DB := fun name => if name == "events" then allRows else []

-- Diamond / shared-producer check: two different filters reading the same base table
#guard (DAG.Node.filter gt10 0).exec segDB (fun _ => allRows) == scanSegments gt10 allSegs
#guard (DAG.Node.filter lt20 0).exec segDB (fun _ => allRows) == scanSegments lt20 allSegs

example (p : Pred) (segs : List Segment) (hvalid : ∀ seg ∈ segs, seg.Valid) :
    scanSegments p segs = (concatSegments segs).filter (fun r => Truth.accept (p.eval r)) :=
  scanSegments_eq_filter_eval p segs hvalid

example (p : Pred) (segs : List Segment) :
    scanSegmentsChecked p segs = (concatSegments segs).filter (test p) :=
  scanSegmentsChecked_eq_filter p segs

example (p : Pred) (tables : List Table) (cols : List Nat) :
    scanSegments p (tables.map (fun t => Segment.ofRows t cols)) =
      (tables.flatMap id).filter (test p) :=
  scanSegments_ofRows p tables cols

example (db : DB) (get : Nat → Table) (p : Pred) (i : Nat) (segs : List Segment)
    (hget : get i = concatSegments segs) (hvalid : ∀ seg ∈ segs, seg.Valid) :
    (DAG.Node.filter p i).exec db get = scanSegments p segs :=
  exec_filter_concatSegments db get p i segs hget hvalid

example (seg : Segment) (hvalid : seg.Valid) (c : Nat) (v : Cell)
    (hskip : decideGt seg (.col c) (.lit v) = .skip) :
    ∀ r ∈ seg.rows, (Pred.gt (.col c) (.lit v)).eval r ≠ some true :=
  skip_gt_eval_ne_some_true hvalid hskip

example (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).2.bytesSkipped ≤
      (scanSegmentsWithMetrics p segs).2.bytesTotal :=
  scanSegmentsWithMetrics_bytes_le p segs

/-! ## 8. Axiom hygiene check -/

run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.Storage.ColZoneMap.ofRows_valid
    , `SummonDB.Storage.Segment.ofRows_valid
    , `SummonDB.Storage.Segment.check_iff_valid
    , `SummonDB.Storage.decideGt_sound
    , `SummonDB.Storage.decideEq_sound
    , `SummonDB.Storage.decideSegment_sound
    , `SummonDB.Storage.scanSegment_eq_filter_eval
    , `SummonDB.Storage.scanSegments_eq_filter_eval
    , `SummonDB.Storage.scanSegmentsChecked_eq_filter
    , `SummonDB.Storage.exec_filter_concatSegments
    , `SummonDB.Storage.scanSegmentsWithMetrics_eq_filter
    , `SummonDB.Storage.scanSegmentsWithMetrics_rows_partition
    , `SummonDB.Storage.scanSegmentsWithMetrics_bytes_le ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end SummonDB.Tests.Storage
