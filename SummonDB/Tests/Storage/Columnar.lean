import SummonDB.Rules.Stream.Registry
import SummonDB.Storage.Pruning
import SummonDB.Storage.Summaries.Bloom
import SummonDB.Storage.Summaries.Bitmap
import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Encoding.RLE
import SummonDB.Storage.Columnar.Capability
import SummonDB.Rules.Storage.Registry

namespace SummonDB.Tests.Storage.Columnar

open SummonDB
open SummonDB.Storage
open SummonDB.DAG

/-! ## 1. Extended Pruning: `notDistinct`, `col = col`, and 3VL-safe `neg` -/

private def segNoNullLow : Segment := Segment.ofRows [[1, 100], [5, 100], [10, 100]] [0, 1] 120
private def segNoNullHigh : Segment := Segment.ofRows [[20, 20], [20, 20]] [0, 1] 80
private def segMixedNull : Segment := Segment.ofRows [[.null, 5], [10, 10], [15, 20]] [0, 1] 120
private def segOnlyNull : Segment := Segment.ofRows [[.null, .null], [.null, .null]] [0, 1] 64

-- `IS NOT DISTINCT FROM NULL` skips no-null segment, accepts all-null segment
#guard decideSegment segNoNullLow (.notDistinct (.col 0) (.lit .null)) == .skip
#guard decideSegment segOnlyNull (.notDistinct (.col 0) (.lit .null)) == .acceptAll
#guard decideSegment segMixedNull (.notDistinct (.col 0) (.lit .null)) ==
  .residual (.notDistinct (.col 0) (.lit .null))
-- `IS NOT DISTINCT FROM 20` accepts constant-20 segment, skips [1, 10]
#guard decideSegment segNoNullHigh (.notDistinct (.col 0) (.lit 20)) == .acceptAll
#guard decideSegment segNoNullLow (.notDistinct (.col 0) (.lit 20)) == .skip
#guard scanSegments (.notDistinct (.col 0) (.lit .null))
    [segNoNullLow, segNoNullHigh, segMixedNull, segOnlyNull] ==
  (concatSegments [segNoNullLow, segNoNullHigh, segMixedNull, segOnlyNull]).filter
    (test (.notDistinct (.col 0) (.lit .null)))

-- Column-vs-column `eq`: disjoint ranges skip, constant equal ranges acceptAll
#guard decideSegment segNoNullLow (.eq (.col 0) (.col 1)) == .skip
#guard decideSegment segNoNullHigh (.eq (.col 0) (.col 1)) == .acceptAll
#guard decideSegment segOnlyNull (.eq (.col 0) (.col 1)) == .skip

-- 3VL-safe `neg`:
-- `IS NOT NULL` accepts no-null segment, skips all-null segment
#guard decideSegment segNoNullLow (.neg (.isNull (.col 0))) == .acceptAll
#guard decideSegment segOnlyNull (.neg (.isNull (.col 0))) == .skip
-- `NOT (col > 10)` (i.e. `col <= 10`) accepts [1, 10] with no NULLs, stays residual when NULLs exist!
#guard decideSegment segNoNullLow (.neg (.gt (.col 0) (.lit 10))) == .acceptAll
#guard decideSegment segMixedNull (.neg (.gt (.col 0) (.lit 20))) ==
  .residual (.neg (.gt (.col 0) (.lit 20)))
-- `NOT (col = 50)` accepts [1, 10] with no NULLs, stays residual when NULLs exist!
#guard decideSegment segNoNullLow (.neg (.eq (.col 0) (.lit 50))) == .acceptAll
#guard decideSegment segMixedNull (.neg (.eq (.col 0) (.lit 50))) ==
  .residual (.neg (.eq (.col 0) (.lit 50)))
-- `IS DISTINCT FROM` (`neg (notDistinct ...)`)
#guard decideSegment segNoNullLow (.neg (.notDistinct (.col 0) (.lit 50))) == .acceptAll
#guard decideSegment segNoNullHigh (.neg (.notDistinct (.col 0) (.lit 20))) == .skip

/-! ## 2. Bloom Filter Pruning and Stale-Bloom Rejection -/

private def bsSparse : BloomSegment :=
  BloomSegment.ofRows [[1], [100], [1000], [.null]] [0] 128 64

#guard bsSparse.check == true
-- 50 is inside zone-map range [1, 1000], so zone map alone cannot skip,
-- but Bloom filter skips `col = 50` and `col = 50 OR col = 51`!
#guard decideSegment bsSparse.seg (.eq (.col 0) (.lit 50)) == .residual (.eq (.col 0) (.lit 50))
#guard decideBloomSegment bsSparse (.eq (.col 0) (.lit 50)) == .skip
#guard decideBloomSegment bsSparse (.or (.eq (.col 0) (.lit 50)) (.eq (.col 0) (.lit 51))) == .skip
#guard scanBloomSegment (.eq (.col 0) (.lit 100)) bsSparse == [[100]]
#guard scanBloomSegment (.eq (.col 0) (.lit 50)) bsSparse == []

-- Adversarial: stale Bloom filter (all-zero mask) is rejected by `check`, falls back safely!
private def staleBloomSeg : BloomSegment :=
  { seg := bsSparse.seg, blooms := [(0, { numBits := 64, mask := 0 })] }

#guard staleBloomSeg.check == false
#guard scanBloomSegment (.eq (.col 0) (.lit 100)) staleBloomSeg == []
#guard scanBloomSegmentChecked (.eq (.col 0) (.lit 100)) staleBloomSeg == [[100]]

/-! ## 3. Bitmap Algebra, Delete-Vector Pushdown, and Inclusion-Exclusion -/

private def bmRows : Table := [[1, 10], [2, 20], [3, 10], [4, 30], [5, 20]]
private def pA : Pred := .gt (.col 0) (.lit 2)
private def pB : Pred := .eq (.col 1) (.lit 20)
private def bmA : RowBitmap := bitmapOfPred pA bmRows
private def bmB : RowBitmap := bitmapOfPred pB bmRows
private def deletedMask : RowBitmap := [false, true, false, false, true]

#guard applyBitmap (bitmapAnd bmA bmB) bmRows == bmRows.filter (test (.and pA pB))
#guard applyBitmap (bitmapOr bmA bmB) bmRows == bmRows.filter (test (.or pA pB))
#guard applyBitmap (bitmapAndNot (bitmapOfPred pA bmRows) deletedMask) bmRows ==
  (applyBitmap (bitmapNot deletedMask) bmRows).filter (test pA)
#guard popcount (bitmapOr bmA bmB) + popcount (bitmapAnd bmA bmB) == popcount bmA + popcount bmB

/-! ## 4. Metadata-Only Aggregates and Segment-Level Top-N Pruning -/

private def metaSegs : List Segment := [segNoNullLow, segNoNullHigh, segMixedNull, segOnlyNull]

#guard metaCountStar 0 metaSegs == some (concatSegments metaSegs).length
#guard metaCountNull 0 metaSegs ==
  some ((concatSegments metaSegs).countP (fun r => Row.atCol r 0 == .null))
#guard metaCountNonNull 0 metaSegs ==
  some ((concatSegments metaSegs).countP (fun r => Row.atCol r 0 != .null))

-- Stale rowCount metadata is rejected by `checkCountsAt`, falls back to exact count!
private def staleCountSeg : Segment :=
  { rows := [[1], [2], [3]]
    zones := [(0, { bounds := some (1, 3), hasNull := false, rowCount := 99, nullCount := 0 })] }

#guard staleCountSeg.checkCountsAt 0 == false
#guard countStarChecked 0 [segNoNullLow, staleCountSeg] ==
  (concatSegments [segNoNullLow, staleCountSeg]).length

-- Segment-level Top-N threshold skipping
#guard canSkipTopNAsc segNoNullHigh 0 15 == true
#guard canSkipTopNAsc segNoNullLow 0 15 == false
#guard canSkipTopNAsc segOnlyNull 0 15 == true
#guard canSkipTopNDesc segNoNullLow 0 15 == true
#guard canSkipTopNDesc segNoNullHigh 0 15 == false
-- Stale bounds cannot license a checked Top-N skip
private def staleTopNSeg : Segment :=
  { rows := [[1], [25]]
    zones := [(0, { bounds := some (20, 25), hasNull := false, rowCount := 2, nullCount := 0 })] }
#guard canSkipTopNAsc staleTopNSeg 0 10 == true
#guard canSkipTopNAscChecked staleTopNSeg 0 10 == false

/-! ## 5. Dictionary and RLE Columnar Encodings -/

private def dictCells : List Cell :=
  [Cell.text "us", Cell.text "eu", .null, Cell.text "us", Cell.text "ap", Cell.text "us"]
private def dictCol : DictColumn := DictColumn.ofCells dictCells

#guard dictCol.checkCodes == true
#guard dictCol.codec.checkInjective == true
#guard dictCol.decodeAll == dictCells
#guard dictCol.filterMask (· == Cell.text "us") == dictCells.map (· == Cell.text "us")
#guard dictCol.countCode 0 == dictCells.countP (· == Cell.text "us")

private def rleInput : List Cell := [1, 1, 1, .null, .null, 5, 5, 1]
private def rleCol : RleColumn := RleColumn.encode rleInput

#guard rleCol.length == 4
#guard rleCol.expand == rleInput
#guard rleCol.logicalLength == rleInput.length
#guard rleCol.countNonNull == 6
#guard rleCol.countNull == 2
#guard (rleCol.rleFilter (· == 1)).expand == rleInput.filter (· == 1)

/-! ## 6. Columnar Batches, Late Materialization, Repeated Row IDs, Unaligned Batches, Telemetry -/

-- 5-column wide table; filter touches col 0, projection touches col 3 (skipping cols 1, 2, 4!)
private def batchLow : ColumnarBatch :=
  ColumnarBatch.ofRows
    [[1, 10, 100, Cell.text "a", 9],
     [4, 20, 200, Cell.text "b", 8],
     [10, 30, 300, Cell.text "c", 7]] 5 [0] [0] 240

private def batchMid : ColumnarBatch :=
  ColumnarBatch.ofRows
    [[.null, 40, 400, Cell.text "n1", 6],
     [10, 50, 500, Cell.text "d", 5],
     [15, 60, 600, Cell.text "e", 4],
     [15, 70, 700, Cell.text "f", 3]] 5 [0] [0] 320

private def batchAllNull : ColumnarBatch :=
  ColumnarBatch.ofRows
    [[.null, .null, .null, .null, .null],
     [.null, .null, .null, .null, .null]] 5 [0] [0] 160

private def batchHigh : ColumnarBatch :=
  ColumnarBatch.ofRows
    [[25, 80, 800, Cell.text "g", 2],
     [30, 90, 900, Cell.text "h", 1]] 5 [0] [0] 160

private def batchEmpty : ColumnarBatch :=
  ColumnarBatch.ofRows [] 5 [0] [0] 0

private def wideBatches : List ColumnarBatch :=
  [batchLow, batchMid, batchAllNull, batchHigh, batchEmpty]

private def filtGt10 : Pred := .gt (.col 0) (.lit 10)
private def projCol3 : List Expr := [.col 3]

#guard wideBatches.all ColumnarBatch.check == true

-- Reproducible telemetry fixture:
-- 5 segments total: batchLow (skip), batchMid (residual, 2 of 4 survive),
-- batchAllNull (skip), batchHigh (acceptAll, 2 rows), batchEmpty (skip).
private def lateRes := lateMatSegments wideBatches filtGt10 projCol3
#guard lateRes.1 == [[Cell.text "e"], [Cell.text "f"], [Cell.text "g"], [Cell.text "h"]]
#guard lateRes.1 == ((concatBatches wideBatches).filter (test filtGt10)).map (project projCol3)
#guard lateRes.2.segmentsInspected == 5
#guard lateRes.2.segmentsSkipped == 3
#guard lateRes.2.segmentsAcceptedAll == 1
#guard lateRes.2.segmentsResidual == 1
-- Only 2 columns read on batchMid (col 0 + col 3) and 1 column on batchHigh (col 3),
-- vs 5 * 5 = 25 column reads for full-width scanning!
#guard lateRes.2.columnsRead == 3
-- Rows decoded: batchMid (4 filter + 2 late-mat = 6) + batchHigh (2 proj) = 8
#guard lateRes.2.rowsDecoded == 8
#guard lateRes.2.residualTests == 4
#guard lateRes.2.rowsOutput == 4
#guard lateRes.2.fallbacks == 0

-- Repeated row IDs and out-of-order gather:
private def repIds : List Nat := [2, 0, 2, 2, 1]
#guard batchLow.gatherRowIds repIds [.col 0, .col 3] ==
  (repIds.map batchLow.reconstructRow).map (project [.col 0, .col 3])
#guard (batchLow.gatherRowIds repIds [.col 0, .col 3]).length == 5

-- Adversarial: unaligned batch (chunk length mismatch) rejected by `check`, falls back safely!
private def unalignedLenBatch : ColumnarBatch :=
  { batchHigh with
    columns := match batchHigh.columns with
      | ch :: rest => { ch with values := ch.values ++ [99] } :: rest
      | [] => [] }

#guard unalignedLenBatch.check == false
#guard (lateMatSegmentChecked unalignedLenBatch filtGt10 projCol3).2.fallbacks == 1
#guard (lateMatSegmentChecked unalignedLenBatch filtGt10 projCol3).1 ==
  (unalignedLenBatch.toRows.filter (test filtGt10)).map (project projCol3)

-- Adversarial: misaligned NULL mask rejected by `check`, falls back safely!
private def misalignedNullBatch : ColumnarBatch :=
  { batchHigh with
    columns := match batchHigh.columns with
      | ch :: rest => { ch with nullMask := [true, false] } :: rest
      | [] => [] }

#guard misalignedNullBatch.check == false
#guard (lateMatSegmentChecked misalignedNullBatch filtGt10 projCol3).2.fallbacks == 1
#guard (lateMatSegmentChecked misalignedNullBatch filtGt10 projCol3).1 ==
  (misalignedNullBatch.toRows.filter (test filtGt10)).map (project projCol3)

-- Adversarial: stale zone map on columnar batch in mixed sequence triggers fallback only on stale batch!
private def staleColBatch : ColumnarBatch :=
  { batchHigh with
    zones := [(0, { bounds := some (1, 5), hasNull := false, rowCount := 2, nullCount := 0 })] }

#guard staleColBatch.check == false
private def mixedBatches : List ColumnarBatch := [batchLow, staleColBatch, batchMid]
private def mixedRes := lateMatSegmentsChecked mixedBatches filtGt10 projCol3
#guard mixedRes.1 == ((concatBatches mixedBatches).filter (test filtGt10)).map (project projCol3)
#guard mixedRes.2.fallbacks == 1
#guard mixedRes.2.segmentsSkipped == 1

-- Capability descriptor and verified provider fallback:
private def caps : ColumnarCapabilities := {}
private def desc := describeColumnarAccess caps 5 1000 filtGt10 projCol3 8
#guard desc.unionColsCount == 2
#guard desc.estimatedBytes == 16000
#guard desc.estimatedSeeks == 4

private def noneProv : ColumnarProvider := fun _ => none
#guard execFilterProjectWithColumnar noneProv filtGt10 projCol3 (concatBatches wideBatches) ==
  ((concatBatches wideBatches).filter (test filtGt10)).map (project projCol3)

/-! ## 7. Certified Storage Rewrite Rules (`storageRules`): Witnesses, Negative Control, Diamond & Repeated Roots -/

def storageSources : Schemas := fun _ => some [.number, .number, .scalar .text]
def storageDB : DB := fun _ =>
  [[1, 10, Cell.text "a"], [5, 2, Cell.text "b"], [.null, 2, Cell.text "c"], [5, 20, Cell.text "d"]]

-- Positive witness for `storage.prewhere-order`: expensive col0 > col1 before cheap col1 = 2
def prewhereWitness : MultiRoot :=
  .single [.filter (.and (.gt (.col 0) (.col 1)) (.eq (.col 1) (.lit 2))) 0, .scan "t"]

-- Negative control: already ordered (`col1 = 2 AND col0 > col1`)
private def prewhereOrdered : MultiRoot :=
  .single [.filter (.and (.eq (.col 1) (.lit 2)) (.gt (.col 0) (.col 1))) 0, .scan "t"]

-- Positive witness for `stream.calc-fuse` with repeated roots & shared diamond
def lateMatDiamond : MultiRoot :=
  ⟨[.project [.col 2] 1,
    .project [.col 0] 0,
    .filter (.gt (.col 0) (.lit 1)) 0,
    .scan "t"],
   [0, 1, 0]⟩

-- Positive witness for `storage.calc-prewhere-order`
def calcPrewhereWitness : MultiRoot :=
  .single [.calc (.and (.gt (.col 0) (.col 1)) (.isNull (.col 0))) [.col 2] 0, .scan "t"]

#guard Id.run do
  let some r := storageRules.find? (·.id == "storage.prewhere-order") | return false
  let some p := CertifiedPlan.check storageSources prewhereWitness | return false
  let some neg := CertifiedPlan.check storageSources prewhereOrdered | return false
  let posChanged := (r.offer p.val).any fun a =>
    a.output.dag != p.val.dag && a.output.dag.eval storageDB == p.val.dag.eval storageDB
  let negUnchanged := (r.offer neg.val).all fun a => a.output.dag == neg.val.dag
  return posChanged && negUnchanged

#guard Id.run do
  let some r := streamCandidateRules.find? (·.id == "stream.calc-fuse") | return false
  let some p := CertifiedPlan.check storageSources lateMatDiamond | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != p.val.dag && a.output.dag.eval storageDB == p.val.dag.eval storageDB

#guard Id.run do
  let some r := storageRules.find? (·.id == "storage.calc-prewhere-order") | return false
  let some p := CertifiedPlan.check storageSources calcPrewhereWitness | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != p.val.dag && a.output.dag.eval storageDB == p.val.dag.eval storageDB

/-! ## 8. Comprehensive Axiom Hygiene Check -/

run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.Storage.ColZoneMap.ofRows_counts
    , `SummonDB.Storage.decideNotDistinct_sound
    , `SummonDB.Storage.decideNeg_sound
    , `SummonDB.Storage.decideEq_sound
    , `SummonDB.Storage.decideSegment_sound
    , `SummonDB.Storage.BloomFilter.ofRows_valid
    , `SummonDB.Storage.BloomSegment.ofRows_valid
    , `SummonDB.Storage.decideBloomSegment_sound
    , `SummonDB.Storage.scanBloomSegmentChecked_eq_filter
    , `SummonDB.Storage.applyBitmap_ofPred
    , `SummonDB.Storage.bitmapAnd_ofPred
    , `SummonDB.Storage.bitmapOr_ofPred
    , `SummonDB.Storage.deleteVectorPush_eq
    , `SummonDB.Storage.popcount_inclusion_exclusion
    , `SummonDB.Storage.metaCountStar_eq
    , `SummonDB.Storage.metaCountNull_eq
    , `SummonDB.Storage.metaCountNonNull_eq
    , `SummonDB.Storage.countStarChecked_eq
    , `SummonDB.Storage.canSkipTopNAsc_sound
    , `SummonDB.Storage.canSkipTopNDesc_sound
    , `SummonDB.Storage.canSkipTopNAscChecked_sound
    , `SummonDB.Storage.DictCodec.decode_eq_iff
    , `SummonDB.Storage.DictColumn.filterMask_eq_map
    , `SummonDB.Storage.DictColumn.countCode_eq_countCell
    , `SummonDB.Storage.RleColumn.rleFilter_expand
    , `SummonDB.Storage.RleColumn.logicalLength_eq
    , `SummonDB.Storage.RleColumn.countNonNull_eq
    , `SummonDB.Storage.RleColumn.encode_expand
    , `SummonDB.Storage.ColumnChunk.readAt_eq_getD
    , `SummonDB.Storage.ColumnarBatch.check_iff_valid
    , `SummonDB.Storage.ColumnarBatch.gatherRowIds_eq_map
    , `SummonDB.Storage.ColumnarBatch.ofRows_valid
    , `SummonDB.Storage.ColumnarBatch.toRows_ofRows_eq
    , `SummonDB.Storage.lateMatSegment_eq_ref
    , `SummonDB.Storage.lateMatSegmentChecked_eq_ref
    , `SummonDB.Storage.lateMatSegmentsChecked_eq_ref
    , `SummonDB.Storage.execFilterProjectWithColumnar_correct
    , `SummonDB.Storage.execFilterWithColumnar_correct
    , `SummonDB.Storage.exec_calc_withColumnar ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end SummonDB.Tests.Storage.Columnar
