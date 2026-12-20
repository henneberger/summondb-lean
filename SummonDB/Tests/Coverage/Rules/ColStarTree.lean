import SummonDB.Optimizer
import SummonDB.Storage.Pruning
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColStarTree
open DAG Verification
open SummonDB.Storage

/-!
## Contract test for the `col.star-tree` topic

-- GAP: no Star-Tree exists in production. No production declaration mentions a `*`
-- child, a split-dimension order, a split threshold `T`, or Star-Tree traversal, and
-- `col.star-tree` is not a registered rule id: `standardRegistry.rules.map (·.id)`
-- does not contain it (see `notRegistered`). No `Evidence` is registered.

The closest real production primitive is the certified columnar summary path in
`SummonDB.Storage`: `Segment.ofRows` builds a certified `ColZoneMap` per column,
`decideSegment` classifies a segment for a predicate as `skip` / `acceptAll` /
`residual`, and `scanSegmentsChecked` executes that decision. It plays the same
space-time trade-off role as the topic's tree (bounded worst-case work from stored
summaries) but it is a pruning summary, not a pre-aggregation tree, so this file
states that contract directly rather than pretending to traverse a tree.
-/

/-! ### Rule registration: the topic's id really is absent -/

set_option maxHeartbeats 2000000 in
theorem notRegistered : "col.star-tree" ∉ standardRegistry.rules.map (·.id) := by decide

theorem notRegistered_bool :
    (standardRegistry.rules.map (·.id)).contains "col.star-tree" = false := by
  simp [notRegistered]

/-! ### Fixture: split dimensions `(device, os)`, metric `SUM(revenue)` -/

private def device : Nat := 0
private def os : Nat := 1
private def revenue : Nat := 2

/-- Low dimension values: `device = 'phone'`, no `os` value is `'ios'`. -/
private def segLow : Segment :=
  Segment.ofRows [[.text "phone", .text "android", 10],
                  [.text "phone", .text "android", 40]] [device, os, revenue]

/-- High dimension values: `device = 'tv'`, one `os` value is `'ios'`, one NULL revenue. -/
private def segHigh : Segment :=
  Segment.ofRows [[.text "tv", .text "ios", 20],
                  [.text "tv", .text "web", .null]] [device, os, revenue]

/-- Empty segment: every column is all-NULL, so every zone map has no bounds. -/
private def segEmpty : Segment := Segment.ofRows [] [device, os, revenue]

private def segs : List Segment := [segEmpty, segLow, segHigh]

/-- `WHERE device = 'tv' AND revenue > 15`: constrained split dimension plus metric test. -/
private def qTv : Pred :=
  .and (.eq (.col device) (.lit (.text "tv"))) (.gt (.col revenue) (.lit (.num 15)))

/-- `WHERE os = 'ios'`: equality on the second split dimension. -/
private def qIos : Pred := .eq (.col os) (.lit (.text "ios"))

/-- `WHERE os IS NULL`: null-mask-only predicate. -/
private def qOsNull : Pred := .isNull (.col os)

/-- `WHERE revenue > 15`: range predicate on the metric column. -/
private def qRevenue : Pred := .gt (.col revenue) (.lit (.num 15))

/-- `WHERE device = 'watch'`: matches nothing anywhere (near miss). -/
private def qNever : Pred := .eq (.col device) (.lit (.text "watch"))

/-- `WHERE revenue > 1000`: out-of-range metric test (near miss). -/
private def qHuge : Pred := .gt (.col revenue) (.lit (.num 1000))

/-! ### Independent expected tables (written by hand) -/

private def rowsLow : Table :=
  [[.text "phone", .text "android", 10], [.text "phone", .text "android", 40]]

private def rowsHigh : Table :=
  [[.text "tv", .text "ios", 20], [.text "tv", .text "web", .null]]

private def allRows : Table := rowsLow ++ rowsHigh

private def expectedTv : Table := [[.text "tv", .text "ios", 20]]
private def expectedIos : Table := [[.text "tv", .text "ios", 20]]
private def expectedOsNull : Table := [[.text "tv", .text "web", .null]]
private def expectedRevenue : Table :=
  [[.text "phone", .text "android", 40], [.text "tv", .text "ios", 20]]

/-! ### Production summaries and decisions -/

/-- The `*`-like total of a dimension column: one zone map covering every value. -/
private def starOf (col : Nat) (t : Table) : ColZoneMap :=
  (ColZoneMap.ofRows col t).getD { bounds := none, hasNull := false }

/-- The production checked scan over the concatenated segments. -/
private def scan (p : Pred) : Table := scanSegmentsChecked p segs

set_option maxHeartbeats 1000000 in
theorem summaries_match :
    (starOf device allRows).rowCount = allRows.length ∧
    (starOf os allRows).hasNull = false ∧
    (starOf revenue allRows).hasNull = true ∧
    (starOf revenue allRows).rowCount = 4 := by decide

set_option maxHeartbeats 6000000 in
/-- Concrete decisions: a constrained dimension skips segments that cannot match; the
all-NULL dimension collapses to `acceptAll`; NULLs stay on the residual path. -/
theorem decisions :
    decideSegment segLow qTv = .skip ∧
    decideSegment segHigh qTv = .residual qTv ∧
    decideSegment segEmpty qTv = .skip ∧
    decideSegment segLow qIos = .skip ∧
    decideSegment segHigh qIos = .residual qIos ∧
    decideSegment segEmpty qOsNull = .acceptAll ∧
    decideSegment segHigh qOsNull = .residual qOsNull ∧
    decideSegment segLow qRevenue = .residual qRevenue := by decide

set_option maxHeartbeats 4000000 in
theorem scans :
    scan qTv = expectedTv ∧
    scan qIos = expectedIos ∧
    scan qOsNull = expectedOsNull ∧
    scan qRevenue = expectedRevenue := by decide

set_option maxHeartbeats 4000000 in
/-- Positive and negative boundaries: near misses are skipped everywhere, while an
all-NULL column still matches through the null mask. -/
theorem nearMisses :
    decideSegment segLow qNever = .skip ∧
    decideSegment segHigh qNever = .skip ∧
    scan qNever = [] ∧
    decideSegment segLow qHuge = .skip ∧
    scan qHuge = [] ∧
    decideSegment segEmpty (.isNull (.col revenue)) = .acceptAll ∧
    scan (.isNull (.col revenue)) = [] := by decide

set_option maxHeartbeats 4000000 in
/-- Metadata-only counts over the same certified segments, including an empty list. -/
theorem metadataCounts :
    metaCountStar device segs = some 4 ∧
    metaCountNull os segs = some 1 ∧
    metaCountNonNull os segs = some 3 ∧
    metaCountStar device segs = some allRows.length ∧
    metaCountStar device [] = some 0 := by decide

/-! ### Guards over the same independent expectations -/

#guard decideSegment segLow qTv == .skip
#guard decideSegment segHigh qTv == .residual qTv
#guard decideSegment segEmpty qTv == .skip
#guard decideSegment segLow qIos == .skip
#guard decideSegment segHigh qIos == .residual qIos
#guard decideSegment segEmpty qOsNull == .acceptAll
#guard decideSegment segHigh qOsNull == .residual qOsNull
#guard decideSegment segLow qRevenue == .residual qRevenue
#guard decideSegment segLow qNever == .skip
#guard decideSegment segEmpty qNever == .skip
#guard decideSegment segLow qHuge == .skip

#guard scan qTv == expectedTv
#guard scan qIos == expectedIos
#guard scan qOsNull == expectedOsNull
#guard scan qRevenue == expectedRevenue
#guard scan qNever == []
#guard scan qHuge == []

#guard metaCountStar device segs == some 4
#guard metaCountNull os segs == some 1
#guard metaCountNonNull os segs == some 3
#guard metaCountStar device segs == some allRows.length
#guard metaCountStar device [] == some 0

#guard (starOf revenue segHigh).hasNull && !(starOf os segLow).hasNull
#guard (starOf device allRows).rowCount == allRows.length
#guard concatSegments segs == allRows

end SummonDB.Tests.Coverage.ColStarTree
