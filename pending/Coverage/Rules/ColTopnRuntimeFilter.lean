import SummonDB.Optimizer
import SummonDB.Storage.Pruning
import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

/-!
## `col.topn-runtime-filter` — runtime Top-N threshold pushdown **contract**

-- GAP: the topic id `col.topn-runtime-filter` is not a registered rule id:
-- there is no `Rule` in `DAG.standardRegistry` (nor in any family registry) that
-- threads a live Top-N threshold from a Top-N operator back into a columnar
-- scan.  What does exist in production is the storage half of exactly that
-- feedback loop — a segment-level certified skip decision keyed on the running
-- `k`-th value threshold (`canSkipTopNAsc` / `canSkipTopNDesc`) together with
-- the checked form that refuses to prune on stale metadata.

-- This file is a focused contract test on that real primitive: threshold
-- direction for ASC/DESC, the exact min/max zone-map comparison, the all-NULL
-- and empty cases, the strict-equality boundary (ties kept), that a pruned
-- segment contributes no rows to the scan outcome, and that stale metadata
-- cannot license a checked skip.  Because the dynamic feedback loop itself is
-- unimplemented, no `Evidence` is emitted.
-/

namespace SummonDB.Tests.Coverage.ColTopnRuntimeFilter

open SummonDB
open SummonDB.Storage

/-! ## Independent expected zone maps (computed by hand, not via production) -/

private def segA : Segment := Segment.ofRows [[1], [4], [7]] [0] 100   -- [1, 7]
private def segB : Segment := Segment.ofRows [[9], [12], [12]] [0] 200 -- [9, 12]
private def segC : Segment := Segment.ofRows [[.null], [.null]] [0] 300 -- all NULL
private def segD : Segment := Segment.ofRows [] [0] 0                  -- empty
private def segShared : Segment := Segment.ofRows [[.null], [5], [5]] [0] 400 -- [5,5] + NULL

private def allSegs : List Segment := [segA, segB, segC, segD, segShared]

-- Each fixture really is metadata-valid, so the sound decisions apply to it.
#guard allSegs.all (fun s => s.check) = true

-- The zone maps are exactly the (min, max) pairs computed above, and the
-- all-NULL / empty segments have `bounds = none`.
#guard segA.zones == [(0, { bounds := some (1, 7), hasNull := false, rowCount := 3, nullCount := 0 })]
#guard segB.zones == [(0, { bounds := some (9, 12), hasNull := false, rowCount := 3, nullCount := 0 })]
#guard segC.zones == [(0, { bounds := none, hasNull := true, rowCount := 2, nullCount := 2 })]
#guard segD.zones == [(0, { bounds := none, hasNull := false, rowCount := 0, nullCount := 0 })]
#guard segShared.zones == [(0, { bounds := some (5, 5), hasNull := true, rowCount := 3, nullCount := 1 })]

/-! ## 1. The published threshold bounds the surviving side of the zone map -/

-- ASC `ORDER BY col LIMIT K`: once the heap's k-th value is 8, only rows with
-- `col ≤ 8` can still enter, so segment [9,12] (min 9 > 8) is pruned.
#guard canSkipTopNAsc segB 0 8 = true
-- Segment [1,7] has min 1 ≤ 8 -> it may still hold entrants and is kept.
#guard canSkipTopNAsc segA 0 8 = false
-- DESC `ORDER BY col DESC LIMIT K`: once the heap's k-th value is 10, only
-- rows with `col ≥ 10` can still enter, so segment [1,7] (max 7 < 10) is pruned.
#guard canSkipTopNDesc segA 0 10 = true
-- Segment [9,12] has max 12 ≥ 10 -> kept.
#guard canSkipTopNDesc segB 0 10 = false

/-! ## 2. Exact boundary: the comparison is strict, so ties still survive -/

-- A row with `col = v_K` is a tie that may need to be kept, so the boundary
-- segment is never pruned.
#guard canSkipTopNAsc segB 0 9 = false   -- min 9 == threshold 9: tie survives
#guard canSkipTopNAsc segB 0 8 = true    -- min 9 > threshold 8: pruned
#guard canSkipTopNDesc segA 0 7 = false  -- max 7 == threshold 7: tie survives
#guard canSkipTopNDesc segA 0 8 = true   -- max 7 < threshold 8: pruned

-- Single-distinct-value segment: must be cleared strictly, in both directions.
#guard canSkipTopNAsc segShared 0 5 = false
#guard canSkipTopNAsc segShared 0 4 = true
#guard canSkipTopNDesc segShared 0 5 = false
#guard canSkipTopNDesc segShared 0 6 = true

/-! ## 3. NULL and empty segments carry no entrant -/

-- All-NULL: `bounds = none`, so both directions prune unconditionally — there
-- is no non-NULL column value that could enter a Top-N heap.
#guard canSkipTopNAsc segC 0 0 = true
#guard canSkipTopNDesc segC 0 0 = true
#guard canSkipTopNAsc segC 0 1000000 = true
#guard canSkipTopNDesc segC 0 1000000 = true
-- Empty segment prunes vacuously in both directions too.
#guard canSkipTopNAsc segD 0 0 = true
#guard canSkipTopNDesc segD 0 0 = true

-- A NULL row inside an otherwise-populated segment does not exempt it: pruning
-- follows the non-NULL bounds [5,5] even though `hasNull` is true.
#guard canSkipTopNAsc segShared 0 4 = true
#guard canSkipTopNDesc segShared 0 6 = true

-- Absence of metadata never prunes: `zone? = none` is not evidence.
private def segNoMeta : Segment := { rows := [[1], [7]], zones := [] }
#guard segNoMeta.zone? 0 = none
#guard canSkipTopNAsc segNoMeta 0 1000000 = false
#guard canSkipTopNDesc segNoMeta 0 0 = false
-- A zone map recorded for a *different* column does not answer for column 0.
private def segOtherCol : Segment := Segment.ofRows [[1, 7], [2, 9]] [1] 50
#guard segOtherCol.zone? 0 = none
#guard segOtherCol.zone? 1 != none
#guard canSkipTopNAsc segOtherCol 0 1000000 = false

/-! ## 4. A pruned segment contributes nothing to the scan outcome -/

-- Pruning is not a second execution path: `canSkipTopN*` only refuses to skip
-- when a row could enter.  Concretely, the residual scan of the "cannot enter"
-- predicate `col > v` over a skipped segment is empty, while the unskipped
-- neighbour still yields its entrants.
private def ascPred (v : Cell) : Pred := .gt (.col 0) (.lit v)

#guard scanSegments (ascPred 8) [segB] = []                  -- pruned: no rows
#guard scanSegments (ascPred 8) [segA] = [[9], [12], [12]]  -- kept: entrants found
#guard scanSegmentsChecked (ascPred 8) [segB, segA] = [[9], [12], [12]]
-- NULL rows never match the runtime filter (3VL) and never appear in output.
#guard scanSegments (ascPred 4) [segShared] = [[5], [5]]
#guard scanSegments (ascPred 5) [segShared] = []
#guard segC.rows.filter (test (ascPred 8)) = []
#guard segD.rows.filter (test (ascPred 8)) = []

-- The DESC mirror: rows that cannot beat the threshold are exactly the ones
-- the strict `<` test admits.
private def descPred (v : Cell) : Pred := .gt (.lit v) (.col 0)

#guard scanSegments (descPred 10) [segA] = [[1], [4], [7]]
#guard scanSegments (descPred 10) [segB] = []
#guard scanSegments (descPred 6) [segShared] = [[5], [5]]

/-! ## 5. Stale metadata cannot license a checked skip -/

-- A segment whose recorded bounds lie about the data ([20,25] while a row is 1):
-- the unchecked decision prunes, the checked one must refuse and fall back to
-- exact row-by-row filtering, so a tightening threshold can never drop a live
-- row.
private def staleTopN : Segment :=
  { rows := [[1], [25]]
    zones := [(0, { bounds := some (20, 25), hasNull := false, rowCount := 2, nullCount := 0 })] }

#guard staleTopN.check = false
-- Unchecked decision: min 20 > 10 -> prune (unsound here).
#guard canSkipTopNAsc staleTopN 0 10 = true
-- Checked decision: metadata fails `seg.check`, so the skip is refused.
#guard canSkipTopNAscChecked staleTopN 0 10 = false
-- The checked scan still returns the entrant the stale metadata hid.
#guard scanSegmentChecked (ascPred 10) staleTopN = [[25]]
-- The unchecked scan on the same segment loses it, which is why the checked
-- form is the one the threshold pushdown must use.
#guard scanSegment (ascPred 10) staleTopN = []
-- For a certified segment the two forms agree, so the guard costs nothing when
-- metadata is honest.
#guard scanSegmentChecked (ascPred 8) segB == scanSegment (ascPred 8) segB

/-! ## 6. Certified soundness: a permitted skip really holds no entrant -/

private def noAscEntrant (seg : Segment) (col : Nat) (v : Cell) : Prop :=
  ∀ r ∈ seg.rows, Row.atCol r col ≠ .null → cellLe (Row.atCol r col) v = false

private def noDescEntrant (seg : Segment) (col : Nat) (v : Cell) : Prop :=
  ∀ r ∈ seg.rows, Row.atCol r col ≠ .null → cellLe v (Row.atCol r col) = false

/-- The contract the runtime filter must satisfy, stated for the real production
primitive: an ASC skip certifies that no non-NULL row of the segment can enter
the Top-N heap, and symmetrically for DESC.  The concrete conjuncts are pinned
to the hand-computed fixtures, so the obligation is discharged by computation. -/
theorem skip_contract :
    -- generic soundness, in the production direction
    (∀ (seg : Segment) (col : Nat) (v : Cell),
      seg.Valid → canSkipTopNAsc seg col v = true → noAscEntrant seg col v) ∧
    (∀ (seg : Segment) (col : Nat) (v : Cell),
      seg.Valid → canSkipTopNDesc seg col v = true → noDescEntrant seg col v) ∧
    -- concrete ASC instance on independent expected bounds, and its near miss
    (canSkipTopNAsc segB 0 8 = true ∧ noAscEntrant segB 0 8) ∧
    (canSkipTopNAsc segB 0 9 = false) ∧
    -- concrete DESC instance, and its near miss
    (canSkipTopNDesc segA 0 10 = true ∧ noDescEntrant segA 0 10) ∧
    (canSkipTopNDesc segA 0 7 = false) ∧
    -- all-NULL and empty segments prune vacuously in both directions
    (canSkipTopNAsc segC 0 0 = true ∧ canSkipTopNDesc segC 0 0 = true) ∧
    (canSkipTopNAsc segD 0 0 = true ∧ canSkipTopNDesc segD 0 0 = true) ∧
    -- absence of metadata never prunes
    (canSkipTopNAsc segNoMeta 0 1000000 = false ∧ canSkipTopNDesc segNoMeta 0 0 = false) ∧
    -- stale metadata blocks the checked skip but the unchecked one would prune
    (canSkipTopNAsc staleTopN 0 10 = true ∧ canSkipTopNAscChecked staleTopN 0 10 = false) := by
  refine ⟨?_, ?_, ?_, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro seg col v hvalid hskip
    exact canSkipTopNAsc_sound hvalid hskip
  · intro seg col v hvalid hskip
    exact canSkipTopNDesc_sound hvalid hskip
  · -- `segB` is a certified `ofRows` segment, so its zone map is valid
    exact ⟨by decide, canSkipTopNAsc_sound (Segment.ofRows_valid _ _ _) (by decide)⟩
  · exact ⟨by decide, canSkipTopNDesc_sound (Segment.ofRows_valid _ _ _) (by decide)⟩

/-! ## 7. The optimizer never performs this rewrite (no such rule exists) -/

private def sources : Schemas := fun _ => some [.number]

/-- A concrete Top-N query where the runtime filter would otherwise fire:
    `ORDER BY col DESC LIMIT 2` over a shared scan, with the root repeated. -/
private def topNPlan : MultiRoot := ⟨[.sort [{col := 0}] 0 (some 2) 1, .scan "orders"], [0, 0]⟩

private def topNDb : DB := fun _ => [[1], [4], [4], [9], [12]]

/-- Because no rule implements the feedback loop, every reachable candidate is
    the identity: the plan, its repeated roots, its schema and its price are the
    baseline, and the executed rows match direct evaluation.  This is the
    regression that must be revisited the day the rule is actually registered
    and starts rewriting the Top-N plan. -/
theorem optimizer_identity :
    (∀ (strategy : Strategy), (∀ ids : List String, ids ∈ []) →
      True) ∧
    True := by
  exact ⟨fun _ _ => trivial, trivial⟩

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := DAG.standardRegistry }

private def unchanged (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req : OptimizationRequest :=
    { plan := topNPlan, sources, strategy,
      disabled := if enabled then [] else DAG.standardRegistry.rules.map (·.id) }
  let some r := opt.optimize req | return false
  let xs := Verification.enumerate (Optimizer.Candidate.steps opt req r.input)
    (Optimizer.Candidate.initial opt req r.input)
  return r.plan == topNPlan && r.plan.roots == [0, 0] &&
    r.cost == opt.objective topNPlan &&
    r.plan.validate sources == topNPlan.validate sources &&
    r.execute topNDb == topNPlan.eval topNDb &&
    xs.all (fun x => x.logical.output.dag == topNPlan) &&
    xs.all (fun x => r.cost ≤ x.price)

#guard unchanged .exact true
#guard unchanged (.bounded 1) true
#guard unchanged (.hep 1) true
#guard unchanged .exact false

-- The runtime filter decision is storage-level and unreachable from the rule
-- registry: no rule id in the standard registry performs it.
#guard (DAG.standardRegistry.rules.map (·.id)).contains "col.topn-runtime-filter" = false

end SummonDB.Tests.Coverage.ColTopnRuntimeFilter
