import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Optimizer.Execution.AnalyticBounds
import SummonDB.Verification.Coverage

/-!
# `col.min-competitive-topn` — Cross-Driver Min-Competitive Top-N Bound Pushback

-- GAP: There is **no** registered rewrite rule and **no** runtime object named
-- `col.min-competitive-topn` in production; the topic id appears only in the
-- documentation header of `SummonDB/Storage/Summaries/MetadataAgg.lean`. There is
-- also no production driver/segment-worker coordinator that *aggregates local
-- `K`-th bounds into a shared global threshold and pushes that threshold back into
-- the readers*: `canSkipTopNDesc` already takes the caller-supplied threshold and
-- the parallel execution paths (`SourceBlocks.run`, `RankStore.window`,
-- `Analytic.parallelScalar`) never exchange a competitive bound between drivers.
--
-- Consequently this file does not claim `Evidence` for the topic. Instead it is a
-- focused executable contract over the closest *real* production primitives that
-- the cross-driver pushback is built from:
--   * `SummonDB.Storage.canSkipTopNDesc` / `canSkipTopNDescChecked` and their
--     soundness theorems (the bound pushback itself: push a threshold into a
--     segment reader and skip when the segment cannot beat it);
--   * `SummonDB.topKSlice` / `TopFetch.boundedTopK` (the local per-driver Top-N
--     heap whose `K`-th value is the competitive bound);
--   * `SummonDB.Stream.Serving.RankStore.window` (a real parallel Top-N query that
--     ranks per-shard heaps and merges them);
--   * `MultiRoot` optimization at every strategy for the exact query.
-/

namespace SummonDB.Tests.Coverage.ColMinCompetitiveTopn
open DAG SummonDB.Storage SummonDB.Stream.Serving

/-! ## 1. Fixture: a parallel Top-N query over per-driver segments -/

/-- `ORDER BY score DESC LIMIT 2` is `descending := true`, and a prefix
(`FETCH` 2) is reached by draining the bounded top-K. Descending order puts the
largest values first, so a segment is skippable exactly when `canSkipTopNDesc`
reports `threshold > max`. -/
private def keys : List SortKey := [{col := 0, descending := true}]

/-- Segment per driver. `fast` holds the large scores, `slow` the small ones. -/
private def segFast : Segment := Segment.ofRows [[950], [940], [940], [.null]] [0]
private def segSlow : Segment := Segment.ofRows [[120], [110], [.null]] [0]
private def segMid  : Segment := Segment.ofRows [[700], [120]] [0]
private def segNull : Segment := Segment.ofRows [[.null], [.null]] [0]
private def segEmpty : Segment := Segment.ofRows [] [0]

private def drivers : List Segment := [segFast, segSlow, segMid, segNull, segEmpty]
private def allRows : Table := concatSegments drivers

/-- The competitive threshold a **fast driver** discovers: its local `K`-th
best score (`K = 2`, so the 2nd largest value of `segFast`). -/
private def fastBound : Cell := .num 940

/-- `segFast` itself is *not* skippable at its own bound (ties still count). -/
#guard canSkipTopNDesc segFast 0 fastBound == false
-- The slow driver's whole segment cannot beat the global threshold:
#guard canSkipTopNDesc segSlow 0 fastBound == true
-- ... but its own local bound (its 2nd-best, 110) would not have pruned it:
#guard canSkipTopNDesc segSlow 0 (.num 110) == false
-- Mixed segment straddles the bound, so it is kept.
#guard canSkipTopNDesc segMid 0 fastBound == false
-- NULL-only and empty segments carry no non-NULL value that could beat any bound.
#guard canSkipTopNDesc segNull 0 fastBound == true
#guard canSkipTopNDesc segEmpty 0 fastBound == true

/-- Stale/distrusted metadata cannot license a checked skip. -/
private def staleSeg : Segment :=
  { rows := [[950], [120]]
    zones := [(0, { bounds := some (100, 130), hasNull := false, rowCount := 2, nullCount := 0 })] }

#guard canSkipTopNDesc staleSeg 0 fastBound == true
#guard canSkipTopNDescChecked segSlow 0 fastBound == true
#guard canSkipTopNDescChecked staleSeg 0 fastBound == false

/-- Push the bound back into every driver and keep the rows of the surviving
segments only. This is the cross-driver pushback, expressed with the real
production skip predicate. -/
private def readWithBound (bound : Cell) (segs : List Segment) : Table :=
  segs.flatMap fun seg =>
    if canSkipTopNDescChecked seg 0 bound then [] else seg.rows

#guard readWithBound fastBound drivers == segFast.rows ++ segMid.rows

/-! ## 2. The pushed bound is conservative for the Top-N answer -/

private def topK : Nat := 2

private def toHits (rows : Table) : List Hit := rows.zipIdx.filterMap fun e =>
  (e.1.atCol 0).number?.map fun v => (v, e.2)

/-- Clamp `Cell.num` values to the ℚ carrier of `Hit` so the ranking of the
production `SearchQuery` machinery can be used on this fixture. -/
private def rankedScores (rows : Table) : List ℚ :=
  (topKSlice keys 0 topK rows).filterMap fun r => (r.atCol 0).number?

/-- Full scan answering the Top-N query. -/
private def fullAnswer : List ℚ := rankedScores allRows
/-- Answer after the min-competitive bound was pushed into every driver. -/
private def pushedAnswer : List ℚ := rankedScores (readWithBound fastBound drivers)

#guard fullAnswer == [950, 940]
#guard pushedAnswer == fullAnswer
#guard rankedScores (readWithBound (.num 110) drivers) == fullAnswer
#guard rankedScores absent == []
-- An aggressively tight bound closes the top-K without reading the slow driver,
-- and the rows it drops are exactly the ones it can never answer with.
#guard (readWithBound fastBound drivers).length < allRows.length
#guard (readWithBound fastBound drivers) == segFast.rows ++ segMid.rows
-- Boundary: the bound equals the last score kept by the answer; one below it
-- keeps strictly more rows, one above it would lose the answer.
#guard rankedScores (readWithBound (.num 941) drivers) == [950]
#guard rankedScores (readWithBound (.num 939) drivers) == fullAnswer
-- Boundary on the slow driver: threshold 120 < max 120 is NOT a skip.
#guard canSkipTopNDesc segSlow 0 (.num 120) == false
#guard canSkipTopNDescChecked segSlow 0 (.num 121) == true
#guard canSkipTopNDesc segMid 0 (.num 700) == false
#guard canSkipTopNDesc segMid 0 (.num 701) == true

/-- The pushed bound can only shrink the read set, never change the answer. -/
private def soundOfBound (bound : Cell) : Prop :=
  topKSlice keys 0 topK (readWithBound bound drivers) = topKSlice keys 0 topK allRows

private def absent : List Row := []

/-- Any bound that keeps every row whose score is at least `fastBound` still
answers the query exactly, because the answer is already closed by `segFast`. -/
theorem pushed_bound_is_exact :
    topKSlice keys 0 topK (readWithBound fastBound drivers) =
      topKSlice keys 0 topK allRows := by decide

/-- A bound that drops a row beating the answer would break the query, which
is why the pushed value must come from the *global* K-th best, not a cheaper
local one: with the slow driver's own local bound the read set still happens to
be complete only because `110` is small. -/
theorem local_bound_of_slow_driver_would_not_help :
    canSkipTopNDesc segSlow 0 (.num 110) = false ∧
    canSkipTopNDesc segSlow 0 fastBound = true := by decide

/-! ## 3. Soundness of the pushback, from the production theorems -/

/-- Every row the bound pushback discards is NULL or strictly below the bound. -/
theorem pushed_rows_cannot_beat_bound {bound : Cell} {seg : Segment}
    (hskip : canSkipTopNDescChecked seg 0 bound = true) :
    ∀ r ∈ seg.rows, Row.atCol r 0 ≠ .null → cellLe bound (Row.atCol r 0) = false :=
  canSkipTopNDescChecked_sound hskip

/-- The same statement with certified metadata only. -/
theorem pushed_rows_cannot_beat_bound_certified {bound : Cell} {seg : Segment}
    (hvalid : seg.Valid) (hskip : canSkipTopNDesc seg 0 bound = true) :
    ∀ r ∈ seg.rows, Row.atCol r 0 ≠ .null → cellLe bound (Row.atCol r 0) = false :=
  canSkipTopNDesc_sound hvalid hskip

/-- For the concrete fixture: the slow driver contributes nothing at or above
the pushed bound, so dropping it cannot remove an answer row. -/
theorem slow_driver_contributes_nothing :
    ∀ r ∈ segSlow.rows, Row.atCol r 0 ≠ .null →
      cellLe fastBound (Row.atCol r 0) = false :=
  canSkipTopNDesc_sound (Segment.ofRows_valid _ _)
    (by decide : canSkipTopNDesc segSlow 0 fastBound = true)

/-- The kept rows of the pushed read set are exactly the rows of the segments
that were not skipped. -/
theorem pushed_read_set_shape :
    readWithBound fastBound drivers = segFast.rows ++ segMid.rows := by decide

/-! ## 4. The real parallel Top-N production path (`RankStore.window`) -/

/-- Witness for the production parallel Top-N path: per-shard local heaps are
merged with `topKSlice`. It only constructs a `RankStore` when the parallel
answer *equals* the exact ranked answer, so a successful construction is itself
a certified exchange of the local bounds. -/
private def rankRows : Table := [[950], [940], [940], [.null], [120], [110], [700], [120]]
private def flatRows : Table := [[1], [2], [3], [2], [4]]

private def windowed : Option RankStore :=
  RankStore.window (.num 0) keys topK 4 1000 rankRows

#guard windowed.isSome
#guard windowed.map (fun s => s.output) == some [[950], [940]]
#guard windowed.map (fun s => s.output) == some (rankedScores rankRows)
-- The exact-rank certificate is the store's own field.
#guard windowed.all (fun s => s.output = (orderRows keys s.input).take topK)
-- A window over a schema-incompatible/unsorted key set is refused.
#guard (RankStore.window (.num 0) [{col := 3, descending := true}] topK 4 1000 rankRows).isNone
-- Refused when the shards cannot actually split the work.
#guard (RankStore.window (.num 0) keys topK 1 1000 rankRows).isNone
-- Serving the store returns the stored answer for the identical request only.
#guard windowed.bind (fun s => s.serve keys 0 topK rankRows) |>.map (·.val) ==
    some [[950], [940]]
#guard windowed.bind (fun s => s.serve keys 0 topK flatRows) |>.isNone

/-- The production per-shard/merge construction preserves the exact Top-N
answer for the flat fixture (no NULL, no overflow). -/
theorem rank_window_exact :
    (RankStore.window (.num 0) keys topK 4 1000 flatRows).map (fun s => s.output) =
      some (topKSlice keys 0 topK flatRows) := by decide

/-! ## 5. `topKSlice` is the local-heap semantics behind the bound -/

/-- The local `K`-th best value of a driver is the last score of its slice. -/
private def localBound (rows : Table) : Option ℚ :=
  (rankedScores rows).reverse.head?

#guard localBound segFast.rows == some 940
#guard localBound segSlow.rows == some 110
#guard localBound segMid.rows == some 120
#guard localBound segNull.rows == none
#guard localBound segEmpty.rows == none

/-- Bounded top-K keeps at most `fetch` rows, and the stable-tie answer matches
the full sort. -/
theorem topKSlice_shape :
    (topKSlice keys 0 topK allRows).length ≤ topK ∧
    (topKSlice keys 0 topK allRows).length = 2 := by decide

theorem topKSlice_ties_stable :
    topKSlice keys 0 3 segFast.rows = [[950], [940], [940]] := by decide

theorem topKSlice_zero_fetch :
    topKSlice keys 0 0 allRows = [] := by decide

/-! ## 6. Registration: there is no rule to register -/

-- GAP: `col.min-competitive-topn` is documented but never registered; the
-- registry contains no such rule id, so no all-db rewrite semantics and no
-- `Evidence` audit entry are claimed here. The assertion below pins that fact
-- (a *positive* registration assertion would be fabricated).
private def registeredIds : List String :=
  standardRegistry.rules.map (·.id)

theorem topic_is_documented_not_registered :
    "col.min-competitive-topn" ∈ Verification.topics ∧
    "col.min-competitive-topn" ∉ registeredIds := by decide

/-! ## 7. Optimization at every strategy preserves the concrete answer -/

/-- The query whose answer the pushed bound must preserve:
`scan -> sort desc offset 0 fetch 2 -> project [0]`. -/
private def graph : Graph :=
  [.sort keys 0 (some topK) 0, .scan "t", .project [.col 0] 1]

private def plan : MultiRoot := ⟨[0, 2, 0], graph⟩
private def db : DB := fun name => if name == "t" then allRows else []
private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else registeredIds }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 } }

private def expected : List Table :=
  [[.num 950], [.num 940], [], [], [.num 950], [.num 940], [], []]

/-- Whatever the optimizer decides, execution still yields the exact Top-N rows
for every root, in the preserved root order (with the duplicated root `0`). -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan.validate sources == plan.validate sources &&
    r.execute db == expected &&
    r.execute db {} == expected &&
    r.plan.eval db == plan.eval db

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard expected.length == plan.roots.length

private def emptyDb : DB := fun _ => [[], []]

#guard opt.optimize (request .exact true) |>.isSome
#guard (opt.optimize (request .exact true)).map (fun r => r.execute emptyDb) ==
    some (plan.eval emptyDb)

/-! ## 8. Near misses and boundaries of the push predicate -/

-- Empty and NULL-only segments never carry a beatable row.
#guard canSkipTopNDesc segNull 0 (.num 0) == true
#guard canSkipTopNDesc segEmpty 0 (.num 0) == true
-- A missing zone map is not a license to skip.
private def noZone : Segment := { rows := [[950], [120]], zones := [] }
#guard canSkipTopNDesc noZone 0 fastBound == false
#guard canSkipTopNDescChecked noZone 0 fastBound == false
-- Incomparable cells (text threshold against numeric data) do not skip either.
#guard canSkipTopNDesc segSlow 0 (.text "zzz") == false
-- Multiplicity: duplicate maximal values are all retained by the skip boundary.
#guard segFast.rows.length == 4 && (segFast.rows.filter (fun r => r.atCol 0 == .num 940)).length == 2
-- The pushed read set preserves duplicates in driver order.
#guard (readWithBound fastBound drivers).filter (fun r => r.atCol 0 == .num 940) == [[940], [940]]

end SummonDB.Tests.Coverage.ColMinCompetitiveTopn
