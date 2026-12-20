import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Storage.Pruning
import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Verification.Coverage

/-!
-- GAP: `col.agg-runtime-filter` (aggregation-operator-pushed runtime `IN`/Top-N filters,
-- constructed inside HashAggregate as its hash table populates) is NOT implemented in
-- production: no rule id, no expansion and no runtime-filter constructor exist for it.
-- The closest REAL primitives are:
--   * `DAG.groupTopKey` — registered as `agg.groupby-top-key`, which rewrites
--     `LIMIT K` over `GROUP BY k` (Top-N bound on the group key) into a first pass over the
--     narrow key column plus an inner lookup join that only gathers the winning groups
--     (the certified analogue of pushing a Top-N bound down to the shared scan);
--   * `SummonDB.Storage.canSkipTopNAscChecked` — the certified ascending Top-N threshold
--     segment skip used by a scan under a cutoff.
-- Evidence is therefore omitted; the file is a focused executable contract test on
-- `agg.groupby-top-key` and the checked Top-N threshold skip.
-/

namespace SummonDB.Tests.Coverage.ColAggRuntimeFilter
open DAG Storage Verification

private def ruleId : String := "agg.groupby-top-key"

/-- Not implemented in production; used only to document the topic's absence. -/
private def runtimeFilterId : String := "col.agg-runtime-filter"

private def rules : List Rule := standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def metric : AggCall := { fn := .sum (.col 1) }

/-- `GROUP BY k ORDER BY k LIMIT 2, SUM(v)` — the Top-N bound on the group key. -/
private def grouped : Grouping := { keys := [.col 0], calls := [metric] }

private def input : MultiRoot :=
  ⟨[.sort [⟨0, .asc, none⟩] 0 (some 2) 0, .aggregate grouped 0, .scan "events"],
   [0, 2, 0]⟩

private def output : MultiRoot :=
  ⟨[.aggregate grouped 2,
     .sort [⟨0, .asc, none⟩] 0 (some 2) 0,
     .aggregate { keys := [.col 0], calls := [] } 0,
     .scan "events"],
   [0, 3, 0]⟩

private def data : DB := fun _ =>
  [[1, 10], [2, 5], [1, .null], [3, 7], [2, 5], [5, 100], [.null, 4]]

private def expected : Table := [[.null, 4], [1, 10]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧ rules.length = 1 ∧
    runtimeFilterId ∉ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (groupTopKey.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, fun m db => groupTopKey.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step groupTopKey input = output ∧
    output.validate sources = input.validate sources ∧
    output.eval data = input.eval data ∧
    input.eval data = expected := by decide

/-! ### Negatives: the Top-N bound is not invented where no `LIMIT` exists -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem negatives :
    -- No FETCH: unordered/limited-free grouping must be left untouched.
    MultiRoot.step groupTopKey
        (⟨[.aggregate grouped 0, .scan "events"], [0, 1, 0]⟩ : MultiRoot) =
      ⟨[.aggregate grouped 0, .scan "events"], [0, 1, 0]⟩ ∧
    -- The bound reads the wrong sort column (`col 1`, the metric) for this expansion.
    MultiRoot.step groupTopKey
        (⟨[.sort [⟨1, .asc, none⟩] 0 (some 2) 0, .aggregate grouped 0,
           .scan "events"], [0, 2, 0]⟩ : MultiRoot) =
      ⟨[.sort [⟨1, .asc, none⟩] 0 (some 2) 0, .aggregate grouped 0,
        .scan "events"], [0, 2, 0]⟩ ∧
    -- A DISTINCT aggregate call is not decomposable by the narrow first pass.
    MultiRoot.step groupTopKey
        (⟨[.sort [⟨0, .asc, none⟩] 0 (some 2) 0,
           .aggregate { keys := [.col 0], calls := [{ fn := .sum (.col 1), distinct := true }] } 0,
           .scan "events"], [0, 2, 0]⟩ : MultiRoot) =
      ⟨[.sort [⟨0, .asc, none⟩] 0 (some 2) 0,
        .aggregate { keys := [.col 0], calls := [{ fn := .sum (.col 1), distinct := true }] } 0,
        .scan "events"], [0, 2, 0]⟩ := by decide

/-! ### The certified descending Top-N threshold skip used by a scan under a cutoff -/

private def lowSeg : Segment := Segment.ofRows [[1], [5], [10]] [0]
private def highSeg : Segment := Segment.ofRows [[20], [20]] [0]
private def nullSeg : Segment := Segment.ofRows [[.null], [.null]] [0]
private def staleSeg : Segment :=
  { rows := [[1], [25]]
    zones := [(0, { bounds := some (20, 25), hasNull := false, rowCount := 2, nullCount := 0 })] }

private def segs : List Segment := [lowSeg, highSeg, nullSeg]

theorem topnSkip :
    -- A DESC cutoff of 15 rejects the low segment (max 10 < 15) and accepts the high one.
    canSkipTopNDesc lowSeg 0 15 = true ∧
    canSkipTopNDesc highSeg 0 15 = false ∧
    -- An all-NULL segment has no row that can meet the cutoff.
    canSkipTopNDesc nullSeg 0 15 = true ∧
    -- Zone maps are absent on a freshly built segment at column 1: no skip is licensed.
    canSkipTopNAsc lowSeg 1 15 = false ∧
    -- Stale metadata is rejected by the runtime check even though the raw test skips.
    canSkipTopNAsc staleSeg 0 10 = true ∧
    canSkipTopNAscChecked staleSeg 0 10 = false ∧
    -- The checked skip agrees with exact filtering on a certified segment.
    scanSegments (.gt (.col 0) (.lit 15)) segs =
      (concatSegments segs).filter (test (.gt (.col 0) (.lit 15))) := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == output else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost <= baseline else r.cost == baseline
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources == input.validate sources &&
    r.execute data == [expected, data "events", expected] &&
    List.Forall₂ Table.Conforms (r.execute data) r.input.schemas

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

end SummonDB.Tests.Coverage.ColAggRuntimeFilter
