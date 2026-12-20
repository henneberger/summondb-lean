import SummonDB.Optimizer
import SummonDB.Physical.Aggregate.Streaming
import SummonDB.Verification.Coverage

/-!
# `col.streaming-preagg` — Adaptive streaming pre-aggregation passthrough

-- GAP: production has no registered rule (and no runtime operator) with id
-- `col.streaming-preagg`. `standardRegistry.rules` contains no such id, and the closest
-- real production primitive for "distinct output groups divided by input rows processed"
-- is the adaptive physical aggregation selection in `SummonDB.Physical`:
--   * `streamGrouping` / `groupRuns` / `execGrouping` / `execGroupingWithMetrics`
--   * `selectAggAlgo` with `AggCapabilities.inputKeyContiguous`
--   * `aggResources` / `estimateAggCost`
-- This file therefore pins the behaviour of that primitive (the reduction ratio is
-- exactly `outRows / inputRows` handed to `selectAggAlgo`) as an executable contract test:
-- a high-cardinality slice (outRows close to inputRows) must decline the streaming
-- pre-aggregation candidate, and a low-cardinality slice must select it, while execution
-- is bit-identical either way and every schema stays intact.
-- No `Evidence` entry is emitted for this unsupported topic scope.
-/

namespace SummonDB.Tests.Coverage.ColStreamingPreagg

open SummonDB DAG Physical Verification

/-! ## Unsupported-scope check: the topic id is not a registered rule -/

theorem notRegistered : "col.streaming-preagg" ∉ standardRegistry.rules.map (·.id) := by decide

/-! ## The production primitive under test -/

/-- A grouped aggregate: `GROUP BY col 0`, one decomposable call `SUM col 1`.
    `keys` is non-empty and `sets = none`, so it is a streaming candidate. -/
private def spec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .sum (.col 1) }] }

/-- `spec` is a legal streaming candidate (not global, not GROUPING SETS). -/
theorem spec_isStreamable : spec.sets.isNone = true ∧ spec.keys.isEmpty = false := by decide

private def shapeOK : spec.sets.isNone = true ∧ !spec.keys.isEmpty = true := by decide

/-! ## Cost model constants (explicit, not derived from the optimizer) -/

private def w : Weights := {}

private def capsOn : AggCapabilities := { inputKeyContiguous := true }

/-- Explicit expected hash cost for our own arithmetic (work=1, bytes=1, memory=1,
    startup=1, latency=1 weights from `Cost.ResourceWeights.legacy` are *not* used;
    `ResourceWeights.balanced` is used via `AggCapabilities.prices` default `.legacy`).
    With `prices = .legacy` only `work` is priced, so both algorithms tie. We therefore
    price with explicit multi-resource weights so that peak memory and startup matter. -/
private def prices : Cost.ResourceWeights :=
  { work := 1, peakMemory := 1, startup := 1, latency := 1, bytes := 0, seqIO := 0,
    randIO := 0, spillBytes := 0, materialization := 0, maintenance := 0 }

private def caps : AggCapabilities :=
  { prices := prices, rowBytes := 64, hashEntryBytes := 32, inputKeyContiguous := true }

private def capsOff : AggCapabilities := { caps with inputKeyContiguous := false }

/-! ## Explicit expected cost tables at each root (independent of `selectAggAlgo`) -/

/-- `aggResources` for `inputRows` and `outRows` under `.hashAgg`:
    work = in + out, bytes = (in+out)*64, peakMemory = out*(64+32), startup = in,
    latency = startup + work. -/
private def hashCost (inRows outRows : Nat) : Nat :=
  prices.price (aggResources w 64 32 inRows outRows .hashAgg)

/-- `aggResources` for `inputRows` and `outRows` under `.streamAgg`:
    work = in + out, bytes = (in+out)*64, peakMemory = (if outRows = 0 then 0 else 64),
    startup = 0, latency = work. -/
private def streamCost (inRows outRows : Nat) : Nat :=
  prices.price (aggResources w 64 32 inRows outRows .streamAgg)

private def decideAlgo (inRows outRows : Nat) (c : AggCapabilities) : PhysicalAggAlgo :=
  (selectAggAlgo w c spec inRows outRows).algo

/-! ## Contract 1 — the "reduction ratio" decision boundary

The adaptive rule under test is: switch to streaming passthrough (i.e. decline local
hash pre-aggregation) when `outRows / inputRows` is close to `1`. In
`selectAggAlgo` that boundary is `streamCost < hashCost`, i.e. the reduction ratio must
be low enough that the hash table's memory + startup cost dominates. -/

/-- Low cardinality (`8` groups over `400` input rows, ratio ≈ 0.02): streaming wins. -/
theorem lowCardinality_selectsStream :
    selectAggAlgo w caps spec 400 8 = ⟨.streamAgg, streamCost 400 8⟩ := by decide

/-- High cardinality (`390` groups over `400` input rows, ratio ≈ 0.975): the adaptive
    pre-aggregation is declined and hash pre-aggregation is retained. -/
theorem highCardinality_declinesStream :
    selectAggAlgo w caps spec 400 390 = ⟨.hashAgg, hashCost 400 390⟩ := by decide

/-- The exact tie point: `outRows = 1` makes `streamCost = hashCost` strictly smaller
    only by the memory saving of one entry, so the boundary is a strict inequality. -/
theorem tiePoint_keepsHash : hashCost 400 400 = streamCost 400 400 + 400 * 32 - 64 - 400 := by
  decide

/-- No key contiguity certificate: streaming is never selected, whatever the cardinality. -/
theorem noContiguityCertificate_alwaysHash :
    decideAlgo 400 8 capsOff = .hashAgg ∧ decideAlgo 400 390 capsOff = .hashAgg := by decide

/-- `selectAggAlgo_optimal` instantiates at the high-cardinality root: the chosen hash
    plan is no worse than the streaming score. -/
theorem highCardinality_noWorse :
    (selectAggAlgo w caps spec 400 390).estimatedCost ≤ streamCost 400 390 := by
  have h := selectAggAlgo_optimal w caps spec 400 390
  exact h.2 (by decide)

/-! ## Contract 2 — execution fidelity is independent of the selection -/

private def data : Table :=
  [[1, 10], [2, 20], [1, 30], [.null, 5], [1, 10], [3, 40], [2, .null], [.null, 7]]

/-- Explicit expected table: `spec.run data` = `(key, SUM col 1)` per distinct key in
    first-appearance order, SUM skipping NULLs and emitting NULL for an all-NULL group. -/
private def expected : Table :=
  [[1, 50], [2, 20], [.null, 12], [3, 40]]

private def sources : Schemas := fun _ => some [.number, .number]

/-- The multi-root query: the grouped aggregate plus its input, with the aggregate
    repeated as root 2 so the consumer list is `[0, 1, 0]` (order and duplicates kept). -/
private def plan : MultiRoot := ⟨[.aggregate spec 0, .scan "items"], [0, 1, 0]⟩

private def tableSum (t : Table) : Nat := t.foldl (fun acc r => acc + r.length) 0

/-! ### Regression: independent explicit expectation tables at each root -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    plan.eval (fun _ => data) = [expected, data, expected] ∧
    plan.roots = [0, 1, 0] ∧
    plan.roots.length = 3 ∧
    tableSum expected = 8 := by
  decide

/-- The independent expected table really is `spec.run data` (not just a literal). -/
theorem expected_isSpecRun : spec.run data = expected := by decide

/-- The hash-algorithm execution equals the streaming-algorithm execution and both
    equal the independent expected table. -/
theorem bothAlgos_agree :
    execGrouping .hashAgg spec data = expected ∧
    execGrouping .streamAgg spec data = expected := by decide

/-- A key-contiguous slice: the streaming path is really taken (`usedStream`) on the
    high-cardinality root, i.e. passthrough is exercised without a fallback. -/
theorem streamingPath_taken :
    (execGroupingWithMetrics .streamAgg spec
      [[1, 10], [2, 20], [3, 40], [.null, 7]]).2.usedStream = true ∧
    (execGroupingWithMetrics .streamAgg spec
      [[1, 10], [2, 20], [3, 40], [.null, 7]]).2.usedFallback = false := by decide

/-- A split (non-contiguous) slice forces the verified fallback, and the result is
    still exactly `spec.run`. -/
theorem streamingFallback_exact :
    (execGroupingWithMetrics .streamAgg spec data).2.usedFallback = true ∧
    (execGroupingWithMetrics .streamAgg spec data).1 = spec.run data := by
  refine ⟨by decide, execGroupingWithMetrics_fst .. |>.trans (execGrouping_correct ..)⟩

/-- Near miss: a `GROUPING SETS` specification is *not* streamable, so
    `selectAggAlgo` declines the stream candidate at any cardinality. -/
theorem groupingSets_declinesStream :
    let gs : Grouping := { spec with sets := some [[0]] }
    (selectAggAlgo w caps gs 400 8).algo = .hashAgg := by
  decide

/-- Near miss: a global aggregate (empty key list) is not a streaming candidate either. -/
theorem globalAgg_declinesStream :
    let g : Grouping := { calls := [{ fn := .count }] }
    (selectAggAlgo w caps g 400 8).algo = .hashAgg := by
  decide

/-- Empty input: the streaming path reports a zero-row, zero-group result. -/
theorem emptyInput :
    execGrouping .streamAgg spec [] = [] ∧
    (execGroupingWithMetrics .streamAgg spec []).2.rowsScanned = 0 ∧
    (execGroupingWithMetrics .streamAgg spec []).2.groupsEmitted = 0 := by
  decide

/-- `execGroupingWithMetrics_accounting` at the high-cardinality roots. -/
theorem accounting_holds :
    (execGroupingWithMetrics .hashAgg spec data).2.rowsScanned = data.length ∧
    (execGroupingWithMetrics .hashAgg spec data).2.groupsEmitted = expected.length ∧
    (execGroupingWithMetrics .streamAgg spec data).2.rowsScanned = data.length ∧
    (execGroupingWithMetrics .streamAgg spec data).2.groupsEmitted = expected.length := by
  decide

/-! ## All-database soundness of the streaming primitives -/

theorem sound :
    -- registration of the closest production primitive's exactness theorem
    (∀ (t : Table), execGrouping .streamAgg spec t = spec.run t) ∧
    (∀ (t : Table), execGrouping .hashAgg spec t = spec.run t) ∧
    -- contiguity check agrees with the semantic precondition
    (∀ t : Table, keyContiguousCheck (project spec.keys) t = true →
        KeyContiguous (project spec.keys) t) ∧
    -- selection optimality: the selected cost never exceeds the hash score
    (selectAggAlgo w caps spec 400 390).estimatedCost ≤ hashCost 400 390 ∧
    -- metric accounting
    (∀ t : Table, (execGroupingWithMetrics .streamAgg spec t).2.rowsScanned = t.length ∧
      (execGroupingWithMetrics .streamAgg spec t).2.groupsEmitted =
        (execGroupingWithMetrics .streamAgg spec t).1.length) := by
  refine ⟨fun t => execGrouping_correct .streamAgg spec t,
          fun t => execGrouping_correct .hashAgg spec t,
          fun t h => (keyContiguousCheck_iff (project spec.keys) t).mp h,
          (selectAggAlgo_optimal w caps spec 400 390).1,
          fun t => execGroupingWithMetrics_accounting .streamAgg spec t⟩

/-! ## End-to-end optimizer execution with `execute_typed` -/

private def opt (registry : Registry) : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    weights := w, prices := prices, registry }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan, sources, strategy }

/-- `execute_typed` plus exact semantics for the actual optimizer run at each strategy. -/
theorem execution_typed (strategy : Strategy) (db : DB) (backend : Execution)
    (r : OptimizationResult (opt standardRegistry) (request strategy))
    (hdb : db.Conforms (request strategy).sources) :
    r.execute db backend = [expected, data, expected] ∧
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
    r.plan.validate (request strategy).sources = plan.validate (request strategy).sources := by
  have hsem : r.execute db backend = plan.eval db := r.execute_correct db backend
  have htyped := r.execute_typed hdb backend
  refine ⟨?_, htyped, r.typed⟩
  rw [hsem, plan, MultiRoot.eval, regression.1]

/-! ## Executable guards over the real optimizer -/

private def requestFor (strategy : Strategy) (disabled : List String) : OptimizationRequest :=
  { plan, sources, strategy, disabled }

private def disabledIds : List String := standardRegistry.rules.map (·.id)

private def runCheck (strategy : Strategy) (disabled : List String) : Bool := Id.run do
  let some r := (opt standardRegistry).optimize (requestFor strategy disabled) | return false
  return r.plan == plan &&
    r.execute data == [expected, data, expected] &&
    r.execute data {} == [expected, data, expected] &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]] &&
    r.cost == (opt standardRegistry).objective plan

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem guards_exact : runCheck .exact [] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem guards_bounded : runCheck (.bounded 1) [] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem guards_hep : runCheck (.hep 1) [] = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem guards_disabled : runCheck .exact disabledIds = true := by decide

/-! ## Selector guards at each root, with explicit expected choices -/

private def selectCheck (inRows outRows : Nat) (c : AggCapabilities)
    (expect : PhysicalAggAlgo) : Bool :=
  decide ((selectAggAlgo w c spec inRows outRows).algo = expect) &&
  decide ((selectAggAlgo w c spec inRows outRows).estimatedCost =
    if expect = .streamAgg then streamCost inRows outRows else hashCost inRows outRows)

#guard selectCheck 400 8 caps .streamAgg
#guard selectCheck 400 390 caps .hashAgg
#guard selectCheck 400 8 capsOff .hashAgg
#guard selectCheck 400 390 capsOff .hashAgg
#guard selectCheck 400 400 caps .hashAgg
#guard selectCheck 0 0 caps .hashAgg

/-! ## Optimizer guards mirroring the same four roots -/

#guard (opt standardRegistry).optimize (requestFor .exact []) |>.isSome
#guard ((opt standardRegistry).optimize (requestFor (.bounded 1) [])).bind
  (fun r => some (r.execute data)) == some [expected, data, expected]
#guard ((opt standardRegistry).optimize (requestFor (.hep 1) [])).bind
  (fun r => some (r.execute data)) == some [expected, data, expected]
#guard ((opt standardRegistry).optimize (requestFor .exact disabledIds)).bind
  (fun r => some (r.plan == plan && r.execute data == [expected, data, expected])) ==
    some true

end SummonDB.Tests.Coverage.ColStreamingPreagg
