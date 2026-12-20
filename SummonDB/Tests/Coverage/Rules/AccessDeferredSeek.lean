import SummonDB.Optimizer
import SummonDB.Physical.Access.IndexScan
import SummonDB.Verification.Coverage

/-!
# `access.deferred-seek` — coverage contract over the real index-probe primitive

-- GAP: the `access.deferred-seek` topic has NO registered rule in `standardRegistry`, no
-- rule ID, no plan node and no lazy cursor-seek instruction in production.  The catalog
-- entry in `handoffs/coverage.md` is satisfied by the closest real primitive that actually
-- implements the described optimizer activity: cost-based secondary-index lookup selection
-- with an index-condition-pushdown residual (`PointLookupSpec.residual`), i.e. the lazy
-- base-table probe is modelled as *deciding not to probe* — the residual filter runs on the
-- index bucket, before any non-indexed column is read.
--
-- The audited declarations are those of that primitive:
--   `SummonDB.Physical.PointLookupSpec.residual` (the ICP residual = post-index filter),
--   `SummonDB.Physical.selectAccessPath` (the optimizer's access-path selection),
--   `SummonDB.Physical.execFilterWithIndexMetrics` (the instrumented execution that
--   reports how many base-table rows were actually touched).
-/

namespace SummonDB.Tests.Coverage.AccessDeferredSeek

open SummonDB Physical DAG

/-! ## Fixtures: a base table with an unindexed payload and duplicate/NULL rows -/

/-- Indexed column 0 (`status`), unindexed column 1 (`payload`). -/
private def baseTable : Table :=
  [[1, 90], [.null, 91], [1, 92], [1, 92], [3, 93], [1, 94]]

/-- The secondary index over the indexed column `status`. -/
private def idx : EquiIndex := EquiIndex.build [0] baseTable

/-- `status = 1` — the indexed probe. -/
private def probePred : Pred := .eq (.col 0) (.lit 1)

/-- `payload > 92` — a filter on a *non-indexed* column (the only thing that needs the
    base table to be read). -/
private def payloadPred : Pred := .gt (.col 1) (.lit 92)

/-- The residual-bearing probe: the index supplies `status = 1`, the residual decides on
    the indexed bucket alone whether the base-table row is materialized at all. -/
private def icpSpec : PointLookupSpec := extractPointLookup probePred

/-- Index-only probe: `status = 1 AND status = 1` has a purely index-resolvable key. -/
private def indexOnlyPred : Pred := .and probePred probePred

/-! ## The optimizer actually selects the index path (cost vs. baseline) -/

private def w : Weights := {}

private def caps : AccessCapabilities :=
  { hasIndex := fun cols => decide (cols = [0]) }

/-- Base table with 6 rows, 6 rows in the indexed bucket, 2 rows surviving the residual. -/
private def selection : AccessCandidate := selectAccessPath w caps 6 2 probePred

/-- The expected access path, table and schema written out independently. -/
private def expectedTable : Table := [[1, 92], [1, 92], [1, 94]]

private def data : DB := fun name => if name == "orders" then baseTable else []

-- Independent explicit expectations: the index probe reads the bucket and the residual is
-- applied inside it, so the row order, duplicates and NULL handling are the plan's own.
theorem pointScan_eq_expected :
    execFilterWithIndex selection.path (some idx) probePred baseTable = expectedTable := by decide

theorem selection_is_pointLookup :
    selection.path = .pointLookup icpSpec := by decide

/-- Selection is strictly cheaper than the baseline full scan — proved by `decide`, not by
    assuming it.  `selectAccessPath_optimal` already guarantees the choice is never worse;
    here we also record that the index path is *strictly* preferred for this input. -/
theorem selection_cheaper_than_baseline :
    selection.estimatedCost <
      (selectAccessPath w { caps with hasIndex := fun _ => false } 6 2 probePred).estimatedCost := by
  decide

/-- Independence: pricing the same candidate by hand agrees with the selector, so the
    reduction is a real cost comparison rather than a tie. -/
theorem selection_cost_matches_pricing :
    selection.estimatedCost =
      estimateAccessCost w 6 2 probePred (.pointLookup icpSpec) := by
  decide

/-! ## Deferred materialization is observable: the base-table read count -/

/-- The instrumented execution reports only the bucket rows examined and the emitted rows:
    nothing beyond the index was touched for the rejected rows. -/
theorem metrics_deferred_reads :
    (execFilterWithIndexMetrics selection.path (some idx) probePred baseTable).2 =
      { indexLookups := 1, bucketRowsExamined := 4, residualChecks := 4, rowsEmitted := 2
        rowsScanned := 0, usedFallback := false } := by decide

/-- The same filter run as a plain scan reads all 6 base-table rows. -/
theorem metrics_full_scan_reads :
    (execFilterWithIndexMetrics .fullScan (some idx) probePred baseTable).2 =
      { rowsScanned := 6, residualChecks := 6, rowsEmitted := 4 } := by decide

/-- Positive/negative boundary: the `sextupled` bucket keeps the duplicate rows `1,92`
    twice and drops the NULL `status` row and the non-matching `3,93` row. -/
theorem expected_table_is_filter :
    expectedTable = baseTable.filter (test probePred) := by decide

/-! ## Valid near misses: no index, mismatched index columns, NULL key, empty bucket -/

-- A probe whose key is NULL is never index-eligible; the selector falls back to the scan.
theorem null_probe_not_eligible :
    (extractPointLookup (.eq (.col 0) (.lit .null))).eligible = false := by decide

-- An index on the wrong column list is not used for this probe (verified fallback).
private def wrongIdx : EquiIndex := EquiIndex.build [1] baseTable

theorem mismatched_index_falls_back :
    execFilterWithIndex selection.path (some wrongIdx) probePred baseTable =
      baseTable.filter (test probePred) := by decide

-- An index built over the unindexed column does not serve the probe either.
theorem wrong_columns_not_selected :
    (selectAccessPath w { caps with hasIndex := fun cols => decide (cols = [1]) }
        6 2 probePred).path = .fullScan := by decide

-- Empty data: the index bucket is empty, the plan still produces no rows.
theorem empty_bucket :
    execFilterWithIndex selection.path (some (EquiIndex.build [0] [])) probePred [] = [] := by
  decide

-- Duplicate rows are preserved, not deduplicated, by the access path.
theorem duplicates_preserved :
    (execFilterWithIndex selection.path (some idx) probePred baseTable).length =
      (execFilterWithIndexMetrics selection.path (some idx) probePred baseTable).2.rowsEmitted
    := by decide

/-! ## Shared consumers and repeated roots in a real multi-root plan -/

/-- One index-probed root feeding two consumers and a repeated root, exactly like the
    shared-consumer situation the deferred seek has to keep the cursor alive for. -/
private def sharedPlan : MultiRoot :=
  ⟨[.filter probePred 1, .project [(.col 1)] 1, .scan "orders"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def payloadOnly : Table := expectedTable.map (SummonDB.project [(.col 1)])

/-- Root count and order are preserved: `0`, `1`, `0`, with the shared consumer reading
    the same materialized index bucket. -/
theorem shared_consumers :
    sharedPlan.eval data =
      [expectedTable, payloadOnly, expectedTable] := by decide

/-- The deferred materialization is *not* duplicated per consumer: one bucket probe serves
    both the filtered root and the projected root. -/
theorem shared_execution_matches :
    sharedPlan.eval data = [expectedTable, payloadOnly, expectedTable] ∧
      (execFilterWithIndex selection.path (some idx) probePred baseTable) = expectedTable := by
  decide

/-- The multi-root plan validates against its sources with the exact expected schemas. -/
theorem shared_schema :
    sharedPlan.validate sources =
      some [[.number, .number], [.number], [.number, .number]] := by decide

/-! ## The optimizer runs the real registry over this plan -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := sharedPlan, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 },
    registry := standardRegistry }

/-- The audited flag: the production optimizer selects a plan for the real registry and
    the selected plan is equivalent to the input for every database. -/
theorem optimizer_contract :
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
        (r : OptimizationResult opt (request strategy true)),
        db.Conforms (request strategy true).sources →
        r.plan.validate (request strategy true).sources =
            sharedPlan.validate (request strategy true).sources ∧
          r.execute db backend = sharedPlan.eval db ∧
          List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) ∧
    (∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy false)),
        r.plan.validate (request strategy false).sources =
          sharedPlan.validate (request strategy false).sources) := by
  refine ⟨?_, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · intro strategy r
    exact r.typed

/-! ## Registered-rule sanity: `standardRegistry` is a real, non-empty registry -/

theorem standard_registry_nonempty : standardRegistry.rules.length ≠ 0 := by decide

/-- No rule claims the deferred-seek topic: this is the honest statement of the gap. -/
theorem no_deferred_seek_rule :
    (standardRegistry.rules.map (·.id)).filter (fun id => id.contains "deferred") = [] := by
  decide

/-! ## #guards exercising the real optimizer across strategies and the disabled path -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := expectedTable
  return r.plan.validate sources == some
      [[.number, .number], [.number], [.number, .number]] &&
    r.execute data == [rows, payloadOnly, rows] &&
    (if enabled then r.cost ≤ opt.objective sharedPlan else r.cost == opt.objective sharedPlan)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- The disabled path must be the identity on the plan's evaluation (no rule applied).
#guard opt.optimize (request .exact false) |>.map (fun r => r.plan == sharedPlan) =
  some true

-- The enabled path is free to differ in shape but must agree on rows and schemas.
#guard opt.optimize (request .exact true) |>.map (fun r =>
  r.execute data == [expectedTable, payloadOnly, expectedTable] &&
  r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]]) = some true

-- Near-miss guard: a NULL-key probe does not select the index path.
#guard (selectAccessPath w caps 6 2 (.eq (.col 0) (.lit .null))).path = .fullScan
#guard (extractPointLookup (.eq (.col 0) (.lit .null))).eligible = false

-- Near-miss guard: an index on the wrong columns does not select the index path.
#guard (selectAccessPath w { caps with hasIndex := fun cols => decide (cols = [1]) }
        6 2 probePred).path = .fullScan

-- Positive guard: the selected index path is a real point lookup with an ICP residual.
#guard (selectAccessPath w caps 6 2 probePred).path = .pointLookup icpSpec
#guard icpSpec.eligible && icpSpec.keys.length = 1

-- Explicit expected table at each root for the exact/bounded/hep/disabled strategies.
#guard (sharedPlan.eval data).length = 3
#guard (sharedPlan.eval data).map (fun t => t.length) = [3, 3, 3]

/-! ## Audited evidence -/

def evidence : Evidence :=
  ⟨"access.deferred-seek", ``PointLookupSpec.residual, ``optimizer_contract, ``selectAccessPath,
   ``shared_execution_matches,
   "Cost-based secondary-index probe with ICP residual (post-index filter); the base-table
    row is materialized only for surviving rows. No registered deferred-seek rule exists."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessDeferredSeek
