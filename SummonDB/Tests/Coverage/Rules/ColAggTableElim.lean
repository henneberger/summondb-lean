import SummonDB.Storage.Encoding.Shared
import SummonDB.Storage.Access
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Rules.Aggregate.Stack
import SummonDB.Verification.Coverage

/-!
## `col.agg-table-elim` — aggregate-key table pre-aggregation & agg elimination

-- GAP: this repository has no columnar "Aggregate-Key" table model and no production rewrite
-- rule registered under the id `col.agg-table-elim` (checked: `standardRegistry` contains no
-- such id). The closest *real* production machinery is the certified aggregate/merge path
-- used by the columnar execution backend:
--
--   * `SummonDB.Storage.dictGroup` — grouping over a dictionary-encoded key column with a
--     count call (`byCode true`): the storage side emits exactly one merged row per key,
--     which is the "pre-aggregation turn-on" premise;
--   * `SummonDB.Execution.runBatch` — the `Node.aggregate` branch that consults
--     `countFromIndex`/`dictGroup` before the generic aggregate executor;
--   * `SummonDB.AggState` — the algebraic partial-aggregate state
--     (`init`/`merge`/`combinePartitions`/`finish`) modelling storage merge semantics;
--   * `SummonDB.DAG.mergeStackedRule` (`agg.merge-stacked`) — the registered rule that removes
--     a *redundant stacked* aggregate over an already-aggregated input, which is the
--     "redundant agg elimination" half of the topic.
--
-- Rather than fabricate a rule, this file pins the executable contract of those real
-- primitives: the storage-side grouping *is* the SQL `Grouping.run` result (so eliminating the
-- SQL aggregate is sound), `AggState.merge` over pre-aggregated key groups is exact, and the
-- plan composes through `Optimizer.optimize` / `execute_typed`.
-/

namespace SummonDB.Tests.Coverage.ColAggTableElim
open DAG Storage Verification

/-! ### Fixtures: an aggregate-key table with a NULL key and duplicate keys -/

/-- The aggregate-key table encoded with an injective dictionary over the key column. -/
private def keyColumn : DictColumn :=
  ⟨⟨[.num 2, .num 1]⟩, [some 1, some 0, some 1, none, some 0]⟩

private def valid : keyColumn.ValidCodes := (DictColumn.checkCodes_iff _).mp (by decide +kernel)

private def keyInjective : keyColumn.codec.Injective := ⟨by decide +kernel, by decide +kernel⟩

/-- The *unmerged* storage rows decoded from the dictionary column. -/
private def decoded : Table := unaryRows keyColumn.decodeAll

/-- The SQL `GROUP BY` over the unmerged storage rows. -/
private def sqlGrouping : Grouping := byCode true

/-- Storage-level pre-aggregation: one merged row per key (`col.agg-table-elim` premise). -/
private def preAggregated : Table := keyColumn.groupCodes true

private def encoded : (t : Table) → Option (FilterAccess t) := fun t =>
  if h : decoded = t then some (.dictionary keyColumn valid h) else none

/-- Storage `dictGroup` on the encoded key column produces exactly the SQL `GROUP BY`
    result — this is the "pre-aggregation turn-on" contract. -/
theorem dictGroup_eq_sql :
    (dictGroup encoded sqlGrouping decoded).map (fun p => p.val) = some preAggregated ∧
    preAggregated = sqlGrouping.run decoded := by
  have hcov := keyColumn.groups_correct valid keyInjective true
  have hg : dictGroup encoded sqlGrouping decoded = some ⟨preAggregated, by
      exact hcov⟩ := by
    simp [dictGroup, sqlGrouping, byCode, encoded, keyInjective, valid, preAggregated]
    exact keyInjective
  exact ⟨by rw [hg]; rfl, hcov⟩

/-- The explicit pre-aggregated table: one row per distinct key in encounter order, counting
    duplicates and placing the NULL key in its own group (no production helper used). -/
private def expectedPreAggregated : Table :=
  [[.num 1, .num 2], [.num 2, .num 2], [.null, .num 1]]

theorem preAggregated_table : preAggregated = expectedPreAggregated := by decide +kernel

/-- Pre-aggregation *reduces* the number of emitted rows: the scan emits one row per key
    instead of one row per stored row, which is the whole point of `col.agg-table-elim`. -/
theorem preAggregation_shrinks :
    preAggregated.length < decoded.length ∧ decoded.length = 5 ∧ preAggregated.length = 3 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  rw [preAggregated_table]
  decide +kernel

/-- Eliminating the SQL `GROUP BY` is sound: the storage scan already yields the grouped rows. -/
theorem elim_matches_sql : sqlGrouping.run decoded = preAggregated := (dictGroup_eq_sql.2).symm

/-! ### Redundant SQL aggregation elimination: partial state over merged rows is exact -/

/-- Key groups of the *unmerged* rows, one group per distinct key (NULL is its own group). -/
private def countGroups : List Table := [[[.num 1], [.num 1]], [[.num 2], [.num 2]], [[.null]]]

/-- `AggState` combine over per-key partial states equals the aggregate over all rows:
    storage merge semantics accumulate exactly like a SQL aggregate. -/
theorem merged_state_exact_count :
    AggState.finish .count (AggState.combinePartitions .count countGroups) =
      some (decoded.length : ℚ) := by
  rw [AggState.multiPartition_sound]
  decide +kernel

/-! ### Redundant aggregation elimination through the registered `agg.merge-stacked` rule -/

/-- A stacked global `SUM`/`MIN`/`MAX`/`AVG` over an already-aggregated input is redundant:
    the registered `agg.merge-stacked` rule bypasses the outer aggregate. -/
private def stacked : Graph :=
  [.aggregate (globalGroup [.sum (.col 0)]) 0, .scan "daily_sales"]

#guard "agg.merge-stacked" ∈ standardRegistry.rules.map (·.id)

theorem mergeStacked_fires :
    mergeStackedRule.apply stacked (.aggregate (globalGroup [.max (.col 0)]) 0) = .bypass 0 :=
  rfl

/-! ### The same contract through the real optimizer and execution backend -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def plan : MultiRoot :=
  ⟨[.aggregate sqlGrouping 0, .scan "daily_sales"], [0, 1, 0]⟩

private def data : DB := fun name =>
  if name == "daily_sales" then decoded else []

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := plan, sources := fun _ => some [.number], strategy }

/-- The plan is unchanged by the optimizer for this topic (no rule rewrites it) and the
    backend's certified dictionary grouping executes it exactly. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  return r.plan == plan &&
    r.execute data {encoded} ==
      [sqlGrouping.run decoded, decoded, sqlGrouping.run decoded] &&
    r.execute data {encoded} == plan.eval data

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- The optimizer's own version must agree with the independently written expected table. -/
private def executeTyped (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  return r.plan.validate (request strategy).sources == some [[.number, .number], [.number], [.number, .number]] &&
    r.execute data {encoded} ==
      [expectedPreAggregated, decoded, expectedPreAggregated]

#guard executeTyped .exact
#guard executeTyped (.bounded 1)
#guard executeTyped (.hep 1)

/-! ### Negative boundaries: only the key grouping is compatible with the layout -/

/-- Grouping by the value column is *not* the aggregate-key grouping. -/
private def valueGrouping : Grouping := { keys := [.col 1], calls := [{ fn := .count }] }

theorem nonKeyGrouping_is_not_key_grouping : valueGrouping ≠ sqlGrouping := by decide +kernel

/-- A grouping with no calls is not served by the dictionary grouping path (it is the plain
    distinct path `byCode false`), so elimination must not be attempted for it. -/
theorem empty_grouping_rejected :
    dictGroup encoded { calls := [] } decoded = none := by
  simp [dictGroup, byCode]

/-- Unary key column with a NULL: the dictionary `decodeAll` retains the NULL slot. -/
theorem decoded_keeps_null : decoded = [[.num 1], [.num 2], [.num 1], [.null], [.num 2]] := by
  decide +kernel

/-! ### Independent regression: explicit tables, no production helpers -/

theorem regression :
    preAggregated = [[.num 1, .num 2], [.num 2, .num 2], [.null, .num 1]] ∧
    sqlGrouping.run decoded = preAggregated ∧
    decoded = [[.num 1], [.num 2], [.num 1], [.null], [.num 2]] ∧
    AggState.finish .count (AggState.combinePartitions .count countGroups) = some 5 := by
  refine ⟨preAggregated_table, elim_matches_sql, decoded_keeps_null, ?_⟩
  decide +kernel

def evidence : Evidence :=
  ⟨"col.agg-table-elim", ``dictGroup, ``dictGroup_eq_sql, ``Optimizer.optimize, ``regression,
   "Storage dictionary pre-aggregation of an aggregate-key column matches the SQL GROUP BY and keeps per-key counts exact over NULL and duplicate keys"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColAggTableElim
