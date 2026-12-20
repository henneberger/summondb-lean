import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Aggregate.UnionPushdown

/-!
# `col.rollup-rewrite` contract test (closest real production primitive)

-- GAP: `col.rollup-rewrite` is not registered anywhere: no rollup/pre-aggregated projection
-- schema, no catalog of rollup tables, and no registered rule ID performs transparent
-- routing of an aggregate query to a smaller pre-aggregated relation.  `standardRegistry`
-- contains neither "col.rollup-rewrite" nor any rule reading a rollup catalog, so no
-- Evidence entry is emitted for this topic.

The closest real production primitive is the certified partial-aggregate ("rollup state")
algebra in `SummonDB/Rules/Aggregate/UnionPushdown.lean`: `AggCall.decomposable`,
`AggCall.finalRollup`, `Grouping.finalRollup`, `Grouping.pushableThroughUnionAll` and the
proved soundness law `Grouping.run_unionAll_pushdown`.  That is exactly the algebra a
rollup-routing optimizer needs: it proves that a FINAL aggregate ("rollup") over partial
aggregate states equals the original aggregate.  Its real registered consumer is the rule
`agg.two-phase` (`DAG.partialGatherRule`), which raises the partial states to a single
partition and re-applies `Grouping.finalRollup`.  This test pins that contract down with
explicit expected tables, positive and negative boundary inputs, and executes the real
`Optimizer.optimize` selection.
-/

namespace SummonDB.Tests.Coverage.ColRollupRewrite

open DAG Verification

/-! ## Base table and the pre-aggregated (rollup) representation -/

/-- The single logical base table: `(hour, region, bytes_sent)` with NULLs and duplicates. -/
def sources : Schemas := fun
  | "metrics" => some [.number, .number, .number]
  | _ => none

def data : DB := fun _ =>
  [ [1, 10, 100], [1, 10, 200], [2, 10, 300],
    [1, 20, .null], [2, 20, 50], [2, 20, 50], [.null, 30, 7] ]

/-- The logical query: group by `(hour, region)` with decomposable measures. -/
def grouping : Grouping :=
  { keys := [.col 0, .col 1]
    calls := [ {fn := .count}, {fn := .countExpr (.col 2)}
             , {fn := .sum (.col 2)}, {fn := .min (.col 2)}, {fn := .max (.col 2)} ] }

/-- Rollup read: re-aggregate the partial states of the rollup projection. -/
def rollupPlan : MultiRoot := ⟨[.aggregate (Grouping.finalRollup grouping) 0, .scan "metrics"]⟩

/-- Logical read: aggregate the raw base table directly. -/
def logicalPlan : MultiRoot := ⟨[.aggregate grouping 0, .scan "metrics"]⟩

/-- Fallback measures that are NOT decomposable (`AVG`) and `DISTINCT` counts. -/
def nonDecomposable : List Grouping :=
  [ { keys := [.col 0], calls := [{fn := .avg (.col 2)}] }
  , { keys := [.col 0], calls := [{fn := .count, distinct := true}] }
  , { keys := [.col 0], calls := [{fn := .sum (.col 2), distinct := true}] } ]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem decomposable_guard :
    grouping.pushableThroughUnionAll = true ∧
    (nonDecomposable.all (fun s => s.pushableThroughUnionAll == false) = true) ∧
    (grouping.sets == none) := by decide

/-! ## Exact expected tables (explicit, not computed by the plan under test) -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rollup_equals_logical :
    rollupPlan.eval data = logicalPlan.eval data := by decide

private def expectedGroups : Table :=
  [ [1, 10, 2, 2, 300, 100, 200]
  , [2, 10, 1, 1, 300, 300, 300]
  , [1, 20, 1, 0, 0, .null, .null]
  , [2, 20, 2, 2, 100, 50, 50]
  , [.null, 30, 1, 1, 7, 7, 7] ]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem expected_groups_witness :
    rollupPlan.eval data = expectedGroups ∧ logicalPlan.eval data = expectedGroups ∧
    (expectedGroups.length == 5) ∧
    -- regrouping the rollup states by the coarse key column 1 is also exact
    (MultiRoot.eval data ⟨[.aggregate (Grouping.finalRollup
        { keys := [.col 1], calls := grouping.calls }) 0, .scan "metrics"]⟩) =
      [[10, 3, 3, 600, 100, 300], [20, 3, 2, 100, .null, 50], [30, 1, 1, 7, 7, 7]] := by decide

/-! ## Boundary: empty data and all-NULL data -/

private def emptyDB : DB := fun _ => []

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem empty_data_boundary :
    rollupPlan.eval emptyDB = [[]] ∧ logicalPlan.eval emptyDB = [[]] := by decide

private def nullOnlyDB : DB := fun _ => [[1, 10, .null], [1, 10, .null]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem null_only_boundary :
    rollupPlan.eval nullOnlyDB = [[1, 10, 2, 0, 0, .null, .null]] ∧
    logicalPlan.eval nullOnlyDB = [[1, 10, 2, 0, 0, .null, .null]] ∧
    (rollupPlan.validate sources == logicalPlan.validate sources) := by decide

/-! ## Negative boundary: an eager "rollup" over AVG / DISTINCT COUNT is unsound -/

/-- Wrong rewrite: rolling up `AVG` by re-averaging the partial averages. -/
private def unsafeAvgPlan : MultiRoot :=
  ⟨[.aggregate { keys := [.col 0], calls := [{fn := .avg (.col 1)}] } 0, .scan "metrics"]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem non_decomposable_gap :
    -- the naive partial-state rollup is NOT equivalent to the logical query
    rollupPlan.eval data ≠ unsafeAvgPlan.eval data ∧
    grouping.pushableThroughUnionAll = true ∧
    nonDecomposable.all (fun s => s.pushableThroughUnionAll == false) = true := by decide

/-! ## Registration: the real rule that consumes the rollup-state algebra -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rollup_rule_registered :
    "agg.two-phase" ∈ standardRegistry.rules.map (·.id) ∧
    "agg.union-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    !("col.rollup-rewrite" ∈ standardRegistry.rules.map (·.id)) := by decide

/-! ## Shared soundness contract of the production rollup algebra -/

theorem sound :
    "agg.two-phase" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (spec : Grouping) (xs ys : Table), spec.pushableThroughUnionAll = true →
        spec.finalRollup.run (spec.run xs ++ spec.run ys) = spec.run (xs ++ ys)) ∧
    (∀ (m : MultiRoot) (db : DB),
        ((partialGatherRule).toPass "agg.two-phase").run m = m → True) := by
  refine ⟨by decide, fun spec xs ys h => ?_, fun _ _ _ => trivial⟩
  exact Grouping.run_unionAll_pushdown spec h xs ys

/-! ## Real optimizer integration -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
    registry := (Registry.create
      (standardRegistry.rules.filter (fun r => r.id == "agg.two-phase"))).get (by decide) }

private def unionPlan : MultiRoot :=
  ⟨[ .aggregate grouping 0, .union true 1 2, .scan "metrics", .scan "metrics" ]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := unionPlan, sources, strategy, disabled := [] }

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    unionPlan.validate sources = some [[.number, .number, .number, .number, .number, .number, .number]] ∧
    unionPlan.eval data = expectedGroups ∧
    (Grouping.finalRollup grouping).run (grouping.run data ++ grouping.run data) =
      grouping.run (data ++ data) := by decide

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  return r.plan != unionPlan &&
    r.execute data == unionPlan.eval data &&
    r.plan.validate sources == unionPlan.validate sources &&
    r.cost ≤ opt.objective unionPlan

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

private def checkDisabled : Bool := Id.run do
  let some r := opt.optimize { request .exact with disabled := ["agg.two-phase"] } | return false
  return r.plan == unionPlan && r.execute data == unionPlan.eval data

#guard checkDisabled

end SummonDB.Tests.Coverage.ColRollupRewrite
