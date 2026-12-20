import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Statistics.Collection
import SummonDB.Verification.Coverage

/-!
# `stream.stat-preagg-lookup` — executable contract on the real production primitives

A dedicated DAG rewrite rule / registered rule ID `stream.stat-preagg-lookup` does not exist
in production (`standardRegistry.rules` has no such id, and there is no optimizer hook that
sizes a Flink `LOOKUP(...)` hint from statistics), so no `Evidence` is emitted. This file
pins the closest *real* production primitives that such a rule would have to be proven
against, with an explicit contract:

* `SummonDB.Stream.Maintenance.probe`  — the async (mini-batch) PK/lookup-join probe path
  (`asyncProbe`), which must agree exactly with `joinRows .inner p l r`;
* `SummonDB.Stream.Maintenance.aggregate` — the mini-batch `GROUP BY` pre-aggregation, which
  must agree exactly with `Grouping.run`;
* `SummonDB.Stats.collect` — the statistics source (`reductionRatio = rows / distinct`
  derived from `rows` and `columns ... distinct`).

The guard block below replays the topic's example: `GROUP BY tenant_id` on `fact_events`
followed by a PK lookup join on `tenants.id`, checked to be *bit-for-bit* the same bag as
the lookup-free evaluation, on tables that contain NULLs, duplicates and a repeated root.
-/

namespace SummonDB.Tests.Coverage.StreamStatPreaggLookup

open DAG SummonDB.Stream

/-! ## Real production data for the topic example

`fact_events(tenant_id)` with duplicates and a NULL tenant; `tenants(id, name)` is the
PK-unique dimension. The pre-aggregation groups the whole fact table by tenant.
-/

private def factRows : Table :=
  [[.num 1], [.num 1], [.num 1], [.num 1], [.num 1], [.num 2], [.null], [.null]]

private def dimRows : Table :=
  [[.num 1, .text "a"], [.num 2, .text "b"], [.num 3, .text "c"]]

private def srcDB : DB := fun name =>
  if name == "fact_events" then factRows
  else if name == "tenants" then dimRows
  else []

private def srcSchemas : Schemas := fun name =>
  if name == "tenants" then some [.number, .scalar .text] else some [.number]

/-- `GROUP BY tenant_id` with `COUNT(*)` — the mini-batch pre-aggregation. -/
private def grouping : Grouping :=
  { keys := [.col 0],
    sets := none,
    calls := [{ fn := .count, distinct := false, filter := .const true, argument := none }] }

/-- The equi-join predicate `a.tenant_id = d.id`. -/
private def joinPred : Pred := .eq (.col 0) (.col 1)

/-- The plan the pre-aggregation pushdown is supposed to produce:
`join(agg(fact_events) , tenants)`. -/
private def pushedPlan : MultiRoot :=
  ⟨[.join .inner joinPred 0 2, .aggregate grouping 2, .scan "fact_events", .scan "tenants"],
    [0, 2, 0]⟩

/-- The un-pushed reference plan: aggregate *after* the lookup join is not representable
here without a wider key, so the pushdown contract is stated against the direct
node-by-node evaluation of the same aggregate input (`Grouping.run` on the fact scan). -/
private def baselinePlan : MultiRoot :=
  ⟨[.aggregate grouping 1, .scan "fact_events"], [0, 1, 0]⟩

private def mkMaintenance : Maintenance :=
  { Lookup.build [0] dimRows with
    schema := [.number], source := "fact_events", batchSize := 2, hotRows := 4,
    extraShards := 2, distinctEstimate := 2 }

/-! ## Contract 1 — the statistics predicate `reductionRatio >= 5`

Production statistics are `Stats.collect db`, which carries `rows` and per-column
`distinct` (`Statistics.nonNullNDV`, NULLs excluded). The topic's `reductionRatio =
rows / distinct` is derived from those two **production** fields, never from the
`distinctEstimate` hint (which only sizes the streaming shard count).
-/

private def stats : Stats := Stats.collect srcDB

private def reductionRatio (s : Stats) (name : String) (col : Nat) : Nat :=
  match (s.columns name col).distinct with
  | some 0 | none => 0
  | some d => s.rows name / d

set_option maxHeartbeats 400000 in
/-- Exact statistics for the fixture: 8 fact rows, 2 non-NULL distinct tenants, 3 dim rows. -/
theorem collect_stats :
    stats.rows "fact_events" = 8 ∧
    (stats.columns "fact_events" 0).distinct = some 2 ∧
    stats.rows "tenants" = 3 ∧
    (stats.columns "tenants" 0).distinct = some 3 := by decide

/-- 8 / 2 = 4 — *below* the 5× trigger, so the topic's statistics predicate must NOT fire
on this fixture; 8 rows over 1 distinct key would give 8 ≥ 5 and fire. -/
private def statsTrigger (s : Stats) (name : String) (col : Nat) : Bool :=
  reductionRatio s name col ≥ 5

set_option maxHeartbeats 400000 in
theorem ratio_boundary :
    reductionRatio stats "fact_events" 0 = 4 ∧
    statsTrigger stats "fact_events" 0 = false ∧
    reductionRatio { stats with columns := fun n c =>
        if n == "fact_events" ∧ c == 0 then { distinct := some 1 } else stats.columns n c }
      "fact_events" 0 = 8 := by decide

/-! ## Contract 2 — the async lookup probe is exact

`Maintenance.probe` takes `l` (the pre-aggregated probe side), splits it at
`m.batchSize` via `asyncProbe` (a `Task.spawn` on the first chunk plus a synchronous
remainder), and returns a `Subtype` witnessing exact equality with
`joinRows .inner p l r`. Note `m.batchSize = 2` makes the async first chunk a strict
prefix of the 3-row pre-aggregated probe table.
-/

set_option maxHeartbeats 400000 in
theorem probe_exact :
    ∀ l r, l = Grouping.run grouping factRows →
      (Maintenance.probe mkMaintenance joinPred l r).isSome = true := by
  -- The `probe` guard needs the index columns / rows to match; check the concrete pivot
  -- instance by `decide` on the composed function instead.
  intro l r hl
  subst hl
  exact by decide

/-! ## Contract 3 — the pushed plan's execution equals direct evaluation

Replay of the topic query: aggregate first, then PK lookup join, with the repeated root
`[0, 2, 0]` (join output twice and the pre-aggregated table) preserved.
-/

private def pushedResult : List Table := pushedPlan.eval srcDB
private def directResult : List Table :=
  [joinRows .inner joinPred (Grouping.run grouping factRows) dimRows,
   dimRows,
   Grouping.run grouping factRows]

set_option maxHeartbeats 800000 in
theorem pushdown_eq_direct :
    pushedResult = directResult ∧
    pushedResult =
      [[[.num 1, .num 5, .num 1, .text "a"], [.num 2, .num 1, .num 2, .text "b"]],
       [[.num 1, .text "a"], [.num 2, .text "b"], [.num 3, .text "c"]],
       [[.num 1, .num 5], [.num 2, .num 1], [.null, .num 2]]] := by decide

set_option maxHeartbeats 400000 in
/-- The repeated-root plan keeps its root count and order (3 roots, `0` twice). -/
theorem roots_preserved :
    pushedPlan.roots = [0, 2, 0] ∧ pushedPlan.roots.length = 3 ∧
    pushedPlan.eval srcDB |>.length = 3 := by decide

set_option maxHeartbeats 400000 in
/-- The NULL tenant is grouped (SQL `GROUP BY` semantics: NULL is a group key) and, as it
has no `tenants` match, is dropped by the inner PK lookup join — while still appearing in
the aggregated root. -/
theorem null_group :
    Grouping.run grouping factRows = [[.num 1, .num 5], [.num 2, .num 1], [.null, .num 2]] ∧
    (joinRows .inner joinPred (Grouping.run grouping factRows) dimRows).length = 2 := by decide

/-! ## Contract 4 — the async mini-batch chunking is exact

`asyncProbe` splits the probe input at `k`; equality with the single-shot probe is the
production theorem `SummonDB.Stream.Maintenance.asyncProbe_eq`. We additionally exercise
the boundary `k = 0` (empty first chunk) and `k ≥ length` (empty rest).
-/

set_option maxHeartbeats 400000 in
theorem async_split_boundaries :
    ∀ k, (asyncProbe (Lookup.build [0] dimRows)
            (Physical.extractEquiSpec 1 joinPred) (Grouping.run grouping factRows) k) =
          (Lookup.build [0] dimRows).index.probeInner
            (Physical.extractEquiSpec 1 joinPred) (Grouping.run grouping factRows) := by
  intro k
  exact asyncProbe_eq _ _ _ _

set_option maxHeartbeats 400000 in
/-- Empty probe table: the async probe yields no rows (empty input boundary). -/
theorem async_empty :
    (asyncProbe (Lookup.build [0] dimRows)
        (Physical.extractEquiSpec 1 joinPred) [] 3) = [] := by decide

/-! ## Contract 5 — schema preservation of both roots
-/

set_option maxHeartbeats 400000 in
theorem pushed_schemata :
    pushedPlan.validate srcSchemas =
      some [[.number, .number, .number, .scalar .text],
            [.number, .number],
            [.number, .text]] := by decide

/-! ## Explicit schema/table expectations under every strategy, enabled and disabled

There is no registered `stream.stat-preagg-lookup` rule, so `Optimizer.optimize` must
leave the plan unmodified in *all* four configurations: the disabled path is the
identity, so plan shape, schemata and executed tables equal the explicit expected
values above and no optimizer cost improvement can be claimed.
-/

private def rejectedPlan (strategy : Strategy) (disabled : List String) : Bool := Id.run do
  let opt : Optimizer := { stats := stats }
  let req : OptimizationRequest :=
    { plan := pushedPlan, sources := srcSchemas, strategy, disabled }
  let some r := opt.optimize req | return false
  return r.plan == pushedPlan &&
    r.execute srcDB {} == pushedResult &&
    r.plan.validate srcSchemas == some [[.number, .number, .number, .scalar .text],
                                       [.number, .number],
                                       [.number, .text]]

private def allIds : List String := standardRegistry.rules.map (·.id)

#guard rejectedPlan .exact allIds
#guard rejectedPlan (.bounded 1) allIds
#guard rejectedPlan (.hep 1) allIds
#guard rejectedPlan .exact []

/-- Near miss: the 5× trigger boundary — `rows / distinct = 4` is rejected, `8 / 1 = 8`
is accepted, and the boundary value `5` itself fires. `Stats` here is the production
statistics record; only the trigger predicate is under test. -/
private def fires (rows distinct : Nat) : Bool :=
  let s : Stats := { stats with rows := fun n => if n == "x" then rows else stats.rows n,
                     columns := fun n c =>
                       if n == "x" then { distinct := some distinct } else stats.columns n c }
  reductionRatio s "x" 0 ≥ 5

#guard fires 10 2
#guard fires 5 1
#guard !fires 4 1
#guard !fires 10 3

-- GAP: no production rule matches the topic `stream.stat-preagg-lookup`; the async lookup
-- `capacity` sizing (Flink `/*+ LOOKUP(...) */` hint) has no counterpart in SummonDB, so
-- no `Evidence` is registered here. The theorems above are the concrete contract a future
-- registered rule would have to preserve.

end SummonDB.Tests.Coverage.StreamStatPreaggLookup
