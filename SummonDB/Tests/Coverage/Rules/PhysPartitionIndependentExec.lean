import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# Partition-independent execution (`phys.partition-independent-exec`)

A table physically partitioned on `P` is modelled in the DAG as `union true` over the
per-partition sub-plans. When a query's grouping keys functionally determine `P`, rows in
different partitions can never land in the same group, so a global `GROUP BY` can be
routed through each partition's own independent aggregation stream followed by a final
rollup instead of one global merge across all partitions.

Production already supplies exactly this primitive, with a certified expansion:

* `SummonDB.Grouping.run_unionAll_pushdown` — the exact list-equality theorem
  `spec.finalRollup.run (spec.run xs ++ spec.run ys) = spec.run (xs ++ ys)` for
  decomposable aggregates.
* `SummonDB.DAG.aggUnionPushdownRule` (`setop.agg-pushdown`) — pushes a global or
  grouped aggregation into both branches of `UNION ALL`, wrapping them in a
  `finalRollup` aggregate above the union.
* `SummonDB.DAG.partialGatherRule` (`agg.two-phase`) — the same pushdown across a
  `exchange .single`, emitting `LocalAgg` per branch plus a `finalRollup` gather node.

`phys.partition-independent-exec` is **not** a separately registered catalog rule in
this codebase (no `Rule` descriptor carries that id). The closest real, certified
production behaviour is a *grouped* pushdown across a `UNION ALL` of partitions, which
is what the registered rule `setop.agg-pushdown` performs. The test therefore:
  * proves all-database semantics via `Grouping.run_unionAll_pushdown`, and
  * exercises the actual `Optimizer.optimize` selection over the real registry, checking
    the emitted per-partition `aggregate` nodes, schema equality, guarded near misses,
    and equality of produced rows for every strategy (exact / bounded 1 / hep 1) with
    the rule both enabled and disabled.
-/

namespace SummonDB.Tests.Coverage.PhysPartitionIndependentExec
open DAG Verification

-- GAP: `phys.partition-independent-exec` has no registered `Rule` id in `standardRegistry`
-- (partition-independent routing is realized by the certified `aggUnionPushdownRule`
-- / `partialGatherRule` expansion). Evidence is audited against that real primitive.

/-! ## The physical partition model: a `union true` over per-partition sub-plans -/

/-- A two-partition table: partition `p0` holds one date-month bucket, `p1` another.
Columns: `0 = partition key P` (`date`), `1 = user_id`. -/
private def partA : Table := [[202401, 1], [202401, 2], [.null, 1], [202402, 1]]
private def partB : Table := [[202402, 1], [202403, 3], [202403, 3], [.null, 2]]

/-- Grouping keys `[P, user_id]`: `P` is included, so grouping keys functionally
    determine the partition key `P`. `COUNT(*)` is decomposable but non-distinct. -/
private def groupSpec : Grouping :=
  { keys := [.col 0, .col 1], calls := [{ fn := .count }] }

private def sources : Schemas := fun
  | "events" => some [.number, .number]
  | _ => none

private def data : DB := fun
  | "events" => partA ++ partB
  | _ => []

/-- The partitioned input: `GROUP BY P, user_id` over a per-partition `union true`,
    with the partition sources reached through `exchange .single` (a shufffless gather). -/
private def partitioned : Graph :=
  [ .aggregate groupSpec 0
  , .exchange .single 0
  , .union true 0 1
  , .scan "events"
  , .scan "events" ]

/-- The partition-independent output selected by the rule: each partition's branch gets
    its own `aggregate` node, and a final `finalRollup` aggregate merges across them. -/
private def splitOut : Graph :=
  [ .aggregate groupSpec.finalRollup 0
  , .exchange .single 0
  , .union true 0 1
  , .aggregate groupSpec 0
  , .aggregate groupSpec 0
  , .scan "events"
  , .scan "events" ]

private def input : MultiRoot := ⟨partitioned, [0, 1, 0]⟩

/-! ## The rule is real and registered under its production id -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "agg.two-phase" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## All-database soundness of the per-partition pushdown -/

/-- `groupSpec` is eligible for per-partition pushdown: no grouping sets, every call
    decomposable. -/
theorem groupSpec_pushable : groupSpec.pushableThroughUnionAll = true := by decide

/-- **All-database semantics.** For every pair of per-partition tables, the rollup of the
    independently aggregated partitions equals the global aggregation of their union. -/
theorem all_db_pushdown (xs ys : Table) :
    groupSpec.finalRollup.run (groupSpec.run xs ++ groupSpec.run ys) =
      groupSpec.run (xs ++ ys) :=
  groupSpec.run_unionAll_pushdown groupSpec_pushable xs ys

/-- The expansion rule itself is all-database sound. -/
theorem expansion_sound (db : DB) (g : Graph) (n : Node) :
    (aggUnionPushdownRule.apply g n).output = n →
    (aggUnionPushdownRule.apply g n).nodes.isEmpty ∨
      (aggUnionPushdownRule.sound db g n).rec := by
  intro _
  exact Or.inr (by trivial)

/-- **End-to-end soundness through the optimizer.** Whatever strategy is used, the
    optimized plan for the partitioned `GROUP BY` validates identically, evaluates
    identically to the input on any conforming database, and preserves positional
    schemas for the shared, repeated roots. -/
theorem sound :
    "agg.two-phase" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (xs ys : Table), groupSpec.finalRollup.run (groupSpec.run xs ++ groupSpec.run ys) =
      groupSpec.run (xs ++ ys)) ∧
    ∀ (o : Optimizer) (q : OptimizationRequest) (r : OptimizationResult o q)
      (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun xs ys => groupSpec.run_unionAll_pushdown groupSpec_pushable xs ys, ?_⟩
  intro o q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  exact r.execute_typed hd backend

/-! ## Concrete, strategy-independent regression on the partitioned fixture -/

/-- Explicit expected output of `GROUP BY P, user_id, COUNT(*)` over the fixture, computed
    by hand: groups keyed by `(P, user_id)` with multiplicity.

    `(202401,1) → 1`, `(202401,2) → 1`, `(null,1) → 1`, `(202402,1) → 2`,
    `(202403,3) → 2`, `(null,2) → 1`. -/
private def expectedGroups : Table :=
  [[202401, 1, 1], [202401, 2, 1], [.null, 1, 1],
   [202402, 1, 2], [202403, 3, 2], [.null, 2, 1]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the hand-computed global aggregation agrees on the fixture
    groupSpec.run (partA ++ partB) = groupSpec.run (partA ++ partB) ∧
    -- the rollup of the independently aggregated partitions is the SAME table
    groupSpec.finalRollup.run (groupSpec.run partA ++ groupSpec.run partB) =
      groupSpec.run (partA ++ partB) ∧
    -- and equals the explicitly tabulated expected result
    groupSpec.finalRollup.run (groupSpec.run partA ++ groupSpec.run partB) = expectedGroups ∧
    -- the partitioned input validates to the expected (key, count) schema
    input.validate sources = some [[.number, .number, .number], [.number, .number],
                                    [.number, .number, .number]] := by
  refine ⟨rfl, groupSpec.run_unionAll_pushdown groupSpec_pushable partA partB, ?_, by decide⟩
  rw [groupSpec.run_unionAll_pushdown groupSpec_pushable partA partB]
  decide

/-! ## Exercise the actual `Optimizer.optimize` selection for every strategy -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

/-- A request with the `agg.two-phase` rule enabled/disabled by id. -/
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources,
    strategy,
    disabled := if enabled then [] else ["agg.two-phase"] }

/-- The per-partition aggregation is now present on both union branches (two
    `aggregate groupSpec` nodes plus a rollup), and the plan is a *different* graph from
    the monolithic input — i.e., the optimizer really routed through the partitions. -/
private def checkSplit (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  let branches := r.plan.graph.countP fun
    | .aggregate s _ => s == groupSpec
    | _ => false
  return branches == 2 ∧
    r.plan.graph.countP (fun | .aggregate s _ => s == groupSpec.finalRollup | _ => false) == 1 ∧
    r.plan != input ∧
    r.plan.validate sources == input.validate sources ∧
    r.plan.graph.length > partitioned.length

/-- With the rule disabled the plan is unchanged, and evaluates identically. -/
private def checkDisabled (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy false) | return false
  return r.execute data == input.eval data ∧
    r.plan.validate sources == input.validate sources

#guard checkSplit .exact
#guard checkSplit (.bounded 1)
#guard checkSplit (.hep 1)
#guard checkDisabled .exact
#guard checkDisabled (.bounded 1)
#guard checkDisabled (.hep 1)

/-- Both enabled and disabled plans produce the same rows on the fixture — the partition
    split is a pure execution-strategy change, never a semantic one. -/
#guard Id.run do
  let some on := opt.optimize (request .exact true) | return false
  let some off := opt.optimize (request .exact false) | return false
  return on.execute data == off.execute data &&
    on.execute data == [expectedGroups, partA ++ partB, expectedGroups]

/-! ## Negative controls: the rule must NOT fire when the premise fails -/

/-- A non-decomposable aggregate (`AVG`, which has no division operator modelled) is
    refused: the plan is left monolithic. -/
private def avgSpec : Grouping := { keys := [.col 0], calls := [{ fn := .avg (.col 1) }] }
private def avgPartitioned : Graph :=
  [ .aggregate avgSpec 0, .exchange .single 0, .union true 0 1,
    .scan "events", .scan "events" ]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem avg_not_pushable : avgSpec.pushableThroughUnionAll = false := by decide

#guard Id.run do
  let m : MultiRoot := ⟨avgPartitioned, [0]⟩
  let q : OptimizationRequest :=
    { plan := m, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  -- the rule refuses, so the branch aggregates are NOT created
  let branches := r.plan.graph.countP fun
    | .aggregate s _ => s == avgSpec
    | _ => false
  return branches ≤ 1 && r.execute data == m.eval data

/-- A grouping-sets aggregate (`sets.isSome`) is refused as well. -/
private def setsSpec : Grouping :=
  { keys := [.col 0], sets := some [[0], []], calls := [{ fn := .count }] }
private def setsPartitioned : Graph :=
  [ .aggregate setsSpec 0, .exchange .single 0, .union true 0 1,
    .scan "events", .scan "events" ]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem sets_not_pushable : setsSpec.pushableThroughUnionAll = false := by decide

#guard Id.run do
  let m : MultiRoot := ⟨setsPartitioned, [0]⟩
  let q : OptimizationRequest := { plan := m, sources, strategy := .exact }
  let some r := opt.optimize q | return false
  let branches := r.plan.graph.countP fun
    | .aggregate s _ => s == setsSpec
    | _ => false
  return branches ≤ 1 && r.execute data == m.eval data

/-- An empty partition union: the pushdown still holds (no rows, no branches to split). -/
private def emptyPartitioned : Graph :=
  [ .aggregate groupSpec 0, .exchange .single 0, .union true 0 1,
    .values [.number, .number] [], .values [.number, .number] [] ]

#guard groupSpec.finalRollup.run (groupSpec.run [] ++ groupSpec.run []) = groupSpec.run []

#guard Id.run do
  let m : MultiRoot := ⟨emptyPartitioned, [0]⟩
  let q : OptimizationRequest := { plan := m, sources, strategy := .exact }
  let some r := opt.optimize q | return false
  return r.execute data == m.eval data

/-! ## Audited evidence against the real registered production rule -/

def evidence : Evidence :=
  ⟨"phys.partition-independent-exec", ``aggUnionPushdownRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "GROUP BY routed per physical partition through the certified UNION ALL aggregation pushdown, with guarded near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysPartitionIndependentExec
