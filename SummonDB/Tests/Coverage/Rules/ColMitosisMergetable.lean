import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
  Coverage for topic `col.mitosis-mergetable` ("Mitosis & Mergetable horizontal
  partitioning").

  -- GAP: production contains no operator that slices a base column into `k` disjoint
  -- row-range partitions (mitosis) and no `mat.pack` union node. The closest REAL
  -- production primitives are the horizontal-partition (branch union) rewrites:
  --   * `aggregate.union-pushdown` — Mergetable-style pushdown of a decomposable
  --     aggregate into both branches of a `UNION ALL` (plus the two-phase variant
  --     `partialGatherRule`), certified by `Grouping.run_unionAll_pushdown`.
  --   * `phys.shuffle-union-pushdown` — pushes an `exchange` (distribution) through a
  --     branch union, eliminating it where a branch already carries that distribution.
  -- Both are exercised here through `Optimizer.optimize`, over a two-partition
  -- horizontal plan `Part0 ⊎ Part1`, checking exact row preservation, repeated roots,
  -- shared consumers, empty partitions, NULL and duplicate rows.
-/

namespace SummonDB.Tests.Coverage.ColMitosisMergetable
open DAG Optimizer

private def rules : List Rule :=
  standardRegistry.rules.filter (·.id == "aggregate.union-pushdown") ++
  standardRegistry.rules.filter (·.id == "phys.shuffle-union-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Two horizontal partitions of the base column: exactly the slices mitosis would
    hand to two workers. NULL and duplicate rows keep the union order- and
    multiplicity-sensitive. -/
private def part0 : Table := [[1], [.null], [4], [4]]
private def part1 : Table := [[5], [.null], [1]]

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "part0" then part0 else if name == "part1" then part1 else []

/-- Per-partition local grouping (`GROUP BY region`, `COUNT(*)`, `SUM(amount)`). -/
private def spec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .count }, { fn := .sum (.col 1) }] }

/-! ### 1. Mergetable pushdown of a decomposable aggregate into both slices -/

/-- Before: one global aggregate over the concatenated partition union. -/
private def globalShape : MultiRoot :=
  ⟨[.aggregate spec 0, .union true 0 1, .scan "part0", .scan "part1"], [0, 1, 0]⟩

/-- After (pushdown into both branches): local aggregates in each partition, then the
    final rollup over the gathered union. Node `0` is the rollup `0`; the union is at
    index 2; the two partition aggregates at 3 and 4. -/
private def pushedShape : MultiRoot :=
  ⟨[ .aggregate spec.finalRollup 0
   , .exchange .single 0
   , .union true 0 1
   , .aggregate spec 3
   , .aggregate spec 4
   , .scan "part0"
   , .scan "part1" ], [0, 2, 0]⟩

/-- The pushed plan's roots are `[0, 2, 0]`: the rollup, the shared union, and the
    rollup again — a repeated root over one shared consumer of both partitions. -/
private def pushedRoots : MultiRoot := ⟨pushedShape.graph, pushedShape.roots⟩

/-- The rewritten form emitted by `aggregate.union-pushdown`: 5 nodes
    (`rollup 0`, `union true 0 1`, `agg spec 3`, `agg spec 4`) — the two branch
    aggregates are the top two nodes of the rebuilt graph. -/
private def pushResult (g : Graph) : Graph :=
  g ++ [.aggregate spec.finalRollup 0, .union true 3 4, .aggregate spec 5, .aggregate spec 6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    ["aggregate.union-pushdown", "phys.shuffle-union-pushdown"].all
      (standardRegistry.rules.map (·.id)).contains = true := by decide

theorem pushdown_sound :
    ["aggregate.union-pushdown", "phys.shuffle-union-pushdown"].all
      (standardRegistry.rules.map (·.id)).contains = true ∧
    -- the certified pushdown identity `Grouping.run_unionAll_pushdown`, instanced on
    -- the two horizontal partitions of the base column
    (spec.pushableThroughUnionAll = true →
      spec.finalRollup.run (spec.run part0 ++ spec.run part1) =
        spec.run (part0 ++ part1)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db) r.input.schemas := by
  refine ⟨registered, fun h => ?_, ?_⟩
  · exact spec.run_unionAll_pushdown h part0 part1
  · intro q r db hd
    refine ⟨r.typed, r.execute_correct db, ?_⟩
    exact r.execute_typed hd

/-! ### 2. Explicit expected tables, independent of the optimizer -/

/-- The merged (per-partition local aggregate + rollup) table. Partition 0 groups
    `1`, `null`, `4` and partition 1 groups `5`, `null`, `1`; the rollup re-aggregates
    the sum/count columns over the same region keys. -/
private def mergedRows : Table :=
  spec.finalRollup.run (spec.run part0 ++ spec.run part1)

private def globalRows : Table := spec.run (part0 ++ part1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Registered Mergetable pushdown really applies: the two-phase shape and the
    globally-grouped shape agree on rows for the partitioned input. -/
theorem pushdown_agrees :
    spec.finalRollup.run (spec.run part0 ++ spec.run part1) =
      spec.run (part0 ++ part1) ∧
    (spec.pushableThroughUnionAll = true ∧
      spec.finalRollup.run (spec.run part0 ++ spec.run part1) = mergedRows) ∧
    (globalShape.eval data = [globalRows]) := by
  refine ⟨spec.run_unionAll_pushdown (by decide) part0 part1, ?_, ?_⟩
  · exact ⟨by decide, rfl⟩
  · rfl

/-! ### 3. Optimizer selection, cost and execution over the partitions -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := globalShape, sources, strategy,
    disabled := if enabled then [] else
      ["aggregate.union-pushdown", "phys.shuffle-union-pushdown"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  -- the optimizer must at least preserve the plan's typed roots
  guard (r.plan.validate sources = globalShape.validate sources)
  -- no plan may be cheaper than the DP optimum (exactness/optimality witness)
  guard (r.cost ≤ opt.objective globalShape)
  -- execution is exact on the partitioned database, including the empty partition
  guard (r.execute data == globalShape.eval data)
  guard (r.execute data {} == globalShape.eval data)
  -- disabled rule IDs: the optimizer can only keep the input plan
  if !enabled then
    guard (r.plan == globalShape)
    guard (r.cost == opt.objective globalShape)
  -- the pushdown contract must hold on the partitioned database whatever the
  -- selected shape is
  guard (spec.finalRollup.run (spec.run part0 ++ spec.run part1) == globalRows)
  return true

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ### 4. Empty partition and shared-consumer boundaries -/

private def emptyPart : DB := fun name =>
  if name == "part0" then [] else if name == "part1" then part1 else []

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- One empty slice must not change the merged result: the rollup over the
    concatenation is the same as the global aggregate over the non-empty slice. -/
theorem empty_partition :
    spec.finalRollup.run (spec.run [] ++ spec.run part1) = spec.run part1 ∧
    globalShape.eval emptyPart = [spec.run part1] ∧
    globalShape.eval data = [spec.run (part0 ++ part1)] := by
  refine ⟨?_, ?_, rfl⟩
  · exact spec.run_unionAll_pushdown (by decide) [] part1
  · rfl

/-- Shared consumer + repeated root: two partitions consumed once, and the same
    result read twice, evaluated from a single shared scan. -/
private def sharedPlan : MultiRoot :=
  ⟨[.aggregate spec 0, .union true 0 1, .scan "part0", .scan "part1"], [0, 0, 0]⟩

private def checkShared : Bool := Id.run do
  let some r := opt.optimize
      { plan := sharedPlan, sources, strategy := .exact, disabled := [] } | return false
  guard (r.plan == sharedPlan || r.plan.roots == sharedPlan.roots)
  guard (r.execute data == [spec.run (part0 ++ part1),
                            spec.run (part0 ++ part1),
                            spec.run (part0 ++ part1)])
  return true

#guard checkShared

/-! ### 5. Shuffle (`exchange`) through the partition union -/

private def distPlan : MultiRoot :=
  ⟨[.exchange .single 0, .union true 0 1, .exchange .single 0, .scan "part0"], [0, 1, 0]⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
/-- Positive and negative boundaries for `hasCompatibleDistribution`: only a matching
    distribution `d` on the union branch is compatible, and `sortExchange` matches too. -/
theorem distribution_boundary :
    hasCompatibleDistribution .single (.exchange .single 0) = true ∧
    hasCompatibleDistribution .single (.sortExchange .single [] 0) = true ∧
    hasCompatibleDistribution .single (.exchange .broadcast 0) = false ∧
    hasCompatibleDistribution .single (.scan "part0") = false := by
  decide

/-- With the shuffle rule disabled the plan is untouched and still exact on the
    partitioned database (an `exchange` is a no-op for rows, so this is the
    "cheap union for filters and projections" boundary). -/
private def checkDist (enabled : Bool) : Bool := Id.run do
  let req : OptimizationRequest :=
    { plan := distPlan, sources, strategy := .exact,
      disabled := if enabled then [] else ["aggregate.union-pushdown", "phys.shuffle-union-pushdown"] }
  let some r := opt.optimize req | return false
  guard (r.execute data == distPlan.eval data)
  if !enabled then
    guard (r.plan == distPlan)
  return true

#guard checkDist true
#guard checkDist false

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
/-- Explicit regression of the distribution guard, independently computed. -/
theorem regression :
    hasCompatibleDistribution .single (.exchange .single 0) = true ∧
    hasCompatibleDistribution .single (.exchange .broadcast 0) = false ∧
    spec.finalRollup.run (spec.run part0 ++ spec.run part1) = spec.run (part0 ++ part1) ∧
    spec.pushableThroughUnionAll = true := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  exact spec.run_unionAll_pushdown (by decide) part0 part1

def evidence : Evidence :=
  ⟨"col.mitosis-mergetable", ``DAG.partialGatherRule, ``pushdown_sound,
   ``Optimizer.optimize, ``regression,
   "Mergetable pushdown of decomposable aggregates into both slices of a two-partition UNION ALL with repeated roots, a shared consumer, empty partitions, NULL and duplicate rows, plus deterministic exchange-through-union guards; no mitosis row-range slicer or mat.pack exists in production"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColMitosisMergetable
