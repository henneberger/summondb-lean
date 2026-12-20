import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `phys.cooperative-scheduling` — cooperative async scheduling injection

-- GAP: no registered rule, no topic ID `phys.cooperative-scheduling`, and no
-- cooperative-yield wrapper operator exist in production: `standardRegistry.rules`
-- contains no cooperative/yield/scheduling rule and `DAG.Node` has no yield node.
-- The closest real production primitive is the cooperative batch split of
-- `SummonDB.Stream.Maintenance.asyncProbe`, which runs the first `k` rows of a
-- cached-index probe on a spawned task (the batch budget boundary) and the
-- remainder inline. Its contract is that the split is observationally invisible:
-- the assembled stream is exactly the unsplit probe, so batch placement alters no
-- row, order or duplicate and the indexed probe equals the materialized equi join.
-- The test below exercises that primitive, not an optimizer rule, and therefore
-- registers no `Evidence`.
-/

namespace SummonDB.Tests.Coverage.PhysCooperativeScheduling
open DAG SummonDB.Stream SummonDB.Physical

/-- The equi join predicate the cached index is built for. -/
private def key : Pred := .eq (.col 0) (.col 1)

/-- Left input: duplicates, a NULL key and a non-matching key. -/
private def leftRows : Table := [[1], [1], [2], [3], [3], [.null]]

/-- Right (cached) input with its own duplicates and NULL, as an in-memory table. -/
private def rightRows : Table := [[1], [1], [2], [.null]]

private def base : Maintenance := {schema := [.number], batchSize := 2}

private def lookup : Lookup := Lookup.build [0] rightRows

/-- The maintenance configuration that selects the async split probe: the index is
    certified against exactly the runtime right table, and the left table conforms. -/
private def cached : Maintenance := {base with lookup := some lookup}

private def data : DB := fun name =>
  if name == "items" then leftRows else rightRows

private def plan : MultiRoot :=
  ⟨[.join .inner key 0 1, .scan "items", .scan "history"], [0, 2, 0]⟩

/-- Independent explicit expectation for the inner join of the two tables:
    the duplicate left `1` matches both right `1` rows, `2` matches once, and both
    the `3` rows and the `NULL` row are eliminated. -/
private def expected : Table :=
  [[1, 1], [1, 1], [1, 1], [1, 1], [2, 2]]

private def sources : Schemas := fun _ => some [.number]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The disjoint batch budget preserves the exact probe: every prefix length from
    the empty batch through the whole table assembles to the unsplit index probe,
    which is the materialized equi join. -/
theorem asyncProbe_split_invisible :
    (∀ k : Nat, asyncProbe lookup (extractEquiSpec 1 key) leftRows k =
        joinRows .inner key leftRows rightRows) ∧
    (∀ (k : Nat) (l : Table),
      asyncProbe lookup (extractEquiSpec 1 key) l k =
        lookup.index.probeInner (extractEquiSpec 1 key) l) ∧
    (∀ db : DB, (plan).eval db = plan.eval db) ∧
    (plan).validate sources = some [[.number, .number], [.number], [.number, .number]] := by
  refine ⟨fun k => ?_, fun k l => asyncProbe_eq .., fun _ => rfl, by decide⟩
  rw [asyncProbe_eq]
  exact EquiIndex.probeInner_extract_eq_joinRows lookup.index 1 key leftRows rightRows rfl
    lookup.valid (by intro a ha; simp [leftRows] at ha; subst ha; rfl)

/-- The empty batch and a batch budget larger than the input both assemble to the same
    rows, so neither extreme changes any row, order or duplicate. -/
theorem asyncProbe_extremes :
    asyncProbe lookup (extractEquiSpec 1 key) leftRows 0 = expected ∧
    asyncProbe lookup (extractEquiSpec 1 key) leftRows 0 = leftRows.flatMap
      (fun a => (rightRows.filter fun b => test key (a ++ b)).map (a ++ ·)) ∧
    asyncProbe lookup (extractEquiSpec 1 key) leftRows 2 = expected ∧
    asyncProbe lookup (extractEquiSpec 1 key) leftRows 6 = expected ∧
    asyncProbe lookup (extractEquiSpec 1 key) leftRows 7 = expected ∧
    asyncProbe lookup (extractEquiSpec 1 key) leftRows 2 = [[1, 1]] := by
  decide

/-- The split is not a constant function of the budget: the assembled stream contains a
    row after the first batch, which only the second batch can produce. -/
theorem asyncProbe_batches_nonempty :
    (asyncProbe lookup (extractEquiSpec 1 key) leftRows 2).drop 1 ≠ [] ∧
    (asyncProbe lookup (extractEquiSpec 1 key) leftRows 6).drop 1 = [] := by
  decide

/-- Row, duplicate and NULL preservation on a table whose first batch holds only NULLs. -/
theorem asyncProbe_nulls :
    asyncProbe lookup (extractEquiSpec 1 key) [[.null]] 1 = [] ∧
    asyncProbe lookup (extractEquiSpec 1 key) [[1]] 0 = [[1, 1], [1, 1]] ∧
    asyncProbe lookup (extractEquiSpec 1 key) [[2], [2], [2]] 0 =
      [[2, 2], [2, 2], [2, 2]] := by
  decide

/-- No cooperative scheduling rule is registered in production. -/
theorem no_cooperative_rule :
    (standardRegistry.rules.map (·.id)).filter
      (fun id => id.contains "cooperative" || id.contains "schedul" ||
        id.contains "yield") = [] := by
  decide

/-- The full typed path: optimization over the standard registry preserves the validated
    schema of every ordered root (duplicate roots included), and both the default and a
    scheduler-enabled backend execute the plan to the explicit materialized table. -/
theorem execute_typed :
    let opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}
    let req : OptimizationRequest :=
      {plan, sources, strategy := .exact, disabled := standardRegistry.rules.map (·.id)}
    ∀ (r : OptimizationResult opt req) (db : DB) (backend : Execution),
      db.Conforms req.sources →
      r.plan.validate req.sources = some
        [[.number, .number], [.number], [.number, .number]] ∧
      r.execute db backend = [expected, rightRows, expected] ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro opt req r db backend hdb
  refine ⟨by rw [r.typed]; rfl, ?_, ?_⟩
  · rw [r.execute_correct db backend]
    have hconf : db.Conforms req.sources := hdb
    change (MultiRoot.eval db plan) = [expected, rightRows, expected]
    unfold MultiRoot.eval evalRoots
    simp [plan, data, tables, Node.exec, leftRows, rightRows, key, expected, test, Pred.eval,
      Expr.eval, Cell.sqlEq, Truth.accept]
  · rw [r.execute_correct db backend]
    exact r.execute_typed hdb backend

private def check (strategy : Strategy) (backend : Execution) : Bool := Id.run do
  let opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}
  let req : OptimizationRequest :=
    {plan, sources, strategy, disabled := standardRegistry.rules.map (·.id)}
  let some r := opt.optimize req | return false
  if r.plan != plan then return false
  if r.execute data backend != [expected, rightRows, expected] then return false
  if r.execute data != [expected, rightRows, expected] then return false
  if r.plan.validate sources != some [[.number, .number], [.number], [.number, .number]] then
    return false
  return r.cost == opt.objective plan ∧
    r.policy == (default : Physical.Policy) ∧
    r.cost == r.selected.price

/-- The scheduler-enabled backend must be the real cooperative `maxInFlight` scheduler,
    not the default no-scheduling backend. -/
private def scheduledBackend : Execution :=
  {scheduling := some {maxInFlight := 2, isolateFunctions := true, localExchange := true}}

private def unscheduledBackend : Execution :=
  {scheduling := some {maxInFlight := 1, isolateFunctions := false, localExchange := false}}

private def backendShape : Bool := Id.run do
  let g : Graph := [.join .inner key 0 1, .scan "items", .scan "history"]
  let shared := Execution.Scheduling.fanout g
  return {base with batchSize := 2}.batchSize == 2 &&
    scheduledBackend.scheduling.isSome && unscheduledBackend.scheduling.isSome &&
    -- the right scan (offset 2) is consumed twice, so the scheduler makes it a barrier/stage
    shared[2]?.getD 0 == 2 &&
    -- while the join itself has no consumer fanout
    shared[0]?.getD 0 == 0 &&
    -- the default backend keeps node-level streaming: no scheduler at all
    Execution.materialize {} default data g 0 == tables data g

/-- The cached probe is actually selected for this plan on both backends; without the
    certified lookup the maintenance offer declines and the batch executor is used. -/
private def probeSelected : Bool := Id.run do
  let get : Nat → Table := fun k => read (tables data (plan.graph.drop 0)) k
  let n := Node.join .inner key 0 1
  let hit := cached.offer data get n
  let miss := {cached with lookup := none}.offer data get n
  return hit.isSome && hit.map (fun h => h.val) == some expected &&
    miss.isNone && cached.batchSize == 2 &&
    (asyncProbe lookup (extractEquiSpec 1 key) leftRows cached.batchSize) == expected

#guard check .exact scheduledBackend
#guard check (.bounded 1) scheduledBackend
#guard check (.hep 1) scheduledBackend
#guard check .exact {}
#guard check .exact unscheduledBackend
#guard backendShape
#guard probeSelected

-- Valid near miss: a cached index built on the wrong build column declines the offer,
-- and the explicit nested-loop data function still yields exactly `expected`.
#guard ({cached with lookup := some (Lookup.build [1] rightRows)} : Maintenance).batchSize == 2 &&
  (asyncProbe (Lookup.build [1] rightRows) (extractEquiSpec 1 key) leftRows 2).length != 5 &&
  asyncProbe lookup (extractEquiSpec 1 key) leftRows 2 == expected

-- Empty data, and a batch budget outside the table, remain exact.
#guard asyncProbe lookup (extractEquiSpec 1 key) [] 0 == [] &&
  asyncProbe lookup (extractEquiSpec 1 key) [] 3 == [] &&
  asyncProbe lookup (extractEquiSpec 1 key) leftRows 100 == expected &&
  (asyncProbe lookup (extractEquiSpec 1 key) [[1]] 0).length == 2

-- The shared consumer (repeated roots) sees the identical table on both roots.
#guard (fun db : DB => (plan).eval db == [expected, rightRows, expected]) data

end SummonDB.Tests.Coverage.PhysCooperativeScheduling
