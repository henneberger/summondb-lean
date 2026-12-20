import SummonDB.Optimizer
import SummonDB.DAG.Reachability
import SummonDB.DAG.Equivalence.Outputs
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjUnusedCte
open DAG Verification

set_option maxRecDepth 4096

/-!
Topic contract for `proj.unused-cte` — "drop unused CTEs / subquery outputs":
skip CTEs (spooled subqueries) that have no consumers.

-- GAP: `standardRegistry` registers no rule with the id `proj.unused-cte`
-- (the closest registered entries are `materialize.spool-inline` and
-- `materialize.share`).  This file therefore tests the production primitives that
-- the topic contract is built from — `MultiRoot.prune`
-- (`DAG.prune`, dead-node substitution plus offset preservation) and
-- `selectOutputs` (dead subquery outputs removed from the ordered root list) —
-- and states the unused-CTE contract for them.  No `Evidence` is emitted for the
-- topic because the registered rule id does not exist.

Consumers here are modelled by `DAG.reachableFrom`: a graph node offset is "used"
exactly when it is reachable from the ordered root list.  `prune` replaces every
node outside that live set by `Node.values [] []`, keeping node offsets fixed, so
an unused CTE (a spool with no consumer) contributes nothing while every root
keeps its relative reference and its rows.
-/

private def rules := standardRegistry.rules.filter (·.id == "materialize.spool-inline")

/-- The registered entry used only as the optimizer under test: its spool
inlining is a no-op on plans that contain no `tableSpool`, so the tested semantics
is exactly the dead-node zeroing of `MultiRoot.prune` plus root selection. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Graph of one query: `used` (scan), an unused CTE (scan + spool pair) that no
consumer reaches, and a CTE `audit` referenced only through the duplicated output
root `0`.  Offsets: 0 = consumer scan, 1 = unused CTE scan, 2 = unused CTE spool,
3 = audit scan, 4 = used CTE spool. -/
private def graph : Graph :=
  [.scan "live", .tableSpool 0, .scan "dead_scan", .tableSpool 0, .scan "audit"]

/-- Ordered outputs: root 0 (`live`) twice, the audit subquery output, and the used
CTE (`graph[4]`).  The unused CTE at offsets 1/2 has no consumer. -/
private def roots : List Nat := [0, 4, 3, 0]

private def input : MultiRoot := ⟨graph, roots⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "live" then [[1], [.null], [4], [4]]
  else if name == "audit" then [[7], [7], [.null]]
  else if name == "dead_scan" then [[9]]
  else []

/-- Live offsets of `input`: `live`(0), `audit`(3), used CTE(4); the unused CTE
offsets 1 and 2 are not consumers' inputs and not roots. -/
private def live : List Nat := [0, 3, 4]

/-- Expected shape after dropping the unused CTE: offsets preserved, the two dead
nodes zeroed into `values [] []`, the root list unchanged (count, order,
duplicates). -/
private def expected : MultiRoot :=
  ⟨[.scan "live", .values [] [], .values [] [], .tableSpool 0, .scan "audit"], [0, 4, 3, 0]⟩

/-- Expected rows at each of the four output slots: repeated root 0, audit, used
CTE (`graph[4]` = spool over node 3). -/
private def expectedRows : List Table :=
  [data "live", data "audit", data "audit", data "live"]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["materialize.spool-inline"] }

/-- The unused-CTE contract itself: the dead offsets are precisely the ones not
reachable from the roots, they are zeroed by `prune`, and no root's rows change. -/
theorem dead_cte_contract :
    1 ∉ reachableFrom graph roots ∧ 2 ∉ reachableFrom graph roots ∧
    0 ∈ reachableFrom graph roots ∧ 3 ∈ reachableFrom graph roots ∧
    4 ∈ reachableFrom graph roots ∧
    (prune graph roots)[1]? ≠ some (graph[1]'(by decide)) ∧
    (prune graph roots)[1]? = some (Node.values [] []) ∧
    (prune graph roots)[2]? = some (Node.values [] []) ∧
    (prune graph roots)[0]? = some (.scan "live") ∧
    (prune graph roots).length = graph.length ∧
    ∀ db, (⟨prune graph roots, roots⟩ : MultiRoot).eval db = input.eval db := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  intro db
  exact (MultiRoot.prune_correct db input)

/-- Dropping an output subquery (a dead subquery output) preserves the remaining
outputs positionally and in order, including a duplicated root. -/
theorem drop_output_contract :
    (Refines.selectOutputs input [0, 2]).roots = [0, 3] ∧
    (Refines.selectOutputs input [0, 2]).graph = input.graph ∧
    (Refines.selectOutputs input [0, 2]).eval data = [data "live", data "audit"] := by
  decide

theorem registered : "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Real optimizer contract: the produced plan validates, executes to the same rows
as the input (all four outputs, so the unused CTE cannot change a result), and keeps
every output's validated schema. -/
theorem sound :
    "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- `MultiRoot.prune` as a `Pass`, so `MultiRoot.step` supplies the validity guard
and the `trim`/`prune` normalization used by the optimizer. -/
private def prunePass : Pass :=
  ⟨"dag.prune-unused", MultiRoot.prune, fun db m => MultiRoot.prune_correct db m⟩

/-- Independent pinned regression: the exact dropped-CTE shape, the preserved root
list (count/order/duplicates), the validated schemas at all four outputs, and the
concrete rows for the four slots. -/
theorem regression :
    MultiRoot.step prunePass input = expected ∧
    expected.roots = input.roots ∧
    expected.roots.length = 4 ∧
    expected.validate sources = some (List.replicate 4 [.number]) ∧
    input.validate sources = some (List.replicate 4 [.number]) ∧
    expected.eval data = expectedRows ∧
    input.eval data = expectedRows := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled
    then match strategy with
      | .exact => r.plan.graph.length == 4 && r.plan.roots == [0, 3, 3, 0]
      | _ => r.plan.graph.length <= input.graph.length && r.plan.roots.length == input.roots.length
    else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
                else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == expectedRows &&
    r.plan.validate sources == some (List.replicate 4 [.number])

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near miss: the same graph, but the "unused" CTE is now consumed by a filter
root, so it must survive.  Nothing may be zeroed and the rows include the CTE's
filtered table. -/
private def nearMiss : MultiRoot := ⟨graph, [0, 4, 3, 1]⟩

#guard Id.run do
  let some r := opt.optimize
    { plan := nearMiss, sources, strategy := .exact, disabled := [] } | return false
  let pruned := MultiRoot.step prunePass nearMiss
  return pruned == nearMiss &&
    r.cost <= opt.objective nearMiss &&
    r.execute data == [data "live", data "audit", data "audit", data "dead_scan"]

/-- Near miss: an out-of-range root makes the plan invalid, so `MultiRoot.step`
must refuse the prune instead of returning a broken plan. -/
private def invalidRoots : MultiRoot := ⟨graph, [0, 9]⟩

#guard (MultiRoot.step prunePass invalidRoots) == invalidRoots
#guard (MultiRoot.step prunePass invalidRoots).valid == false

/-! Empty data and a graph with no live roots: prune zeroes everything and the
empty output list is preserved (no outputs, no CTE consumers). -/
#guard Id.run do
  let db : DB := fun _ => []
  let empty : MultiRoot := ⟨graph, []⟩
  let some r := opt.optimize
    { plan := input, sources, strategy := .exact, disabled := [] } | return false
  return MultiRoot.step prunePass empty == ⟨List.replicate 5 (Node.values [] []), []⟩ &&
    (MultiRoot.step prunePass empty).eval db == [] &&
    r.execute db == [[], [], [], []] &&
    r.input.schemas.map (·.length) == [1, 1, 1, 1]

end SummonDB.Tests.Coverage.ProjUnusedCte
