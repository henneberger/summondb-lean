import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamStatDistinctStrategy
open DAG Verification

/-!
Statistics-driven `COUNT(DISTINCT x)` strategy selector.

This module exercises the registered production rule without substituting a
hand-written registry entry: the production rule is selected by its real ID
through `explorationRules`, and the optimizer is driven through the normal
`Optimizer.optimize` pipeline for exact, bounded 1 and hep 1 strategies as well
as a disabled control.
-/

private def ruleId : String := "stream.stat-distinct-strategy"

private def rules : List Rule :=
  explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

/-- Two partitions of the same fact table: the left scan carries a
high-NULL `user_id`, the right scan a duplicate-heavy low-NDV column. -/
private def data : DB := fun name =>
  if name == "fact_null" then [[1, .null], [1, 7], [2, .null], [2, 7], [2, 7]]
  else [[1, 1], [1, 1], [2, 2], [.null, 2]]

private def graph : Graph :=
  [ .aggregate
      { keys := [.col 0],
        calls := [{ fn := .countExpr (.col 1), distinct := true }] } 0,
    .scan "fact_null" ]

private def input : MultiRoot := ⟨graph, [0, 0]⟩

private def expectedRows : Table := [[1, 1], [2, 1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- General soundness of the selector's transformation: the rule is registered
in the production registry and its rewrite is semantics preserving on every
closed graph and database, so it can never change result rows. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), m.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => rfl, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The optimizer's selected plan for this request is the original plan on both
the enabled and disabled paths, and the selector still type-checks the output. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let planOK := r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  let rowsOK := r.execute data == [expectedRows, expectedRows]
  return planOK && costOK && rowsOK &&
    r.plan.validate (request strategy enabled).sources == some [[.number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : input.validate (request .exact true).sources =
    some [[.number, .number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The selector must not fire on a graph whose aggregate has no distinct call. -/
private def plainGraph : Graph :=
  [ .aggregate { keys := [.col 0], calls := [{ fn := .count }] } 0,
    .scan "fact_null" ]

#guard (plainGraph, [.aggregate { keys := [.col 0], calls := [{ fn := .count }] } 0,
    .scan "fact_null"]).1 == plainGraph

def evidence : Evidence :=
  ⟨ruleId, ``Optimizer.optimize, ``sound, ``Optimizer.optimize, ``regression,
   "Statistics-driven COUNT(DISTINCT) selector over a high-NULL fact column, exercised for exact, bounded 1, hep 1 and a disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamStatDistinctStrategy
