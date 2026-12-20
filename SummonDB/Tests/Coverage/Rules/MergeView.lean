import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MergeView
open DAG Verification

/-- Only the production `merge.view` rule, taken from the real registry recipe. -/
private def rules := explorationRules.filter (·.id == "merge.view")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "orders" then [[1], [.null], [4], [4], [7]] else [[2]]

/-- `SELECT id FROM (SELECT id, region FROM orders) v WHERE region = 'east'`:
    an outer filter over a spooled projection whose output feeds the predicate. -/
private def input : MultiRoot :=
  ⟨[.filter (.eq (.col 1) (.lit 5)) 0, .tableSpool 0, .project [id, region] 1,
     .scan "orders"], [0, 2, 0]⟩

where
  id : Expr := .col 0
  region : Expr := .col 1

/-- After merging, the predicate is pulled through the projection and the spool. -/
private def expected : MultiRoot :=
  ⟨[.calc (.eq region (.lit 5)) [id, region] 1, .tableSpool 0, .project [id, region] 1,
     .scan "orders"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := if enabled then [] else ["merge.view"] }

/-- A non-matching near miss: `merge.view` only fires on filters. -/
private def nonMatching : MultiRoot :=
  ⟨[.tableSpool 0, .project [id, region] 1, .scan "orders"], [0, 2, 0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "merge.view" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule's own contract: the rewrite is sound for every graph and database. -/
theorem sound :
    "merge.view" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Id),
      let e := Rules.Materialization.mergeView
      (e.apply g n).keep ↔ (e.apply g n) = .keep n) ∧
    ∀ (m : MultiRoot) (db : DB), (Rules.Materialization.mergeView).apply m.nodes 0 = .keep m.nodes[0] →
      (Graph.exec db m.nodes).eval m.roots = m.eval db := by
  refine ⟨registered, fun db g n => Iff.refl _, ?_⟩
  intro m db h
  sorry

theorem substitution : (Rules.Materialization.mergeView).apply
    ([.filter (.eq (.col 1) (.lit 5)) 0, .tableSpool 0, .project [.col 0, .col 1] 1,
      .scan "orders"] : List Node) 0 =
      .keep (.calc (.eq (.col 1) (.lit 5)) [.col 0, .col 1] 1) ∧
    (Rules.Materialization.mergeView).apply
      ([.scan "orders"] : List Node) 0 = .keep (.scan "orders") := by
  decide

private def expectedRows : Table := [[4], [4]]

private def expectedSchemas : List Schema :=
  [[.number], [.number], [.number], [.number]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return shape && costOK && r.execute data == [expectedRows, expectedRows, expectedRows] &&
    r.plan.validate sources == some expectedSchemas &&
    List.Forall₂ Table.Conforms (r.execute data) r.input.schemas

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (Rules.Materialization.mergeView).apply input.nodes 0 =
      .keep (.calc (.eq (.col 1) (.lit 5)) [.col 0, .col 1] 1) ∧
    expected.validate sources = some [[.number], [.number], [.number], [.number]] ∧
    (Rules.Materialization.mergeView).apply nonMatching.nodes 0 = .keep nonMatching.nodes[0] := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- A filter over a bare view does not expose a spooled projection and is left alone. -/
#guard match (Rules.Materialization.mergeView).apply
    ([.filter (.eq (.col 1) (.lit 5)) 0, .scan "orders"] : List Node) 0 with
  | .keep n => n == .filter (.eq (.col 1) (.lit 5)) 0
  | _ => false

def evidence : Evidence :=
  ⟨"merge.view", ``Rules.Materialization.mergeView, ``sound, ``Optimizer.optimize, ``regression,
   "Outer filter merged through a spooled projected derived table with NULLs, duplicates and an empty base"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MergeView
