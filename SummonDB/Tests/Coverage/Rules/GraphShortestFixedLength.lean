import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphShortestFixedLength
open DAG Verification

private def rules := SummonDB.Rules.Graph.graphRules.filter (·.id == "graph.shortest-fixed-length")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [.null], [4], [4]]

private def input : MultiRoot := ⟨[.aggregate (SummonDB.Rules.Graph.Frontier.depthGroups) 0,
  .project [.lit (.scalar (.num 2))] 0, .join .inner (.eq (.col 1) (.col 2)) 0 1,
  .scan "e"], [0, 3, 0]⟩

private def expected : MultiRoot := ⟨[.aggregate (SummonDB.Rules.Graph.Frontier.minCol 0) 0],
  [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["graph.shortest-fixed-length"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.shortest-fixed-length" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.shortest-fixed-length" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (SummonDB.Rules.Graph.Sparse.shortestFixed.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => SummonDB.Rules.Graph.Sparse.shortestFixed.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  return shape && r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    (if enabled then r.execute data == [[[.num 2]]] else r.execute data == input.eval data)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.shortest-fixed-length", ``SummonDB.Rules.Graph.Sparse.shortestFixed,
   ``sound, ``Optimizer.optimize, ``sound,
   "Drop the shortest-path selector when a fixed-length one-hop pattern is used, keeping the projection shape"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphShortestFixedLength
