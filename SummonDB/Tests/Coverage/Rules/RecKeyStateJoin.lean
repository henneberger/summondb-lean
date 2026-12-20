import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecKeyStateJoin
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "rec.key-state-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 4 },
    registry := (Registry.create rules).get (by decide) }

private def req (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := shared, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["rec.key-state-join"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "rec.key-state-join" ∈ standardRegistry.rules.map (·.id) := by decide

theorem expansion_sound :
    "rec.key-state-join" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node), (Frontier.stateJoin.apply g n).eval db = n.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (req strategy true)),
      db.Conforms (req strategy true).sources →
      r.plan.validate (req strategy true).sources = shared.validate (req strategy true).sources ∧
      r.execute db backend = shared.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => Frontier.stateJoin.sound db g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def depthRec :=
  .repeatUnion (walk true 0) 0 1 .depthGroups

private def stateAgg : Node :=
  .aggregate spec 0

private def stepJoin : Node :=
  .join .inner eq 4 0

private def planA : Node :=
  .join .inner eq 4 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem match_shape :
    (Frontier.stateJoin.apply
      (Graph.ofNodes [depthRec, stateAgg, stepJoin, .scan "seed", .scan "edge", .scan "initial"] )
      (.join .inner eq 2 1)) =
      .keep (.correlate .inner eq (some 1) 2 1) ∧
    (Frontier.stateJoin.apply
      (Graph.ofNodes [.scan "a", .scan "b"])
      (.join .inner eq 0 1)) = .keep (.join .inner eq 0 1) ∧
    (Frontier.stateJoin.apply
      (Graph.ofNodes [depthRec, .join .inner eq 0 2, .scan "x"])
      (.join .inner eq 1 2)) = .keep (.join .inner eq 1 2) := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req strategy enabled) | return false
  let shape := if enabled then r.plan == ⟨[.correlate .inner eq (some 1) 4 0, minima, depth, initial, edge, seed], shared.roots⟩
    else r.plan == shared
  let costOK := if enabled then r.cost ≤ opt.objective shared else r.cost == opt.objective shared
  return shape && costOK && r.execute (fun _ => [[1], [.null], [4], [4]]) == shared.eval (fun _ => [[1], [.null], [4], [4]]) &&
    r.plan.validate (req strategy enabled).sources = some [[.number], [.number], [.number], [.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

private def nearMisses : Bool :=
  Frontier.stateJoin.apply (Graph.ofNodes [depthRec, stateAgg, stepJoin]) (.join .inner eq 2 1) == .keep (.correlate .inner eq (some 1) 2 1) &&
  Frontier.stateJoin.apply (Graph.ofNodes [depthRec, stateAgg, stepJoin]) (.join .semi eq 2 1) == .keep (.join .semi eq 2 1) &&
  Frontier.stateJoin.apply (Graph.ofNodes [.scan "a", .scan "b"]) (.join .inner eq 0 1) == .keep (.join .inner eq 0 1)

#guard nearMisses

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : shared.validate (fun _ => some [.number]) =
    some [[.number], [.number], [.number], [.number], [.number], [.number]] := by decide

def evidence : Evidence :=
  ⟨"rec.key-state-join", ``Frontier.stateJoin, ``expansion_sound, ``Optimizer.optimize, ``regression,
   "Direct hash-probe of USING KEY recursion state: corrolated inner join replaces repeated hash build"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecKeyStateJoin
