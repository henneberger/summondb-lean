import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostFramework
open DAG Optimizer Verification

private def rules : List Rule :=
  explorationRules.filter (·.id == "filter.push")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 2)) 0, .project [.col 0] 0, .scan "items"], [0, 2, 0]⟩

private def rewritten : MultiRoot :=
  ⟨[.project [.col 0] 0, .filter (.gt (.col 0) (.lit 2)) 0, .scan "items"], [0, 2, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def expected : Table := [[4], [4], [5]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["filter.push"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "filter.push" ∈ standardRegistry.rules.map (·.id) := by decide

theorem memoized :
    "filter.push" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pushDown.run m).eval db = m.eval db) ∧
    (∀ (r : OptimizationResult opt (request .exact true)) (db : DB)
      (backend : Execution),
      db.Conforms sources →
      r.plan.Equivalent input ∧
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      r.cost ≤ opt.objective input ∧
      r.cost = opt.objective r.plan r.policy ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, fun m db => pushDown.preserves db m, ?_⟩
  intro r db backend hd
  refine ⟨r.sound, r.typed, r.execute_correct db backend, r.cost_le, r.priced, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem bounded_search :
    ∀ (w : Nat) (r : OptimizationResult opt (request (.bounded w) true)),
      r.plan.validate sources = input.validate sources ∧
      r.cost ≤ opt.objective input ∧
      r.cost ≤ opt.objective r.plan r.policy := by
  intro w r
  exact ⟨r.typed, r.cost_le, r.cost.le_of_eq r.priced⟩

theorem hep_search :
    ∀ (rounds : Nat) (r : OptimizationResult opt (request (.hep rounds) true)),
      r.plan.validate sources = input.validate sources ∧
      r.cost ≤ opt.objective input ∧
      r.cost = opt.objective r.plan r.policy := by
  intro rounds r
  exact ⟨r.typed, r.cost_le, r.priced⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == rewritten else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.plan.Equivalent input &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data (Execution.trivial) == [expected, data "items", expected]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step pushDown input = rewritten ∧
    rewritten.validate sources = some [[.number], [.number], [.number]] ∧
    (rewritten.eval data) = [expected, data "items", expected] ∧
    MultiRoot.step pushDown (⟨[.filter (.gt (.col 0) (.lit 2)) 0, .scan "items"], [0, 1, 0]⟩)
      = ⟨[.scan "items", .filter (.gt (.col 0) (.lit 2)) 0], [0, 1, 0]⟩ := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 0) false

def evidence : Evidence :=
  ⟨"cost.framework", ``Candidate.key, ``memoized, ``Optimizer.optimize, ``regression,
   "Memoized exact, bounded and HEP search over a registered filter-push rule; disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostFramework
