import SummonDB.Optimizer
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopDistinctAbsorption
open DAG Verification

private def rules := standardRules.filter (·.id == "setop.distinct-absorption")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "a" then [[1], [1], [.null]]
  else if name == "b" then [[1], [4], [4]]
  else []

private def input : MultiRoot :=
  ⟨[.union false 0 1, .scan "a", .scan "b"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["setop.distinct-absorption"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.distinct-absorption" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.distinct-absorption" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((setOpDistinctAbsorptionRule.toPass "setop.distinct-absorption").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (setOpDistinctAbsorptionRule.toPass "setop.distinct-absorption").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [[[1], [.null], [4]], [[1], [1], [.null]], [[1], [.null], [4]]] := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"setop.distinct-absorption", ``setOpDistinctAbsorptionRule, ``sound, ``Optimizer.optimize, ``regression,
   "Absorb branch DISTINCT into final DISTINCT for UNION, INTERSECT and MINUS with shared scan and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopDistinctAbsorption
