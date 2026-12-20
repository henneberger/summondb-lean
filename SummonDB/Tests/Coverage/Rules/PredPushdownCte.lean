import SummonDB.Optimizer
import SummonDB.Rules.Predicate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownCte
open DAG Verification

private def ruleId : String := "pred.pushdown-cte"
private def rules : List Rule := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [7], [9], [.null], [7], [4]]

private def plan : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 7)) 0, .tableSpool 0, .scan "items"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((filterThroughSpool.expand.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        plan.validate (request strategy true).sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (filterThroughSpool.expand.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    plan.validate sources = some [[.number], [.number], [.number]] ∧
    plan.eval data = [[[7], [7]], [[1], [7], [9], [.null], [7], [4]], [[7], [7]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := if enabled then r.cost ≤ opt.objective plan else r.cost == opt.objective plan
  return costOK && r.execute data == plan.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"pred.pushdown-cte", ``filterThroughSpool, ``sound, ``Optimizer.optimize, ``regression,
   "Filter through tableSpool over a shared scan with NULL, duplicate rows and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPushdownCte
