import SummonDB.Optimizer
import SummonDB.Rules.Predicate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredReorder
open DAG Verification

private def ruleId : String := "filter.swap"
private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def p0 : Pred := .gt (.col 0) (.lit 1)
private def q0 : Pred := .gt (.lit 5) (.col 0)

private def input (p q : Pred) : MultiRoot :=
  ⟨[.filter p 0, .filter q 0, .scan "items"], [0, 2, 0]⟩

private def request (p q : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p q, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (swapFilters.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request p0 q0 strategy true)),
      db.Conforms (request p0 q0 strategy true).sources →
      r.plan.validate (request p0 q0 strategy true).sources =
        (input p0 q0).validate (request p0 q0 strategy true).sources ∧
      r.execute db backend = (input p0 q0).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => swapFilters.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    (input p0 q0).validate sources = some [[.number], [.number], [.number]] ∧
    (input p0 q0).eval data = [[[4], [4]], [[1], [.null], [4], [4], [5]], [[4], [4]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (p q : Pred) : Bool := Id.run do
  let some r := opt.optimize (request p q strategy enabled) | return false
  let baseline := opt.objective (input p q)
  return (if enabled then r.cost ≤ baseline else r.cost == baseline) &&
    r.execute data == (input p q).eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true p0 q0
#guard check (.bounded 1) true p0 q0
#guard check (.hep 1) true p0 q0
#guard check .exact false p0 q0

def evidence : Evidence :=
  ⟨"pred.reorder", ``reorderFilters, ``sound, ``Optimizer.optimize, ``regression,
   "filter.swap exchanges adjacent filters over a shared scan with repeated roots, NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredReorder
