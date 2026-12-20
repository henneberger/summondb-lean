import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatPlanCache
open DAG Verification

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]
private def input : MultiRoot := ⟨[.filter (.eq (.col 0) (.lit 4)) 0, .scan "items"], [0, 1, 0]⟩
private def expected : List Table := [[[4], [4]], data "items", [[4], [4]]]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 5, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }

private def cached : PreparedPlan :=
  { input := input
    output := input
    sound := fun _ => rfl
    binding := some (.num 4)
    disabled := []
    rules := []
    policy := default }

private def request (strategy : Strategy) (cache : List PreparedPlan := []) : OptimizationRequest :=
  { plan := input, sources, strategy, cache }

theorem sound :
    ∀ (strategy : Strategy) (cache : List PreparedPlan) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy cache)),
      db.Conforms (request strategy cache).sources →
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy cache db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = expected ∧
    cached.output = input := by decide

private def check (strategy : Strategy) (cache : List PreparedPlan) : Bool := Id.run do
  let some r := opt.optimize (request strategy cache) | return false
  return r.execute data == expected &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.cost <= opt.objective input

#guard check .exact []
#guard check .exact [cached]
#guard check (.bounded 1) [cached]
#guard check (.hep 1) [cached]

def evidence : Evidence :=
  ⟨"mat.plan-cache", ``PreparedPlan.output, ``sound, ``Optimizer.optimize, ``regression,
   "Prepared plan cache hit/miss path preserves multi-root evaluation, NULLs, duplicates, and schemas end-to-end through Optimizer.optimize and execute"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatPlanCache
