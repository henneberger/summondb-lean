import SummonDB.Optimizer
import SummonDB.Rules.Projection.Compose
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjLateMat
open DAG Verification

private def ruleId : String := "proj.lift-above-sort"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number, .number]

private def data : DB := fun _ =>
  [[4, 2, 10], [1, 8, 20], [3, 5, 30], [2, 3, 40], [1, 8, 20], [.null, 1, 50]]

private def es : List Expr := [.col 0, .col 2]
private def keys : List SortKey := [{ col := 0 }, { col := 1 }]

private def input : MultiRoot :=
  ⟨[.sort keys 1 (some 3) 0, .project es 0, .scan "rows"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((liftProjectAboveSortExpansion.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (liftProjectAboveSortExpansion.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources =
      some [[.number, .number], [.number, .number, .number], [.number, .number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (if enabled then r.cost ≤ baseline else r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources ==
      some [[.number, .number], [.number, .number, .number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"proj.late-mat", ``liftProjectAboveSortExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Late materialization: lift projection above sort-slice with remapped keys, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjLateMat
