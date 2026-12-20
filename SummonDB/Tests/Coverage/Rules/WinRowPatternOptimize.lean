import SummonDB.Optimizer
import SummonDB.Rules.Window.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinRowPatternOptimize
open DAG Verification

private def ruleId : String := "win.row-pattern-optimize"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def p : Pred := .gt (.col 0) (.lit 2)
private def q : Pred := .gt (.lit 4) (.col 0)
private def data : DB := fun _ => [[1], [.null], [3], [3], [5]]

private def input : MultiRoot :=
  ⟨[.matchRows [p] 1, .matchRows [q] 0, .scan "txn"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((singleRowPatternPass).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => m.rebuild_correct rowPatternShape none db, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    rowPatternShape.apply [] (.matchRows [p] 0) = .keep (.filter p 0) ∧
    input.validate sources = some [[.number], [.number], [.number]] :=
  ⟨rfl, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"win.row-pattern-optimize", ``singleRowPattern, ``sound, ``Optimizer.optimize, ``regression,
   "Single-row MATCH_RECOGNIZE pattern reduced to filter over shared scan with NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinRowPatternOptimize
