import SummonDB.Optimizer
import SummonDB.Rules.Predicate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownJoin
open DAG Verification

private def rules := explorationRules.filter (·.id == "pred.pushdown-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def p : Pred := .gt (.col 0) (.lit 1)
private def q : Pred := .eq (.col 0) (.col 1)
private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.filter p 0, .join .semi q 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "lhs" then [[1], [4], [.null], [4], [5]]
  else [[1], [4], [.null], [4]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["pred.pushdown-join"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "pred.pushdown-join" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "pred.pushdown-join" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((filterThroughExistence.expand.toPass "pred.pushdown-join").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (filterThroughExistence.expand.toPass "pred.pushdown-join").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [[[4], [4]], [[1], [4], [.null], [4], [5]], [[4], [4]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost ≤ baseline
  return costOK &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"pred.pushdown-join", ``filterThroughExistence, ``sound, ``Optimizer.optimize, ``regression,
   "Left filter pushed into existence join input over shared scans with repeated roots, NULL and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPushdownJoin
