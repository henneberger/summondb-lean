import SummonDB.Optimizer
import SummonDB.Rules.Join.Existence
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredCteJoinFilterPushdown
open DAG Verification

private def keepId : String := "pred.cte-join-filter-pushdown"
private def rules := standardRegistry.rules.filter (·.id == keepId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun
  | "lhs" => some [.number]
  | "rhs" => some [.number]
  | _ => none

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [5]]
  else if name == "rhs" then [[4], [.null], [5]]
  else []

private def pred : Pred := .eq (.col 0) (.col 1)

private def input : MultiRoot :=
  ⟨[.join .inner pred 0 1, .tableSpool 1, .tableSpool 1, .scan "lhs", .scan "rhs"],
    [0, 3, 4]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [keepId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : keepId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    keepId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((cteJoinFilter.toPass keepId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (cteJoinFilter.toPass keepId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources =
      some [[.number, .number], [.number], [.number]] ∧
    input.eval data = [[[4, 4], [4, 4], [5, 5]], [[1], [.null], [4], [4], [5]], [[4], [.null], [5]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost ≤ baseline
  return costOK && r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"pred.cte-join-filter-pushdown", ``cteFilterRule, ``sound, ``Optimizer.optimize, ``regression,
   "Semi-join pushdown into inner joins over tableSpool producers with NULL, duplicates, and shared scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredCteJoinFilterPushdown
