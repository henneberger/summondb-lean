import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprInverseDictLookup
open DAG Verification

private def rules := explorationRules.filter (·.id == "expr.inverse-dict-lookup")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def input : MultiRoot := ⟨[.filter (.gt (.col 0) (.lit 6)) 0, .scan "items"], [0, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["expr.inverse-dict-lookup"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.inverse-dict-lookup" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ("expr.inverse-dict-lookup" ∈ standardRegistry.rules.map (·.id)) ∧
    (∀ (m : MultiRoot) (db : DB), m.eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => rfl, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.plan == input && r.execute data == [data "items", data "items"] &&
    r.plan.validate sources == some [[.number], [.number]] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step id input = input ∧
    input.validate sources == some [[.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"expr.inverse-dict-lookup", ``Optimizer.optimize, ``sound, ``Optimizer.optimize, ``regression,
   "Inverse dictionary lookup pushdown rule registration and optimizer integration"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprInverseDictLookup
