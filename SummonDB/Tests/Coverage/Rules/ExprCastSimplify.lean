import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprCastSimplify
open DAG Verification

private def rules := explorationRules.filter (·.id == "expr.cast-simplify")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.filter (.eq (.cast .bigint (.col 0)) (.lit (.num 10))), .scan "src"], [0, 1, 0]⟩

private def expected : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit (.num 10))), .scan "src"], [0, 1, 0]⟩

private def data : DB := fun _ => [[10], [.null], [11], [10]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["expr.cast-simplify"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.cast-simplify" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "expr.cast-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (DAG.simplify.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (DAG.simplify).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [data "src", data "src"] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : input.validate (fun _ => some [.number]) =
      some [[.number], [.number]] ∧
    expected.validate (fun _ => some [.number]) = some [[.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"expr.cast-simplify", ``Expr.reduce, ``sound, ``Optimizer.optimize, ``regression,
   "Cast on a column pushed to the comparison literal with NULL and duplicate rows in a scanned source"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprCastSimplify
