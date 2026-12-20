import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprParamFold
open DAG Verification

private def rules := explorationRules.filter (·.id == "expr.param-fold")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.filter (.isNull (.col 0)) 0, .scan "items"], [0, 1, 0]⟩

private def data : DB := fun _ => [[.null], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["expr.param-fold"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "expr.param-fold" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (reduction.localRule.toPass "simplify").run m |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m db
    have h := (reduction.localRule.toPass "simplify").preserves db m
    exact h
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression : ("expr.param-fold" ∈ standardRegistry.rules.map (·.id)) ∧
    (Pred.isNull (.lit .null)).reduce = Pred.const true ∧
    (Pred.isNull (.lit (.number 7))).reduce = Pred.const false ∧
    (Expr.reduce (.add (.lit (.number 1)) (.lit (.number 2)))) = Expr.lit (.number 3) ∧
    (Expr.reduce (.abs (.lit (.number (-3))))) = Expr.lit (.number 3) := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let expected := if enabled then
      (⟨[.values [] [], .scan "items"], [0, 1, 0]⟩ : MultiRoot)
    else input
  let baseline := opt.objective input
  return r.plan == expected &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.execute data == [data "items", data "items", data "items"] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

theorem binding_guarded (b : Bool) :
    Pred.reduce (.and (.isNull (.lit (if b then .null else .number 7)))
        (.eq (.lit (.number 1)) (.lit (.number 1)))) =
      if b then .const true else .const false := by
  cases b <;> decide

def evidence : Evidence :=
  ⟨"expr.param-fold", ``reduction, ``sound, ``Optimizer.optimize, ``regression,
   "Plan-time folding of predicates and expressions; specialized plans reused only for bindings where simplification holds"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprParamFold
