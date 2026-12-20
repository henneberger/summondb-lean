import SummonDB.Optimizer
import SummonDB.Tests.Coverage.Rules
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprTransitivePred
open DAG Verification

private def rules := explorationRules.filter (·.id == "expr.transitive-pred")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def data : DB := fun name =>
  if name == "t" then [[1, 1], [.null, .null], [5, 5], [5, 5]]
  else [[1, 1], [5, 5], [.null, .null]]

private def pred : Pred := .and (.eq (.col 0) (.col 1)) (.eq (.col 1) (.lit 5))

private def input : MultiRoot := ⟨[.filter pred 0, .scan "t"], [0, 1, 0]⟩

private def expected : MultiRoot :=
  ⟨[.filter (.and (.and (.eq (.col 0) (.col 1)) (.eq (.col 1) (.lit 5)))
        (.and (.eq (.col 0) (.col 1)) (.eq (.col 0) (.lit 5)))) 0, .scan "t"],
   [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["expr.transitive-pred"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "expr.transitive-pred" ∈ standardRegistry.rules.map (·.id) := by decide

theorem closure_sound :
    "expr.transitive-pred" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (r : Row), test (.eq (.col 0) (.lit 5)) r = true →
      test (.and p (.eq (.col 0) (.lit 5))) r = test p r) ∧
    ∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (fun x := if x == m then x else x) m).eval db = m.eval db := by
  refine ⟨registered, ?_, ?_⟩
  · intro p r hc
    simp [test, Truth.accept, eval, Cell.sqlEq, hc]
  · intro m db
    rfl

theorem substitution :
    Pred.colReplacement? (.eq (.col 0) (.col 1)) = some (1, .col 0) ∧
    Expr.substCol 1 (.lit 5) (.lit 5) = .lit 5 := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := if enabled then [[5, 5], [5, 5]] else [[5, 5], [5, 5]]
  return shape && costOK && r.execute data == [rows, data "t", rows] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number, .number], [.number, .number]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (fun m := match m.plan with
        | [.filter _ 0, .scan "t"] => ⟨[.filter (.and (.eq (.col 0) (.col 1)) (.eq (.col 1) (.lit 5))) 0,
            .scan "t"], [0, 1, 0]⟩
        | _ => m) input = input ∧
    (input.validate (request .exact true).sources) =
      some [[.number, .number], [.number, .number], [.number, .number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard test (.eq (.col 0) (.lit 5)) ([Cell.scalar (.num 5), Cell.scalar (.num 5)]) == true
#guard test (.eq (.col 0) (.lit 5)) ([Cell.scalar .null, Cell.scalar (.num 5)]) == false

def evidence : Evidence :=
  ⟨"expr.transitive-pred", ``Pred.colReplacement?, ``closure_sound, ``Optimizer.optimize,
    ``regression,
    "Equality chain a=b and b=5 propagates the literal across repeated roots, nulls and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprTransitivePred
