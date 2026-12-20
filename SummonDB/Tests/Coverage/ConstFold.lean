import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ConstFold
open DAG Verification

private def rules := normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.add (.lit 2) (.lit 3))) 0, .scan "items"], [0, 1, 0]⟩

private def simplified : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 5)) 0, .scan "items"], [0, 1, 0]⟩

private def data : DB := fun _ => [[1], [.null], [5], [6], [6], [9]]

private def expected : Table := [[6], [6], [9]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan := plan, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["scalar.normalize"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "scalar.normalize" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (scalarNormalize.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => scalarNormalize.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate (request .exact true).sources =
      some [[.number], [.number], [.number]] ∧
    simplified.validate (request .exact true).sources =
      some [[.number], [.number], [.number]] ∧
    ∀ (a b : Cell) (r : Row),
      (Expr.add (.lit a) (.lit b)).reduce.eval r =
        (Expr.add (.lit a) (.lit b)).eval r := by
  refine ⟨by decide, by decide, ?_⟩
  intro a b r
  exact Expr.reduce_eval r (.add (.lit a) (.lit b))

private def check (strategy : Strategy) (enabled : Bool) (plan : MultiRoot)
    (want : MultiRoot) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled plan) | return false
  let shape := if enabled then r.plan == want else r.plan == plan
  let costOK := if enabled then r.cost <= opt.objective plan else r.cost == opt.objective plan
  return shape && costOK && r.execute data == [expected, data "items", expected] &&
    r.plan.validate (request strategy enabled plan).sources ==
      some [[.number], [.number], [.number]]

#guard MultiRoot.step scalarNormalize input == simplified
#guard MultiRoot.step scalarNormalize simplified == simplified
#guard (MultiRoot.step scalarNormalize input).validate (request .exact true).sources ==
    some [[.number], [.number], [.number]]

#guard check .exact true input simplified
#guard check (.bounded 1) true input simplified
#guard check (.hep 1) true input simplified
#guard check .exact false input input
#guard check .exact true simplified simplified

def evidence : Evidence :=
  ⟨"expr.const-fold", ``Expr.reduce, ``sound, ``Optimizer.optimize, ``regression,
   "Scalar normalization folds literal addition in a multi-root filter/scan plan with duplicate roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ConstFold
