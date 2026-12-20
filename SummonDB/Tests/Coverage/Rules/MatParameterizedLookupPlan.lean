import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatParameterizedLookupPlan
open DAG Verification

private def rules := explorationRules.filter (·.id == "mat.parameterized-lookup-plan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def item : Node := .scan "orders"
private def bindOne : Graph :=
  [.correlate .semi (.eq (.col 0) (.col 1)) none 0 2,
   .project [.col 0] 0, item, .values [.number] [[4]]]

private def pushed : Node :=
  .filter ((Lineage.projection (identityExprs 1 ++ [.lit (.number 4)]))
    |>.predicate (.eq (.col 0) (.col 1))) 0

private def expectedPlan : Graph :=
  [pushed, .project [.col 0] 0, item, .values [.number] [[4]]]

private def input : MultiRoot := ⟨bindOne, [0, 2, 0]⟩

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number] else none

private def data : DB := fun name =>
  if name == "orders" then [[4], [.null], [4], [5]] else []

private def expectedRows : List Table := [[[4]], [.null], [4], [.null], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.parameterized-lookup-plan"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "mat.parameterized-lookup-plan" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.parameterized-lookup-plan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (lookupParam.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => lookupParam.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def nearMissRows : List Table := [[[1], [4]], [[4]]]

set_option maxDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem substitution :
    lookupParam.apply (tabulate rowWidthProperty.derive) 0
      (.correlate .semi (.eq (.col 0) (.col 1)) none 0 2) =
        .keep pushed ∧
    lookupParam.apply (tabulate rowWidthProperty.derive) 0
      (.correlate .semi (.eq (.col 0) (.col 1)) none 0 2) =
        .keep pushed ∧
    lookupParam.apply (tabulate rowWidthProperty.derive) 0
      (.correlate .semi (.eq (.col 2) (.col 1)) none 0 2) =
        .keep (.correlate .semi (.eq (.col 2) (.col 1)) none 0 2) := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == (⟨expectedPlan, input.roots⟩ : MultiRoot) else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := r.execute data (Execution.of (opt.stats.rows))
  return shape && costOK && rows == expectedRows &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step lookupParam input = ⟨expectedPlan, input.roots⟩ ∧
    (MultiRoot.step lookupParam input).validate sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard checkNearMiss (weights := [[1], [4]]) = false
#guard checkNearMiss (weights := []) = false

def evidence : Evidence :=
  ⟨"mat.parameterized-lookup-plan", ``lookupParam, ``sound, ``Optimizer.optimize, ``regression,
   "Parameterized semi-join bound to singleton parameter values, rewriting to a point predicate over a repeated root with shared scan, NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatParameterizedLookupPlan
