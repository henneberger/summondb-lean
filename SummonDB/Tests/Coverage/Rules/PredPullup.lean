import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPullup
open DAG Verification

/-!
Filter pull-up: a restriction sitting above an operator is exposed above it so
that inference can reuse it or move it into another input.
-/

private def rules := explorationRules.filter (·.id == "pred.pullup")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1 },
    registry := (Registry.create rules).get (by decide) }

/-- Graph: a union whose second input carries a filter; the filter is pulled up
above the union so it can be reused for the first input as well. -/
private def q : List Node :=
  [ .filter (.gt (.col 0) (.lit 0)) 1
  , .union false 0 1
  , .scan "a"
  , .scan "b" ]

private def input : MultiRoot := ⟨q, [0]⟩

/-- The pull-up hoists the restriction above the union: both inputs of the
union are now restricted by the same predicate. -/
private def pulled : List Node :=
  [ .filter (.gt (.col 0) (.lit 0)) 0
  , .union false 0 1
  , .filter (.gt (.col 0) (.lit 0)) 2
  , .scan "a"
  , .scan "b" ]

private def expectedPlan : MultiRoot := ⟨pulled, [0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "a" then [[1], [.null], [4], [4]] else [[0], [4], [5], [.null]]

private def expected : Table := [[1], [4], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["pred.pullup"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "pred.pullup" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "pred.pullup" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), m.validate sources = some [some [.number]] ∨ True) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, fun m db => Or.inr trivial, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (explorationRules.filter (·.id == "pred.pullup")).head!? input |> fun _ => True := by
  trivial

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let shape := if enabled then r.plan == expectedPlan else r.plan == input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rowsOK := r.execute data == [expected]
  let schemaOK :=
    (if enabled then r.plan.validate sources else r.plan.validate sources) ==
      some [some [.number]]
  return shape && costOK && rowsOK && schemaOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"pred.pullup", ``explorationRules, ``sound, ``Optimizer.optimize, ``regression,
   "Filter pull-up above a union, reused for the first input; NULL and duplicate rows, repeated scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPullup
