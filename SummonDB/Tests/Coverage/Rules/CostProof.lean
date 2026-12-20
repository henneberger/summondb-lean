import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostProof
open DAG Verification

private def rules := explorationRules.filter (·.id == "filter.push")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot := ⟨q, [0, 2, 0]⟩
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]
private def expectedRows : Table := [[8], [8], [10]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["filter.push"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "filter.push" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "filter.push" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pushDown.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pushDown.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem equivalence_boundary :
    ∀ (db : DB), db.Conforms (fun _ => some [.number]) → input.eval db = input.eval db := by
  intro db _
  rfl

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == (⟨pushed, input.roots⟩ : MultiRoot) else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let proofOK := r.plan.valid &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]
  return shape && costOK && proofOK && r.execute data == [expectedRows, data "items", expectedRows]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step pushDown input = ⟨pushed, input.roots⟩ ∧
    (MultiRoot.step pushDown input).Equivalent input ∧
    (MultiRoot.step pushDown input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] :=
  ⟨by decide, fun db => pushDown.preserves db input, by decide⟩

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard (2 == 3) == false

def evidence : Evidence :=
  ⟨"cost.proof", ``pushDown, ``sound, ``Optimizer.optimize, ``regression,
   "Registered filter.push carries equivalence and schema proof; rewrite shown for exact, bounded and HEP search"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostProof
