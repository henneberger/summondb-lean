import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinMerge
open DAG Verification

private def rules := explorationRules.filter (·.id == "win.to-agg")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot := ⟨q, [0, 0]⟩
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]
private def expected : Table := [[20], [20], [30]]
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["win.to-agg"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "window.merge" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "window.merge" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (windowMergeRule.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (windowToAgg.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => windowMergeRule.derive.run_expansion_sound db m,
    fun m db => windowToAggRule.derive.run_expansion_sound db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == (⟨pushed, input.roots⟩ : MultiRoot) else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected, data ["items"], expected] &&
    r.plan.validate (request strategy enabled).sources == some [[.number],[.number],[.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step windowMergeRule input = ⟨pushed, input.roots⟩ ∧
    (MultiRoot.step windowMergeRule input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"win.merge", ``windowMergeRule, ``sound, ``Optimizer.optimize, ``regression,
   "Merges compatible windows with shared partition and ordering specs, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinMerge
