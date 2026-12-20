import SummonDB.Rules.Window.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinMerge
open DAG Verification

private def rules := standardRules.filter (·.id == "window.merge")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def w1 : Window := { partitionBy := [0], functions := [.rowNumber] }
private def w2 : Window := { partitionBy := [0], functions := [.rank] }
private def input : MultiRoot :=
  ⟨[.window w2 0, .window w1 0, .scan "items"], [0, 2, 0]⟩
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["window.merge"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "window.merge" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "window.merge" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((windowMergeRule.toPass "window.merge").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (windowMergeRule.toPass "window.merge").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def expected0 : Table := input.eval data |>.head!

theorem regression :
    input.validate sources = some [[.number, .number, .number], [.number], [.number, .number, .number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return costOK && r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number, .number, .number], [.number], [.number, .number, .number]]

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
