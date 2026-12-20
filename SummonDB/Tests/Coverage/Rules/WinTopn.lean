import SummonDB.Rules.Window.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinTopn
open DAG Verification

private def rules := standardRules.filter (·.id == "win.topn")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def win : Window := { partitionBy := [0], order := [{ col := 1 }], functions := [.rowNumber] }

private def input : MultiRoot :=
  ⟨[.filter (.eq (.col 2) (.lit (.num 1))) 0, .window win 0, .scan "nums"],
   [0, 2, 0]⟩

private def data : DB := fun _ => [[2, 1], [.null, .null], [2, 1], [1, 1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["win.topn"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "win.topn" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "win.topn" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((windowFirstRule.toPass "win.topn").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (windowFirstRule.toPass "win.topn").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources =
      some [[.number, .number, .number], [.number, .number], [.number, .number, .number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return costOK &&
    r.execute data == input.eval data &&
    r.plan.validate sources ==
      some [[.number, .number, .number], [.number, .number], [.number, .number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"win.topn", ``windowFirstRule, ``sound, ``Optimizer.optimize, ``regression,
   "ROW_NUMBER = 1 filter specialization with shared scan and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinTopn
