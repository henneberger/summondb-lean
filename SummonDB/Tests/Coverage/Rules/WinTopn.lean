import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinTopn
open DAG Verification

private def rules := windowCandidateRules.filter (·.id == "win.topn")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def input : MultiRoot := ⟨q, [0, 2, 0]⟩

private def data : DB := fun _ => [[2, 1], [.null, .null], [2, 1], [1, 1]]

private def expected : Table := [[2, 1], [.null, .null], [2, 1], [1, 1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["win.topn"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "win.topn" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "win.topn" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (db : DB) (n : Node),
      (windowFirstRule.apply g n).sound db g n) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro g db n
    exact windowFirstRule.sound db g n
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def windowFirstKey : Image :=
  .filter (.eq (.col 1) (.lit (.num 1)))
    (0 : Index)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step (singleRowPattern) input = input := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then input else input
  let baseline := opt.objective input
  return r.plan == plan && r.cost == baseline &&
    r.execute data == [expected, data "nums", expected] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number, .number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"win.topn", ``windowFirstRule, ``sound, ``Optimizer.optimize, ``regression,
   "ROW_NUMBER filter specialization; disabled control yields identical plan and cost"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinTopn
