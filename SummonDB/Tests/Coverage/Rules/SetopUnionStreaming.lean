import SummonDB.Optimizer
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopUnionStreaming
open DAG Verification

private def rules := standardRules.filter (·.id == "setop.union-streaming")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def pred : Pred := .gt (.col 0) (.lit 0)
private def input : MultiRoot :=
  ⟨[.calc pred [.col 0] 0, .union true 0 0, .scan "nums"], [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "nums" then [[1], [.null], [3], [3]] else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["setop.union-streaming"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.union-streaming" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.union-streaming" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((streamUnionCalc.toPass "setop.union-streaming").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (streamUnionCalc.toPass "setop.union-streaming").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [[[1], [3], [3], [1], [3], [3]], [[1], [.null], [3], [3]],
      [[1], [3], [3], [1], [3], [3]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return costOK &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data == input.eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"setop.union-streaming", ``streamUnionCalc, ``sound, ``Optimizer.optimize, ``regression,
   "UNION ALL streaming over a calculated predicate with NULL, duplicate and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopUnionStreaming
