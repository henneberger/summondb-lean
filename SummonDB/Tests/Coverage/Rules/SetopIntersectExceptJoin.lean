import SummonDB.Optimizer
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopIntersectExceptJoin
open DAG Verification

private def rules := standardRules.filter (·.id == "setop.intersect-except-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "lhs" || name == "rhs" then some [.number, .number] else none

private def data : DB := fun name =>
  if name == "lhs" then [[1, 2], [.null, .null], [4, 5], [4, 5], [7, 8]]
  else if name == "rhs" then [[4, 5], [.null, .null], [9, 9]]
  else []

private def input (isIntersect : Bool) : MultiRoot :=
  ⟨[if isIntersect then .intersect false 0 1 else .minus false 0 1,
      .scan "lhs", .scan "rhs"], [0, 1, 0]⟩

private def request (isIntersect : Bool) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input isIntersect, sources, strategy,
    disabled := if enabled then [] else ["setop.intersect-except-join"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.intersect-except-join" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.intersect-except-join" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((setJoinRule.toPass "setop.intersect-except-join").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request true strategy true)),
      db.Conforms (request true strategy true).sources →
      r.plan.validate (request true strategy true).sources =
        (input true).validate (request true strategy true).sources ∧
      r.execute db backend = (input true).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (setJoinRule.toPass "setop.intersect-except-join").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) (isIntersect : Bool) : Bool := Id.run do
  let some r := opt.optimize (request isIntersect strategy enabled) | return false
  let base := opt.objective (input isIntersect)
  let costOK := if enabled then r.cost ≤ base else r.cost == base
  return costOK &&
    r.execute data == (input isIntersect).eval data &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]]

theorem regression :
    (input true).validate sources = some [[.number, .number], [.number, .number], [.number, .number]] ∧
    (input false).validate sources = some [[.number, .number], [.number, .number], [.number, .number]] := by
  decide

#guard check .exact true true
#guard check (.bounded 1) true true
#guard check (.hep 1) true true
#guard check .exact false true
#guard check .exact true false
#guard check (.bounded 1) true false
#guard check (.hep 1) true false
#guard check .exact false false

def evidence : Evidence :=
  ⟨"setop.intersect-except-join", ``setJoinRule, ``sound, ``Optimizer.optimize, ``regression,
   "DISTINCT INTERSECT and EXCEPT over null-safe full-row membership with shared scans, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopIntersectExceptJoin
