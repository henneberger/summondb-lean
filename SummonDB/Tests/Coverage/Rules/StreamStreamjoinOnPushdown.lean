import SummonDB.Optimizer
import SummonDB.Rules.Stream.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamStreamjoinOnPushdown
open DAG Verification

private def ruleId : String := "stream.streamjoin-on-pushdown"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[1], [.null], [2], [2]]

private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 1)) 0, .scan "s"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Rules.Stream.onPushRule.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (Rules.Stream.onPushRule.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- The first key spans both inputs. The second belongs on the nested join.
-- The shared cross product must remain unchanged for its independent root.
private def nested : MultiRoot :=
  ⟨[.join .inner (.and (.eq (.col 1) (.col 2)) (.eq (.col 0) (.col 1))) 0 5,
    .join .inner (.const true) 0 2,
    .project [.col 0] 0, .scan "a", .project [.col 0] 0, .scan "b",
    .project [.col 0] 0, .scan "c"], [0,1,0]⟩

private def pushed := Rules.Stream.onPushPass.run nested
#guard pushed.graph.any fun | .join .inner (.eq (.col 0) (.col 1)) .. => true | _ => false
#guard pushed.validate sources == some [[.number,.number,.number],[.number,.number],[.number,.number,.number]]
#guard pushed.eval data == nested.eval data

def evidence : Evidence :=
  ⟨"stream.streamjoin-on-pushdown", ``Rules.Stream.onPushRule, ``sound, ``Optimizer.optimize, ``regression,
   "Streaming inner join ON conjunct pushed onto the left input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamStreamjoinOnPushdown
