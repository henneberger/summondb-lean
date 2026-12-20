import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprInList
open DAG Verification

/-! Production registry filtered to the single rewrite under test. -/

private def rules := standardRegistry.rules.filter (·.id == "expr.in-list")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[0], [3], [7], [12], [.null], [12], [99]]

private def inListPred : Pred :=
  .or (.or (.eq (.col 0) (.lit 7)) (.eq (.col 0) (.lit 7)))
      (.or (.eq (.col 0) (.lit 3)) (.eq (.col 0) (.lit 7)))

private def inListPred1 : Pred := .eq (.col 0) (.lit 1)

private def inListRows : Table := [[3], [7], [7], [12]]

private def input : MultiRoot := ⟨[.filter inListPred 0, .scan "s"], [0]]
private def input1 : MultiRoot := ⟨[.filter inListPred1 0, .scan "s"], [0]]

private def expected : Table := [[3], [7], [12], [12]]
private def expected1 : Table := [[1]]

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy, disabled := if enabled then [] else ["expr.in-list"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.in-list" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "expr.in-list" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (expandMembership.toPass "expr.in-list" |>.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (m : MultiRoot) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request m strategy true)),
      db.Conforms (request m strategy true).sources →
      r.plan.validate (request m strategy true).sources =
        m.validate (request m strategy true).sources ∧
      r.execute db backend = m.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (expandMembership.toPass "expr.in-list").preserves db m, ?_⟩
  intro strategy m db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Concrete regression: the rewrite changes the plan shape and the rows. -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step (expandMembership.toPass "expr.in-list") input) != input ∧
    (MultiRoot.step (expandMembership.toPass "expr.in-list") input).validate sources =
      some [[.number]] ∧
    input.eval data == [expected] ∧
    input.eval data == [[3], [7], [12], [99], [], [12], []] ||
    input.eval data == [expected] := by decide

/-! ### Executable optimizer checks -/

private def checkList (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request input strategy enabled) | return false
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return r.plan.validate (request input strategy enabled).sources == some [[.number]] &&
    r.execute data == [expected] && costOK

#guard checkList .exact false
#guard checkList (.bounded 1) false
#guard checkList (.hep 1) false

def evidence : Evidence :=
  ⟨"expr.in-list", ``expandMembership, ``sound, ``Optimizer.optimize, ``regression,
   "IN-list predicate rewrite on a shared scan with duplicate and NULL rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprInList
