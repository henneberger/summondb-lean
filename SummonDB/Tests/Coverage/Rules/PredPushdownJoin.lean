import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.PredPushdownJoin
open DAG Verification Optimizer

private def rules := explorationRules.filter (·.id == "pred.pushdown-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def p : Pred := .gt (.col 0) (.lit 1)
private def q : Pred := .eq (.col 0) (.col 1)

private def sources : Schemas := fun _ => some [.number]

-- filter over a semi join, with a repeated filter root and a shared left-scan root
private def input : MultiRoot :=
  ⟨[.filter p 0, .join .semi q 0 1, .scan "lhs", .scan "rhs"], [0, 0, 2]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["pred.pushdown-join"] }

private def pushed : MultiRoot :=
  ⟨[.join .semi q 0 3, .filter p 1, .values [] [], .scan "lhs", .scan "rhs"], [0, 0, 3]⟩

private def data : DB := fun name =>
  if name == "lhs" then [[1], [4], [.null], [4], [5]]
  else [[1], [4], [.null], [4]]

private def expected : Table := [[4], [4], [5]]

private def outputSchema : Schema := [.number]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "pred.pushdown-join" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "pred.pushdown-join" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (filterThroughExistence.expand.toPass "pred.pushdown-join" |>.run m).eval db = m.eval db) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, fun m db => filterThroughExistence.expand.toPass "pred.pushdown-join" |>.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (filterThroughExistence.expand.toPass "pred.pushdown-join") input = pushed ∧
    pushed.validate sources = some [outputSchema, outputSchema, outputSchema] ∧
    pushed.eval data = [expected, expected, data "lhs"] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then pushed else input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return r.plan == plan &&
    r.execute data == [expected, expected, data "lhs"] &&
    r.plan.validate sources == some [outputSchema, outputSchema, outputSchema] &&
    costOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some p0 := CertifiedPlan.check sources input | return false
  let some r := opt.optimize (request .exact true) | return false
  let xs := enumerate (Candidate.steps opt (request .exact true) r.input)
    (Candidate.initial opt (request .exact true) r.input)
  return r.certificate.complete && xs.contains r.selected &&
    xs.all fun y => r.cost ≤ y.price

def evidence : Evidence :=
  ⟨"pred.pushdown-join", ``filterThroughExistence, ``sound, ``Optimizer.optimize, ``regression,
   "Left filter pushed into the existence join input over shared scans with repeated roots, NULL and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPushdownJoin
