import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggEager
open DAG Verification

private def rules := aggregateRules.filter (·.id == "agg.eager")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "nums" then some [.number] else some [.number]

private def data : DB := fun name =>
  if name == "nums" then [[1], [2], [2], [.null], [4]] else []

private def semiInput : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0,
    .join .semi (.eq (.col 0) (.col 1)) 0 1,
    .project [.col 0] 0,
    .scan "nums"], [0, 3, 0]⟩

private def antiInput : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0,
    .join .anti (.eq (.col 0) (.col 1)) 0 1,
    .project [.col 0] 0,
    .scan "nums"], [0, 3, 0]⟩

private def innerInput : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0,
    .join .inner (.eq (.col 0) (.col 1)) 0 1,
    .project [.col 0] 0,
    .scan "nums"], [0, 3, 0]⟩

private def semiExpected : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 0 2,
    .aggregate (distinctGroup 1) 0,
    .project [.col 0] 0,
    .scan "nums"], [0, 3, 0]⟩

private def antiExpected : MultiRoot :=
  ⟨[.join .anti (.eq (.col 0) (.col 1)) 0 2,
    .aggregate (distinctGroup 1) 0,
    .project [.col 0] 0,
    .scan "nums"], [0, 3, 0]⟩

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["agg.eager"] }

set_option maxRecDepth 8192 in
theorem registered : "agg.eager" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.eager" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (g : Graph) (n : Nat) (db : DB),
      (eagerDistinctRule.apply g n).exec db = Node.exec db g n) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m g n db
    exact eagerDistinctRule.sound db g n
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) (m : MultiRoot)
    (expectedPlan : MultiRoot) (rows : Table) : Bool := Id.run do
  let some r := opt.optimize (request m strategy enabled) | return false
  let plan := if enabled then expectedPlan else m
  let baseline := opt.objective m
  return r.plan == plan && r.execute data == [rows, [], rows] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    MultiRoot.step eagerDistinctRule semiInput = semiExpected ∧
    MultiRoot.step eagerDistinctRule antiInput = antiExpected ∧
    MultiRoot.step eagerDistinctRule innerInput = innerInput ∧
    semiExpected.validate sources = some [[.number], [.number], [.number]] ∧
    antiExpected.validate sources = some [[.number], [.number], [.number]] ∧
    innerInput.validate sources = some [[.number], [.number], [.number]] := by decide

#guard check .exact true semiInput semiExpected [[1], [2], [4]]
#guard check (.bounded 1) true semiInput semiExpected [[1], [2], [4]]
#guard check (.hep 1) true semiInput semiExpected [[1], [2], [4]]
#guard check .exact false semiInput semiInput [[1], [2], [4]]
#guard check .exact true antiInput antiExpected [[.null]]
#guard check .exact true innerInput innerInput [[1], [2], [2], [4]]

#guard MultiRoot.step eagerDistinctRule
    ⟨[.aggregate (distinctGroup 1) 0, .join .semi (.eq (.col 0) (.col 1)) 0 1,
      .scan "nums"], [0, 1, 0]⟩ ==
    ⟨[.aggregate (distinctGroup 1) 0, .join .semi (.eq (.col 0) (.col 1)) 0 1,
      .scan "nums"], [0, 1, 0]⟩

#guard MultiRoot.step eagerDistinctRule
    ⟨[.aggregate (distinctGroup 1) 0, .join .semi (.eq (.col 0) (.col 1)) 0 1,
      .values [] [], .scan "nums", .scan "nums"], [0, 3, 0]⟩ ==
    ⟨[.aggregate (distinctGroup 1) 0, .join .semi (.eq (.col 0) (.col 1)) 0 1,
      .values [] [], .scan "nums", .scan "nums"], [0, 3, 0]⟩

def evidence : Evidence :=
  ⟨"agg.eager", ``eagerDistinctRule, ``sound, ``Optimizer.optimize, ``regression,
   "Push full-row key-only grouping below a semi or anti join with shared scan roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggEager
