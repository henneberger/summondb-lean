import SummonDB.Optimizer
import SummonDB.Tests.Coverage.Projection
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggDistinctToGroupby
open DAG Verification

private def ruleId : String := "agg.distinct-to-groupby"

private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (distinctToGroupRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => distinctToGroupRule.sound db g n, ?_⟩
  intro q r db backend hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-! ### Concrete fixture: SELECT DISTINCT over a union-all of two shared scans -/

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "addrA" then [[1], [.null], [4], [4], [5]]
  else if name == "addrB" then [[4], [.null], [7]] else []

/-- The DISTINCT input: `UNION ALL(proj scan addrA, proj scan addrB)`, width 1. -/
private def input : MultiRoot :=
  ⟨[.union false 1 3, .project [.col 0] 2, .scan "addrA", .project [.col 0] 4, .scan "addrB"],
   [0, 0]⟩

/-- Expected output of the rule: an empty-call grouping over all columns, over the same union. -/
private def expected : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0, .union true 1 3, .project [.col 0] 2, .scan "addrA",
    .project [.col 0] 4, .scan "addrB"], [0, 0]⟩

/-- Independently specified result rows: deduplicated, NULL preserved. -/
private def expectedRows : Table := [[1], [.null], [4], [5], [7]]

/-- Independently specified baseline rows (with duplicates) before DISTINCT. -/
private def baselineRows : Table := [[1], [.null], [4], [4], [5], [4], [.null], [7]]

#guard (MultiRoot.step (distinctToGroupRule.toPass ruleId) input).eval data == [expectedRows]
#guard (MultiRoot.step (distinctToGroupRule.toPass ruleId) input).validate sources == some [[.number]]
#guard input.eval data == [baselineRows, baselineRows]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

/-- The node-local view of the rule, exposed for concrete step checks. -/
private def nodePass : Pass := distinctToGroupRule.toPass ruleId

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step nodePass input =
      ⟨[.aggregate (distinctGroup 1) 0, .union true 1 3, .project [.col 0] 2, .scan "addrA",
        .project [.col 0] 4, .scan "addrB"], [0]⟩ ∧
    (MultiRoot.step nodePass input).eval data = [expectedRows] ∧
    (MultiRoot.step nodePass input).validate sources = some [[.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let rows := if enabled then expectedRows else baselineRows
  let baseline := opt.objective input
  return r.plan == plan && r.execute data == [rows, rows] &&
    r.plan.validate sources == some [[.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

private def nearMisses : List MultiRoot :=
  [⟨[.union false 1 2, .project [.col 0] 3, .scan "addrA",
      .project [.col 0, .col 1] 4, .values [.number, .number] [[1, 1]]], [0]⟩,
   ⟨[.intersect false 1 2, .scan "addrA", .scan "addrB"], [0]⟩,
   ⟨[.minus false 1 2, .scan "addrA", .scan "addrB"], [0]⟩]

set_option maxHeartbeats 1000000 in
theorem nearMiss (m : MultiRoot) (h : m ∈ nearMisses) :
    MultiRoot.step nodePass m = m := by
  simp only [nearMisses, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> decide

def evidence : Evidence :=
  ⟨"agg.distinct-to-groupby", ``distinctToGroupRule, ``sound, ``Optimizer.optimize, ``regression,
   "UNION ALL input over shared scans with NULLs and duplicates: exact, bounded 1, hep 1, disabled and near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggDistinctToGroupby
