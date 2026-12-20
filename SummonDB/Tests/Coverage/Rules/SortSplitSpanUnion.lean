import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortSplitSpanUnion
open DAG Verification

private def rule := standardRegistry.rules.find (·.id == "sort.split-span-union")

private def rules : List Rule :=
  standardRegistry.rules.filter (·.id == "sort.split-span-union")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "orders" then
    [[1, 10], [1, 30], [1, 20], [2, 5], [2, 25], [.null, 7], [2, 5], [3, 1]]
  else []

private def inPred : Pred :=
  .or (.or (.eq (.col 0) (.lit 1)) (.eq (.col 0) (.lit 2))) (.eq (.col 0) (.lit 3))

private def scan : Plan :=
  .union true 0 1

/-- Source plan: sort of `(a, b)` preceded by a split union of per-span projections. -/
private def before : Plan :=
  .sort [{ col := 0 }, { col := 1 }] 0 none 0

private def unionNode : Plan :=
  .union true 0 1

private def lhs : Plan := .project [.lit 1, .col 1] 2
private def rhs : Plan := .project [.lit 2, .col 1] 3

private def innerInput : MultiRoot :=
  ⟨[unionNode, lhs, rhs, .scan "orders"], [0, 2, 3]⟩

/-- The full plan with the sort whose leading key is the span column. -/
private def fullInput : MultiRoot :=
  ⟨[.sort [{col := 0}, {col := 1}] 0 none 0, unionNode, lhs, rhs, .scan "orders"],
    [0, 1, 3, 4]⟩

private def expectedUnion : Plan :=
  .union true 0 1

private def expectedLhs : Plan :=
  .sort [{col := 1}] 0 none 1

private def expectedRhs : Plan :=
  .sort [{col := 1}] 0 none 2

private def expectedPlan : MultiRoot :=
  ⟨[expectedUnion, expectedLhs, expectedRhs, lhs, rhs, .scan "orders"], [0, 1, 3, 4]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := fullInput, sources, strategy,
    disabled := if enabled then [] else ["sort.split-span-union"] }

private def expectedLhsRows : Table := [[10], [20], [30]]
private def expectedRhsRows : Table := [[5], [25]]
private def expectedRows : Table := [[10], [20], [30], [5], [25]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "sort.split-span-union" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem not_in_sortFamily_under_other_id :
    "sort.split-span-union" ∉ (standardRegistry.rules.filter (·.id == "sort.split-span")).map (·.id) := by
  decide

theorem sound :
    "sort.split-span-union" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Spans.splitSpanUnion.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (db : DB) (backend : Execution)
      (r : OptimizationResult opt q),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Spans.splitSpanUnion.preserves db m, ?_⟩
  intro q db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem span_semantics (db : DB) :
    (MultiRoot.step Spans.splitSpanUnion innerInput).eval db = innerInput.eval db := by
  exact Spans.splitSpanUnion.preserves db innerInput

theorem step_matches_registered :
    Spans.splitSpanUnion.apply fullInput 0 = .replace expectedPlan := by
  decide

theorem eq_guard :
    Spans.splitSpanUnion.apply fullInput 0 = .replace expectedPlan ∧
    (MultiRoot.step Spans.splitSpanUnion fullInput).roots = expectedPlan.roots := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expectedPlan else fullInput
  let baseline := opt.objective fullInput
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rows := if enabled then expectedRows else [[10], [30], [20], [5], [25], [7], [5], [1]]
  return r.plan == plan && costOK && r.execute data == [rows, (data "orders")] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number], [.number], [.number], [.number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    Spans.splitSpanUnion.apply fullInput 0 = .replace expectedPlan ∧
    (MultiRoot.step Spans.splitSpanUnion fullInput).validate sources =
      some [[.number], [.number], [.number], [.number], [.number], [.number, .number]] ∧
    expectedRows = [[10], [20], [30], [5], [25]] := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard
  match Spans.splitSpanUnion.apply fullInput 0 with
  | .replace out =>
    out.roots == [0, 1, 3, 4] &&
      out.nodes.length == 6 &&
      out.nodes.get? 1 == some (Plan.sort [{col := 1}] 0 none 1) &&
      out.nodes.get? 2 == some (Plan.sort [{col := 1}] 0 none 2)
  | _ => false

#guard
  match Spans.splitSpanUnion.apply fullInput 0 with
  | .replace out =>
    (match out.nodes.get? 1 with
     | some (.sort (_ :: _) 0 none _) => true
     | _ => false) &&
    (match out.nodes.get? 2 with
     | some (.sort (_ :: _) 0 none _) => true
     | _ => false)
  | _ => false

#guard
  (Spans.splitSpanUnion.apply fullInput 0) != .keep fullInput ∧
  (Spans.splitSpanUnion.apply ⟨[.sort [{col := 0}] 0 none 0, unionNode, lhs, rhs, .scan "orders"],
      [0, 1, 3, 4]⟩ 0) != .replace expectedPlan

def evidence : Evidence :=
  ⟨"sort.split-span-union", ``Spans.splitSpanUnion, ``sound, ``Optimizer.optimize, ``regression,
   "Multi-span index split into per-span UNION ALL branches with suffix-ordered local sorts"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortSplitSpanUnion
