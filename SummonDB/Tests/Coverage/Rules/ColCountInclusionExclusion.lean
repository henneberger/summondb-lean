import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColCountInclusionExclusion
open DAG Verification

private def targetId : String := "col.count-inclusion-exclusion"

private def rules := explorationRules.filter (·.id == targetId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "orders" then some [.scalar .text, .number] else some [.number]

private def data : DB := fun name =>
  if name == "orders" then
    [["shipped", 1], ["shipped", .null], ["delivered", 2], ["delivered", 3], ["pending", 4]]
  else
    [[1], [.null], [4], [4], [5]]

private def outputSchema : Schema := [.number]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else [targetId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : targetId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    targetId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (countInclusionExclusion.run m).eval db = m.eval db) := by
  refine ⟨registered, ?_⟩
  intro m db
  exact countInclusionExclusion.preserves db m

theorem optimizer_schema :
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def disjointPlan : MultiRoot :=
  ⟨[.values outputSchema [] [], .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def densePlan : MultiRoot :=
  ⟨[.values outputSchema [] [], .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def expectedDisjoint : MultiRoot :=
  ⟨[.values outputSchema [], .scan "rhs"], [0, 1, 0]⟩

private def expectedDense : MultiRoot :=
  ⟨[.values outputSchema [], .scan "rhs"], [0, 1, 0]⟩

private def input (kind : DisjunctionKind) (strategy : Strategy) : MultiRoot :=
  match kind with
  | .disjoint => disjointPlan
  | .dense => densePlan

private def expected (kind : DisjunctionKind) : MultiRoot :=
  match kind with
  | .disjoint => expectedDisjoint
  | .dense => expectedDense

private def expectedRows (kind : DisjunctionKind) : Table :=
  match kind with
  | .disjoint => [[2]]
  | .dense => [[3]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression : MultiRoot.step countInclusionExclusion disjointPlan = expectedDisjoint ∧
    MultiRoot.step countInclusionExclusion densePlan = expectedDense ∧
    (MultiRoot.step countInclusionExclusion disjointPlan).validate sources =
      some [outputSchema, [.number]] ∧
    (MultiRoot.step countInclusionExclusion densePlan).validate sources =
      some [outputSchema, [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) (kind : DisjunctionKind) : Bool := Id.run do
  let some r := opt.optimize (request (input kind) strategy enabled) | return false
  let plan := if enabled then expected kind else input kind
  let rows := if enabled then expectedRows kind else kind.rows data
  let baseline := opt.objective (input kind)
  return r.plan == plan &&
    r.execute data == [rows] &&
    r.plan.validate sources == some [outputSchema, [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem nearMiss : countInclusionExclusion.match? disjointPlan = true ∧
    countInclusionExclusion.match? densePlan = true ∧
    countInclusionExclusion.match? ⟨[.scan "orders"], [0]⟩ = false ∧
    countInclusionExclusion.match? ⟨[.values [.number] [], .scan "orders"], [1]⟩ = false := by
  decide

#guard check .exact true .disjoint
#guard check (.bounded 1) true .disjoint
#guard check (.hep 1) true .disjoint
#guard check .exact false .disjoint
#guard check .exact true .dense
#guard check (.bounded 1) true .dense
#guard check (.hep 1) true .dense
#guard check .exact false .dense
#guard check .exact true .disjoint && check .exact true .dense
#guard (check .exact true .disjoint) != (check .exact false .disjoint)

def evidence : Evidence :=
  ⟨targetId, ``countInclusionExclusion, ``sound, ``Optimizer.optimize, ``regression,
   "COUNT(*) over mutually exclusive single-valued terms and dense two-predicate disjunctions via posting-count inclusion-exclusion, with shared scans, repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColCountInclusionExclusion
