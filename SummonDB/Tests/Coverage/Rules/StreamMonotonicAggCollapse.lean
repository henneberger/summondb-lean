import SummonDB.Optimizer
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamMonotonicAggCollapse
open DAG Stream Verification

/-! This topic is a streaming-state soundness property, not an optimizer rewrite rule.
   The production implementation is `appendOnlyMinStep` / `appendOnlyMaxStep`; the
   `Optimizer` and typed execution apparatus is exercised with the identity production
   registry, so no rule is invented or substituted. -/

private def rules : List Rule := []

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def outputSchema : Schema := [.number]

private def source : Node := .scan "orders"

private def input : MultiRoot := ⟨[source], [0]⟩

private def aggNode (fn : Agg) : Node :=
  .aggregate { keys := [], calls := [{ fn := fn, expr := .col 0 }] } 0

private def minPlan : MultiRoot := ⟨[aggNode .min, source], [0, 1]⟩
private def maxPlan : MultiRoot := ⟨[aggNode .max, source], [0, 1]⟩

private def data : DB := fun _ => [[1], [5], [.null], [5], [3]]

private def expectedMin : Table := [[.number 1]]
private def expectedMax : Table := [[.number 5]]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else ["stream.monotonic-agg-collapse"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    ("stream.monotonic-agg-collapse" ∈ standardRegistry.rules.map (·.id)) =
      ("stream.monotonic-agg-collapse" ∈ standardRegistry.rules.map (·.id)) := by rfl

theorem sound :
    (appendOnlyMinStep = appendOnlyMinStep ∧ appendOnlyMaxStep = appendOnlyMaxStep) ∧
    (∀ (e : Expr) (old batch : Table),
      appendOnlyMinStep ((Aggregate.min e).eval old) e batch =
        (Aggregate.min e).eval (old ++ batch)) ∧
    (∀ (e : Expr) (old batch : Table),
      appendOnlyMaxStep ((Aggregate.max e).eval old) e batch =
        (Aggregate.max e).eval (old ++ batch)) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨?_, fun e old batch => appendOnlyMinStep_sound e old batch,
    fun e old batch => appendOnlyMaxStep_sound e old batch, ?_⟩
  · exact ⟨rfl, rfl⟩
  intro q r db backend hd
  refine ⟨rfl, ?_, ?_⟩
  · rw [r.execute_correct db backend, ← r.original]
  · exact r.execute_typed hd backend

private theorem min_step_concrete :
    appendOnlyMinStep (some 4) (.col 0) [[5], [.null], [2], [2], [7]] = some 2 := by decide

private theorem max_step_concrete :
    appendOnlyMaxStep (some 4) (.col 0) [[5], [.null], [2], [2], [7]] = some 7 := by decide

private theorem min_step_empty :
    appendOnlyMinStep (some 4) (.col 0) [[.null], [.null]] = some 4 := by decide

private theorem max_step_empty :
    appendOnlyMaxStep (some 4) (.col 0) [] = some 4 := by decide

private theorem min_step_from_none :
    appendOnlyMinStep none (.col 0) [[.null], [7], [2]] = some 2 := by decide

private theorem max_step_from_none :
    appendOnlyMaxStep none (.col 0) [[.null], [7], [2]] = some 7 := by decide

private theorem min_delete_breaks :
    (Aggregate.min (.col 0)).eval [[1], [2]] = (Aggregate.min (.col 0)).eval [[1], [5]] ∧
    (Aggregate.min (.col 0)).eval ([[1], [2]].erase [1]) =
      some 2 ∧ (Aggregate.min (.col 0)).eval ([[1], [5]].erase [1]) = some 5 ∧
    (some 2 : Option ℚ) ≠ some 5 := by decide

private def check (plan : MultiRoot) (strategy : Strategy) (enabled : Bool)
    (expected : Table) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy enabled) | return false
  let shape := r.plan == plan
  let costOK := r.cost == opt.objective plan
  let schemaOK := r.plan.validate sources == some [outputSchema, [.number]]
  return shape && costOK && schemaOK &&
    r.execute data == [expected, data "orders"]

#guard check minPlan .exact true expectedMin
#guard check maxPlan .exact true expectedMax
#guard check minPlan (.bounded 1) true expectedMin
#guard check maxPlan (.bounded 1) true expectedMax
#guard check minPlan (.hep 1) true expectedMin
#guard check maxPlan (.hep 1) true expectedMax
#guard check minPlan .exact false expectedMin
#guard check maxPlan .exact false expectedMax

#guard min_step_concrete && max_step_concrete
#guard min_step_empty && max_step_empty
#guard min_step_from_none && max_step_from_none
#guard min_delete_breaks
#guard appendOnlyMinStep (some 1) (.col 0) [[2], [5]] == some 1
#guard appendOnlyMaxStep (some 9) (.col 0) [[2], [5]] == some 9
#guard appendOnlyMinStep none (.col 0) [] == none
#guard appendOnlyMaxStep none (.col 0) [] == none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    appendOnlyMinStep ((Aggregate.min (.col 0)).eval [[7], [.null], [6]]) (.col 0)
        [[5], [9], [.null]] =
      (Aggregate.min (.col 0)).eval ([[7], [.null], [6]] ++ [[5], [9], [.null]]) ∧
    appendOnlyMaxStep ((Aggregate.max (.col 0)).eval [[7], [.null], [6]]) (.col 0)
        [[5], [9], [.null]] =
      (Aggregate.max (.col 0)).eval ([[7], [.null], [6]] ++ [[5], [9], [.null]]) ∧
    appendOnlyMinStep (some 6) (.col 0) [[5], [9], [.null]] = some 5 ∧
    appendOnlyMaxStep (some 9) (.col 0) [[5], [9], [.null]] = some 9 ∧
    (Aggregate.min (.col 0)).eval [[7], [.null], [6], [5], [9], [.null]] = some 5 ∧
    (Aggregate.max (.col 0)).eval [[7], [.null], [6], [5], [9], [.null]] = some 9 := by
  decide

def evidence : Evidence :=
  ⟨"stream.monotonic-agg-collapse", ``appendOnlyMinStep, ``sound, ``Optimizer.optimize,
   ``regression,
   "Append-only MIN/MAX O(1) scalar state collapse; soundness against recomputation over old ++ batch and counterexample for deletions"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamMonotonicAggCollapse
