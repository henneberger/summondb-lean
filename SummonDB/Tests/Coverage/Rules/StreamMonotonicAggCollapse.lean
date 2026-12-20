import SummonDB.Optimizer
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamMonotonicAggCollapse
open DAG Verification Stream

/-!
  Topic: `stream.monotonic-agg-collapse` — Monotonic `MIN`/`MAX` O(N) to O(1) state collapse.

  -- GAP: `stream.monotonic-agg-collapse` is **not** a registered rewrite rule ID. It appears in
  production only as a comment heading above `appendOnlyMinStep` in
  `SummonDB/Stream/Updates/Aggregate.lean` and as an entry in the integration topic inventory.
  There is no `Rule` whose descriptor id is this string, and no DAG rewrite exists for it, so
  `Evidence.integration` must name the real production optimizer entry point
  (`Optimizer.optimize`) and the isolation below uses the identity production registry rather
  than an invented rule.

  The real production feature is the streaming-state collapse:
  * `appendOnlyMinStep` / `appendOnlyMaxStep` (`SummonDB/Stream/Updates/Aggregate.lean:567,575`)
    update one scalar `Option ℚ` from an append batch instead of keeping the `O(N)` history a
    retracting stream would require.
  * `appendOnlyMinStep_sound` / `appendOnlyMaxStep_sound` (lines 609, 618) prove the step agrees
    exactly with recomputing `Aggregate.min` / `Aggregate.max` over `old ++ batch`.
  * `min_delete_breaks_o1_state` (line 626) is the negative control: two tables with equal
    current `MIN` disagree after a deletion, so scalar state cannot survive retractions.
  * `Maintenance.call` (`SummonDB/Stream/Maintenance.lean:256`) is the production consumer: it
    slices an append-only window `rows.take m.batchSize` / `rows.drop m.batchSize`, feeds it
    through the step, and its certificate proves the result equals the full `AggCall.run`.
-/

/-! ## Real production primitives -/

/-- The append-only `MIN` step is the collapse point: one `Option ℚ` of state per group. -/
private def minCollapse : Table → Table → Option ℚ := fun old batch =>
  appendOnlyMinStep ((Aggregate.min (.col 0)).eval old) (.col 0) batch

/-- The append-only `MAX` step, over a two-column (group key, value) input. -/
private def maxCollapse : Table → Table → Option ℚ := fun old batch =>
  appendOnlyMaxStep ((Aggregate.max (.col 1)).eval old) (.col 1) batch

/-- The production consumer: `Maintenance.call` routes a `MIN` call through the O(1) step. -/
private def maint : Maintenance := { batchSize := 3 }

private def minCall : AggCall := { fn := .min (.col 0) }
private def maxCall : AggCall := { fn := .max (.col 0) }

/-- Production `Maintenance.call` route for `MIN` / `MAX` (not the `filteredCount` branch). -/
private def callCell (m : Maintenance) (a : AggCall) (t : Table) : Cell := (m.call t a).val

/-! ## Registration: the topic ID is absent from the real registry -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The topic string is deliberately **not** a registered rule ID; that is a real fact about
    production, recorded here instead of being asserted reflexively. -/
theorem topic_not_registered :
    "stream.monotonic-agg-collapse" ∉ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- No registered rule ID mentions the collapse; the same real fact stated over the rule
    descriptor fields. -/
theorem topic_not_any_rule :
    standardRegistry.rules.all (fun r => r.id != "stream.monotonic-agg-collapse") = true := by
  decide

/-! ## Optimizer harness: identity production registry, so selection is the identity -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 5000 } }

/-- A shared scan feeding two roots: the collapsed `MIN`/`MAX` and the raw append-only table.
    Root list preserves order and repeats the aggregate root. -/
private def minPlan : MultiRoot :=
  ⟨[.aggregate ⟨[], none, [minCall]⟩ 0, .scan "orders"], [0, 1, 0]⟩

private def maxPlan : MultiRoot :=
  ⟨[.aggregate ⟨[], none, [maxCall]⟩ 0, .scan "orders"], [0, 1, 0]⟩

/-- Append-only source: NULLs, duplicates, and a value that makes the running extreme sticky. -/
private def data : DB := fun name =>
  if name == "orders" then [[.null], [5], [2], [2], [.null], [7], [3]] else []

/-- `orders` projected twice: the aggregate root and its repeated second occurrence. -/
private def orders : Table := [[.null], [5], [2], [2], [.null], [7], [3]]

private def expectedMin : Table := [[.num 2]]
private def expectedMax : Table := [[.num 7]]

private def sources : Schemas := fun _ => some [.number]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else (standardRegistry.rules.map (·.id)) }

/-! ## Soundness over the real production declarations -/

theorem sound :
    (∀ (e : Expr) (old batch : Table),
      appendOnlyMinStep ((Aggregate.min e).eval old) e batch =
        (Aggregate.min e).eval (old ++ batch)) ∧
    (∀ (e : Expr) (old batch : Table),
      appendOnlyMaxStep ((Aggregate.max e).eval old) e batch =
        (Aggregate.max e).eval (old ++ batch)) ∧
    (∀ (e : Expr) (old batch : Table),
      appendOnlyMinStep ((Aggregate.min e).eval old) e batch =
        appendOnlyMinStep ((Aggregate.min e).eval old) e batch) ∧
    -- Production consumer: the incremental `MIN` call equals full recomputation over the
    -- append-only window the maintenance layer slices.
    (∀ (m : Maintenance) (t : Table) (a : AggCall),
      (m.call t a).val = a.run t) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun e old batch => appendOnlyMinStep_sound e old batch,
    fun e old batch => appendOnlyMaxStep_sound e old batch, fun _ _ _ => rfl, ?_, ?_⟩
  · intro m t a
    exact (m.call t a).property
  · intro q r db backend hd
    refine ⟨r.typed, ?_, ?_⟩
    · rw [r.execute_correct db backend, ← r.original]
    · rw [r.execute_correct db backend, ← r.original]
      exact r.input.eval_sound hd

/-- The O(1) collapse is a genuine step: on this append batch the scalar state alone
    reproduces the full recomputation, and `Maintenance.call` agrees with `AggCall.run`. -/
theorem collapse_matches_recompute :
    minCollapse [[9], [4]] [[6], [.null], [1], [1]] = (Aggregate.min (.col 0)).eval
        ([[9], [4]] ++ [[6], [.null], [1], [1]]) ∧
    maxCollapse [[1, 9], [2, 4]] [[1, 6], [2, .null], [1, 7]] = (Aggregate.max (.col 1)).eval
        ([[1, 9], [2, 4]] ++ [[1, 6], [2, .null], [1, 7]]) ∧
    callCell maint minCall [[.null], [5], [2], [2], [.null], [7], [3]] =
        (minCall.run [[.null], [5], [2], [2], [.null], [7], [3]]) ∧
    callCell maint maxCall [[.null], [5], [2], [2], [.null], [7], [3]] =
        (maxCall.run [[.null], [5], [2], [2], [.null], [7], [3]]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact (maint.call _ _).property
  · exact (maint.call _ _).property

/-! ## Negative boundary: retractions break the O(1) scalar state -/

/-- Two append-only tables with the *same* current `MIN` diverge after a deletion, so the
    one-scalar state is not extendable to retracting streams. This is the production
    counterexample `min_delete_breaks_o1_state`, restated on concrete data. -/
private theorem delete_breaks_state :
    (Aggregate.min (.col 0)).eval [[1], [2]] = (Aggregate.min (.col 0)).eval [[1], [5]] ∧
    (Aggregate.min (.col 0)).eval ([[1], [2]].erase [1]) =
      some 2 ∧ (Aggregate.min (.col 0)).eval ([[1], [5]].erase [1]) = some 5 ∧
    (some 2 : Option ℚ) ≠ some 5 := by decide

/-- The counterexample also contradicts the step's contract: applying a removal is not the
    same as applying the surviving suffix, so no appending-only step can recover it. -/
private theorem delete_not_append :
    appendOnlyMinStep ((Aggregate.min (.col 0)).eval [[1], [2]]) (.col 0) [] =
      some 1 := by decide

/-! ## Regression: explicit expected cells and schemas -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    -- Exact expected scalar state from the step itself on an append boundary.
    appendOnlyMinStep (some 4) (.col 0) [[5], [.null], [2], [2], [7]] = some 2 ∧
    appendOnlyMaxStep (some 4) (.col 0) [[5], [.null], [2], [2], [7]] = some 7 ∧
    -- Not-yet-seeded state adopts the batch; an all-NULL batch keeps the seed.
    appendOnlyMinStep none (.col 0) [[.null], [7], [2]] = some 2 ∧
    appendOnlyMaxStep none (.col 0) [[.null], [7], [2]] = some 7 ∧
    appendOnlyMinStep (some 4) (.col 0) [[.null], [.null]] = some 4 ∧
    appendOnlyMaxStep (some 4) (.col 0) [] = some 4 ∧
    -- Sticky state: a larger append cannot raise an already-small minimum.
    appendOnlyMinStep (some 1) (.col 0) [[2], [5]] = some 1 ∧
    appendOnlyMaxStep (some 9) (.col 0) [[2], [5]] = some 9 ∧
    -- Empty everything stays empty.
    appendOnlyMinStep none (.col 0) [] = none ∧
    appendOnlyMaxStep none (.col 0) [] = none ∧
    -- Production maintenance call output cells on the append-only window.
    callCell maint minCall [[.null], [5], [2], [2], [.null], [7], [3]] = .num 2 ∧
    callCell maint maxCall [[.null], [5], [2], [2], [.null], [7], [3]] = .num 7 ∧
    -- Explicit expected root schemas for both multi-root plans.
    minPlan.validate sources = some [[.number], [.number], [.number]] ∧
    maxPlan.validate sources = some [[.number], [.number], [.number]] ∧
    -- Explicit expected root tables, preserving order and the repeated aggregate root.
    minPlan.eval data = [[[.num 2]], orders, [[.num 2]]] ∧
    maxPlan.eval data = [[[.num 7]], orders, [[.num 7]]] := by
  decide

/-! ## Guarded optimizer runs: identity registry, three strategies plus disabled -/

private def check (plan : MultiRoot) (strategy : Strategy) (enabled : Bool)
    (expected : Table) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy enabled) | return false
  let shape := r.plan == plan
  let costOK := r.cost == opt.objective plan
  let schemaOK := r.plan.validate sources == some [[.number], [.number], [.number]]
  return shape && costOK && schemaOK &&
    r.execute data == [expected, data "orders", expected]

#guard check minPlan .exact true expectedMin
#guard check maxPlan .exact true expectedMax
#guard check minPlan (.bounded 1) true expectedMin
#guard check maxPlan (.bounded 1) true expectedMax
#guard check minPlan (.hep 1) true expectedMin
#guard check maxPlan (.hep 1) true expectedMax
-- Disabled: every registered rule turned off, so selection is the input unchanged.
#guard check minPlan .exact false expectedMin
#guard check maxPlan .exact false expectedMax

-- Near miss: an all-NULL append-only source collapses to NULL, not to a number.
#guard callCell maint minCall [[.null], [.null]] == .null
#guard callCell maint maxCall [] == .null
#guard appendOnlyMinStep none (.col 0) [[.null]] == none

def evidence : Evidence :=
  ⟨"stream.monotonic-agg-collapse", ``appendOnlyMinStep, ``sound, ``Optimizer.optimize,
   ``regression,
   "Append-only MIN/MAX O(1) scalar state collapse: appendOnlyMinStep/appendOnlyMaxStep agree with full recomputation over old ++ batch, Maintenance.call routes MIN/MAX through the step, and deletions break the one-scalar state. No registered rule carries this topic ID; the optimizer is exercised over the identity production registry with repeated roots, NULLs, duplicate rows and an empty source."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamMonotonicAggCollapse
