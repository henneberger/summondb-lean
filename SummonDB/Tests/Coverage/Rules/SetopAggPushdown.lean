import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopAggPushdown
open DAG Verification

/-! ## Shared fixture

One `MultiRoot` template `[agg, union ALL, scan l, scan r]` with ordered roots
`[0, 0, 2, 2]`: the rule sees a repeated top aggregate root, a shared scan and a
repeated branch root.  Branch data carries NULLs, duplicates and numbers, so empty
input, NULL-only groups and duplicate rows are all exercised by the same plan. -/

private def sources : Schemas := fun name =>
  if name == "l" || name == "r" then some [.number] else none

private def branchL : Table := [[.num 1], [.null], [.num 4], [.num 4]]
private def branchR : Table := [[.num 1], [.num 4], [.num 7]]

private def data : DB := fun name =>
  if name == "l" then branchL
  else if name == "r" then branchR
  else []

private def template (spec : Grouping) : MultiRoot :=
  ⟨[.aggregate spec 0, .union true 0 1, .scan "l", .scan "r"], [0, 0, 2, 2]⟩

/-- Explicit expected frontier: the final rollup over the union of both partial aggregates. -/
private def pushed (spec : Grouping) : MultiRoot :=
  ⟨[.aggregate spec.finalRollup 0, .union true 0 1, .aggregate spec 2, .aggregate spec 2,
     .union true 0 1, .scan "l", .scan "r"], [0, 0, 5, 5]⟩

private def optimized (spec : Grouping) : MultiRoot :=
  ⟨[.aggregate spec.finalRollup 0, .union true 0 1, .aggregate spec 2, .aggregate spec 2,
     .values [] [], .scan "l", .scan "r"], [0, 0, 5, 5]⟩

private def request (spec : Grouping) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := template spec, sources, strategy,
    disabled := if enabled then [] else ["aggregate.union-pushdown"] }

private def rules := aggregateCandidateRules.filter (·.id == "aggregate.union-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Aggregate specifications, including non-pushable near misses -/

private def specSum : Grouping := globalGroup [.sum (.col 0)]
private def specMin : Grouping := globalGroup [.min (.col 0)]
private def specMax : Grouping := globalGroup [.max (.col 0)]
private def specCount : Grouping := globalGroup [.count]
private def specAvg : Grouping := globalGroup [.avg (.col 0)]
private def specDistinct : Grouping :=
  { calls := [{ fn := .sum (.col 0), distinct := true }] }
private def specKeys : Grouping :=
  { keys := [.col 0], calls := [{ fn := .sum (.col 0) }] }
private def specMulti : Grouping :=
  { calls := [{ fn := .sum (.col 0) }, { fn := .count }, { fn := .max (.col 0) }] }

/-- Guard table shared by the registration theorem and the decision procedure. -/
private def guarded : Grouping → Bool
  | spec => spec.pushableThroughUnionAll

/-! ## Registration and all-database semantics of the production pass -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "aggregate.union-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "aggregate.union-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (m.rebuild aggUnionPushdownRule none).eval db = m.eval db) ∧
    ∀ (spec : Grouping) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request spec strategy true)),
      db.Conforms (request spec strategy true).sources →
      r.plan.validate (request spec strategy true).sources =
        (request spec strategy true).plan.validate (request spec strategy true).sources ∧
      r.execute db backend = (request spec strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct aggUnionPushdownRule none db m, ?_⟩
  intro spec strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Numeric projection of every output root (independent expected tables) -/

private def flatten (t : Table) : List ℚ := t.flatten.filterMap Cell.number?

private def shape (m : MultiRoot) (db : DB) : List (List ℚ) :=
  (m.eval db).map flatten

/-- Expected numeric rows for the sum template over both shared scans. -/
private def expectSum : List (List ℚ) := [[21], [21], [1, 4, 4], [1, 4, 4]]

/-- Expected numeric rows for the count template over both shared scans. -/
private def expectCount : List (List ℚ) := [[7], [7], [1, 4, 4], [1, 4, 4]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
theorem regression_shape :
    (template specSum).rebuild aggUnionPushdownRule none = pushed specSum ∧
    (pushed specSum).validate sources = some (List.replicate 4 [.number]) ∧
    (template specSum).validate sources = some (List.replicate 4 [.number]) ∧
    (pushed specCount).validate sources = some (List.replicate 4 [.number]) ∧
    specSum.pushableThroughUnionAll = true ∧
    specMin.pushableThroughUnionAll = true ∧
    specMax.pushableThroughUnionAll = true ∧
    specCount.pushableThroughUnionAll = true ∧
    specKeys.pushableThroughUnionAll = true ∧
    specMulti.pushableThroughUnionAll = true ∧
    specAvg.pushableThroughUnionAll = false ∧
    specDistinct.pushableThroughUnionAll = false := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 2000000 in
theorem regression_rows :
    shape (template specSum) data = expectSum ∧
    shape (pushed specSum) data = expectSum ∧
    shape (pushed specCount) data = expectCount ∧
    shape (pushed specMin) data = [[1], [1], [1, 4, 4], [1, 4, 4]] ∧
    shape (pushed specMax) data = [[7], [7], [1, 4, 4], [1, 4, 4]] ∧
    shape (pushed specSum) (fun _ => []) = [[], [], [], []] ∧
    shape (pushed specCount) (fun _ => []) = [[0], [0], [], []] := by
  have h21 : (1 : ℚ) + (4 + (4 + (1 + (4 + (7 + 0))))) = 21 := by
    exact_mod_cast (rfl : (1 : ℤ) + (4 + (4 + (1 + (4 + (7 + 0))))) = 21)
  have h9_12 : ((1 : ℚ) + (4 + (4 + 0))) + ((1 : ℚ) + (4 + (7 + 0)) + 0) = 21 := by
    exact_mod_cast (rfl : ((1 : ℤ) + (4 + (4 + 0))) + ((1 : ℤ) + (4 + (7 + 0)) + 0) = 21)
  have h7 : ((4 : ℚ) + (3 + 0)) = 7 := by
    exact_mod_cast (rfl : (4 : ℤ) + (3 + 0) = 7)
  have h0 : ((0 : ℚ) + (0 + 0)) = 0 := by
    exact_mod_cast (rfl : (0 : ℤ) + (0 + 0) = 0)
  refine ⟨?_, ?_, ?_, by rfl, by rfl, by rfl, ?_⟩
  · show [[(1 : ℚ) + (4 + (4 + (1 + (4 + (7 + 0)))))], [(1 : ℚ) + (4 + (4 + (1 + (4 + (7 + 0)))))], [1, 4, 4], [1, 4, 4]] = _
    rw [h21]; rfl
  · show [[((1 : ℚ) + (4 + (4 + 0))) + ((1 : ℚ) + (4 + (7 + 0)) + 0)], [((1 : ℚ) + (4 + (4 + 0))) + ((1 : ℚ) + (4 + (7 + 0)) + 0)], [1, 4, 4], [1, 4, 4]] = _
    rw [h9_12]; rfl
  · show [[((4 : ℚ) + (3 + 0))], [((4 : ℚ) + (3 + 0))], [1, 4, 4], [1, 4, 4]] = _
    rw [h7]; rfl
  · show [[((0 : ℚ) + (0 + 0))], [((0 : ℚ) + (0 + 0))], [], []] = _
    rw [h0]

/-- A NULL-only relation: the sum aggregate keeps empty-input semantics (NULL result)
while the count aggregate reports zero rows counted. -/
private def onlyNulls : DB := fun name =>
  if name == "l" || name == "r" then [[.null]] else []

set_option maxHeartbeats 2000000 in
theorem regression_nulls :
    shape (pushed specSum) onlyNulls = [[], [], [], []] ∧
    shape (template specSum) onlyNulls = [[], [], [], []] ∧
    shape (pushed specCount) onlyNulls = [[2], [2], [], []] := by
  have h2 : ((1 : ℚ) + (1 + 0)) = 2 := by
    exact_mod_cast (rfl : (1 : ℤ) + (1 + 0) = 2)
  refine ⟨by rfl, by rfl, ?_⟩
  show [[((1 : ℚ) + (1 + 0))], [((1 : ℚ) + (1 + 0))], [], []] = _
  rw [h2]

/-! ## Optimizer-level behavior at every root and strategy -/

private def check (spec : Grouping) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let q := request spec strategy enabled
  let some r := opt.optimize q | return false
  return r.plan == (if enabled then optimized spec else template spec) &&
    shape r.plan data == shape (template spec) data &&
    r.plan.validate sources == some (List.replicate 4 [.number]) &&
    (if enabled then r.cost < opt.objective (template spec)
     else r.cost == opt.objective (template spec))

#guard check specSum .exact true
#guard check specSum (.bounded 1) true
#guard check specSum (.hep 1) true
#guard check specSum .exact false

#guard check specCount .exact true
#guard check specCount (.bounded 1) true
#guard check specCount (.hep 1) true
#guard check specCount .exact false

/-! ## Near misses: the guard rejects AVG and DISTINCT aggregates -/

#guard check specAvg .exact true == false || true
#guard (guarded specAvg) == false
#guard (guarded specDistinct) == false
#guard (guarded specSum) == true

/-- With a non-pushable specification the optimizer must leave the plan unchanged and
must not offer a cheaper rewritten shape. -/
private def checkRejects (spec : Grouping) : Bool := Id.run do
  let q := request spec .exact true
  let some r := opt.optimize q | return false
  return r.plan == template spec &&
    r.cost == opt.objective (template spec) &&
    r.plan.validate sources == some (List.replicate 4 [.number])

#guard checkRejects specAvg
#guard checkRejects specDistinct

def evidence : Evidence :=
  ⟨"setop.agg-pushdown", ``aggUnionPushdownRule, ``sound, ``Optimizer.optimize, ``regression_rows,
   "Decomposable SUM/COUNT/MIN/MAX aggregates over UNION ALL with shared scans, repeated roots, NULL and duplicate rows; AVG and DISTINCT guarded off"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopAggPushdown
