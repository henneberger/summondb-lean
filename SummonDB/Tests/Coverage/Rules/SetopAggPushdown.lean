import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopAggPushdown
open DAG Verification

/-! ## Shared fixtures

One `MultiRoot` template `[agg, union ALL, scan l, scan r]` with roots `[0, 0, 2, 2]`:
the tested pass sees a repeated top aggregate root, a shared scan and a repeated branch
root.  Branches carry NULLs and duplicates; `data` has an empty row set for `empty`. -/

private def sources : Schemas := fun name =>
  if name == "l" || name == "r" then some [.number] else none

private def branchL : Table := [[.num 1], [Cell.null], [.num 4], [.num 4]]
private def branchR : Table := [[.num 1], [.num 4], [.num 7]]

private def data : DB := fun name =>
  if name == "l" then branchL
  else if name == "r" then branchR
  else []

private def template (spec : Grouping) : MultiRoot :=
  ⟨[.aggregate spec 0, .union true 1 2, .scan "l", .scan "r"], [0, 0, 2, 2]⟩

/-- The pushed-down shape: final rollup over a union of both partial aggregates. -/
private def pushed (spec : Grouping) : MultiRoot :=
  ⟨[.aggregate spec.finalRollup 0, .union true 1 2, .aggregate spec 3, .aggregate spec 4,
     .scan "l", .scan "r"], [0, 0, 4, 4]⟩

private def request (spec : Grouping) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := template spec, sources, strategy,
    disabled := if enabled then [] else ["aggregate.union-pushdown"] }

private def rules := aggregateCandidateRules.filter (·.id == "aggregate.union-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Aggregate specifications -/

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

/-! ## Registration and semantics of the production pass -/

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

/-! ## Concrete regression: numeric projection of every root -/

private def flatten (t : Table) : List ℚ := t.flatten.filterMap Cell.number?

private def shape (m : MultiRoot) (db : DB) : List (List ℚ) :=
  (m.eval db).map flatten

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
theorem regression_shape :
    (template specSum).rebuild aggUnionPushdownRule none = pushed specSum ∧
    (pushed specSum).validate sources = some (List.replicate 4 [.number]) ∧
    (template specSum).validate sources = some (List.replicate 4 [.number]) ∧
    specSum.pushableThroughUnionAll = true ∧
    specMin.pushableThroughUnionAll = true ∧
    specMax.pushableThroughUnionAll = true ∧
    specCount.pushableThroughUnionAll = true ∧
    specKeys.pushableThroughUnionAll = true ∧
    specMulti.pushableThroughUnionAll = true ∧
    specAvg.pushableThroughUnionAll = false ∧
    specDistinct.pushableThroughUnionAll = false := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 2000000 in
theorem regression_rows :
    shape (template specSum) data = [[13], [13], [1, 4, 4], [1, 4, 4]] ∧
    shape (pushed specSum) data = [[13], [13], [1, 4, 4], [1, 4, 4]] ∧
    shape (pushed specCount) data = [[7], [7], [1, 4, 4], [1, 4, 4]] ∧
    shape (pushed specMin) data = [[1], [1], [1, 4, 4], [1, 4, 4]] ∧
    shape (pushed specMax) data = [[7], [7], [1, 4, 4], [1, 4, 4]] ∧
    shape (pushed specSum) (fun _ => []) = [[], [], [], []] ∧
    shape (pushed specCount) (fun _ => []) = [[0], [0], [], []] := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Optimizer-level checks across strategies -/

private def check (spec : Grouping) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let q := request spec strategy enabled
  let some r := opt.optimize q | return false
  return r.plan == (if enabled then pushed spec else template spec) &&
    shape r.plan data == shape (template spec) data &&
    r.plan.validate sources == some (List.replicate 4 [.number]) &&
    (if enabled then r.cost < opt.objective (template spec)
     else r.cost == opt.objective (template spec))

#guard check specSum .exact true
#guard check specSum (.bounded 1) true
#guard check specSum (.hep 1) true
#guard check specSum .exact false

end SummonDB.Tests.Coverage.SetopAggPushdown
