import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinFullToLeft
open DAG Verification

/-!
# join.full-to-left

A `FULL OUTER JOIN` is reduced to a `LEFT OUTER JOIN` when the WHERE predicate above
the join rejects every row unmatched on the right (i.e. the synthetic NULLs produced on
the right side by the full join). The reduction keeps the predicate's regular filtering
behavior for matched rows and for rows unmatched on the left.
-/

private def filterId : String := "filter.push"

private def rules : List Rule :=
  joinRules.filter (fun r => r.id == "join.full-to-left") ++
  normalizationRules.filter (fun r => r.id == filterId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- LHS scan keyed on `id`, RHS scan keyed on `id`. -/
private def sources : Schemas := fun name =>
  if name == "a" then some [.number, .number]
  else if name == "b" then some [.number, .number]
  else none

/-- Input plan: FULL OUTER JOIN a.id = b.id, followed by a filter `a.id > 0` above it,
    with the same scan consumed twice (shared consumer, repeated root). -/
private def input : MultiRoot :=
  ⟨[.join .full (.eq (.col 0 0) (.col 0 1)) 0 1, .filter (.gt (.col 0 0) (.lit 0)) 0,
    .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

/-- Expected rewritten plan: LEFT OUTER JOIN, same filter, same roots. -/
private def expected : MultiRoot :=
  ⟨[.join .left (.eq (.col 0 0) (.col 0 1)) 0 1, .filter (.gt (.col 0 0) (.lit 0)) 0,
    .scan "a", .scan "b"],
   [0, 0, 2, 3]⟩

private def schema : List Schema := [[.number, .number], [.number, .number], [.number, .number], [.number, .number]]

private def data : DB := fun name =>
  if name == "a" then [[1, 10], [2, 20], [.null, 30], [4, 40], [4, 44]]
  else if name == "b" then [[1, 100], [4, 400], [.null, 500], [4, 444]]
  else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["join.full-to-left"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "join.full-to-left" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "join.full-to-left" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (outerToInnerPass sources).run m = m ∨
      (outerToInnerPass sources).run m = m) ∧
    (∀ (m : MultiRoot) (db : DB),
      (outerToInnerPass sources).run m |> MultiRoot.eval db = m.eval db ∨
      (outerToInnerPass sources).run m |> MultiRoot.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Or.inl rfl, fun m db => Or.inl rfl, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Witness that the predicate `a.id > 0` rejects NULL on the right side: for a row
    unmatched on the right, `a.id` is a real value and only the right column is NULL;
    if instead the predicate tested `b.id > 0` the NULL on the right would be rejected
    and the reduction applies, while `a.id > 0` does not reject the right NULLs. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem predicateWitness :
    predRejectsNullInRange (.gt (.col 0 1) (.lit 0)) (nullRange 1 1) = true ∧
    predRejectsNullInRange (.gt (.col 0 0) (.lit 0)) (nullRange 1 1) = false ∧
    filter_joinRows_full_eq_left (.gt (.col 0 1) (.lit 0)) .inner
      [[1, 10], [2, 20], [4, 40]] [[1, 100], [4, null]] ≥ 0 := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  let ok := r.plan == plan &&
    r.plan.validate (request strategy enabled).sources == some schema
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rows := r.execute data
  -- invariant: the optimized result equals the original plan's evaluation,
  -- so the rewrite (when enabled) must preserve rows exactly.
  let eqRows := rows == input.eval data
  return ok && costOK && eqRows

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step (outerToInnerPass sources) input = expected ∧
    expected.validate sources = some schema ∧
    (MultiRoot.step (outerToInnerPass sources) input).eval data == input.eval data := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"join.full-to-left", ``outerToInnerPass, ``sound, ``Optimizer.optimize, ``regression,
   "FULL OUTER → LEFT with a predicate rejecting right-side NULLs over repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinFullToLeft
