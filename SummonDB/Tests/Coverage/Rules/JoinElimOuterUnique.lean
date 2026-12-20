import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.JoinElimOuterUnique
open DAG Verification Optimizer

/-!
# `join.elim-outer-unique`

`uniqueJoinElimExpansion` removes a `LEFT JOIN` whose right side can match at most one
right row per left row (certified `CardBound.upper ≤ 1`, or a right-side strict candidate
key bound by the join predicate) and whose columns are unused by the enclosing projection.

The main regression below exercises the *key-bound* route: the right side is a four-row
primary-key-like relation with a NULL key and is unique on `col 0`, so the join contributes
no multiplicity and no columns.  The left input has duplicate rows and a NULL key, and the
right key column never appears in the output.
-/

private def rules := joinCandidateRules.filter (·.id == "join.elim-outer-unique")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def pairSchema : Schema := [.number, .number]

/-- Left input: duplicate rows, a NULL join key, width 2. -/
private def lhsNode : Node := .values pairSchema [[1, 10], [1, 10], [2, 20], [.null, 30]]

/-- Right input: `col 0` is a strict key over four rows (including a NULL key row). -/
private def rhsNode : Node := .values pairSchema [[1, 100], [2, 200], [.null, 300], [5, 500]]

/-- Right input that is *not* unique on the join key (`col 0` repeats). -/
private def rhsDupNode : Node := .values pairSchema [[1, 100], [1, 200], [2, 300]]

/-- Left key `col 0` equals right key `col 0` (offset `2`). -/
private def eqKey : Pred := .eq (.col 0) (.col 2)

private def rowEq : Pred := .eq (.col 0) (.col 0)

private def sources : Schemas := fun _ => some pairSchema

private def input : MultiRoot :=
  ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.project [.col 0] 1, .values [] [], lhsNode, .values [] []], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, physicalDepth := some 0,
    disabled := if enabled then [] else ["join.elim-outer-unique"] }

private def db : DB := fun _ => []

/-- Independently specified rows: the join preserves left rows and duplicates, and the NULL key
row is kept with NULL padding on a miss while the right key column is never projected. -/
private def expectedRows : List Table :=
  [[[1], [1], [2], [.null]],
   [[1, 10], [1, 10], [2, 20], [.null, 30]],
   [[1], [1], [2], [.null]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "join.elim-outer-unique" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (uniqueJoinElimPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => uniqueJoinElimPass.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The pass must not fire on any of the near misses below. -/
private def nearMiss : Bool :=
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1, lhsNode, rhsDupNode], [0, 2, 0]⟩ ==
    ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1, lhsNode, rhsDupNode], [0, 2, 0]⟩) &&
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 2] 0, .join (.left 2) eqKey 0 1, lhsNode, rhsNode], [0, 2, 0]⟩ ==
    ⟨[.project [.col 2] 0, .join (.left 2) eqKey 0 1, lhsNode, rhsNode], [0, 2, 0]⟩) &&
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0] 0, .join (.left 2) (.const true) 0 1, lhsNode, rhsNode], [0, 2, 0]⟩ ==
    ⟨[.project [.col 0] 0, .join (.left 2) (.const true) 0 1, lhsNode, rhsNode], [0, 2, 0]⟩) &&
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1, .scan "l", .scan "r"], [0, 2, 0]⟩ ==
    ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1, .scan "l", .scan "r"], [0, 2, 0]⟩) &&
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0, .col 1, .col 2] 0, .join (.left 2) eqKey 0 1, lhsNode, rhsNode], [0, 2, 0]⟩ ==
    ⟨[.project [.col 0, .col 1, .col 2] 0, .join (.left 2) eqKey 0 1, lhsNode, rhsNode], [0, 2, 0]⟩)

/-- The pass does fire on the boundary shapes: empty and single-row right sides are still
unique, and a filtered left input keeps its certified width. -/
private def boundaries : Bool :=
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1, lhsNode, .values pairSchema []], [0, 2, 0]⟩ ==
    ⟨[.project [.col 0] 1, .values [] [], lhsNode, .values [] []], [0, 2, 0]⟩) &&
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1, lhsNode, .values pairSchema [[1, 5]]],
        [0, 2, 0]⟩ ==
    ⟨[.project [.col 0] 1, .values [] [], lhsNode, .values [] []], [0, 2, 0]⟩) &&
  (MultiRoot.step uniqueJoinElimPass
      ⟨[.project [.col 0] 0, .join (.left 2) eqKey 0 1,
        .filter (.gt (.col 0) (.lit 0)) 0, lhsNode, rhsNode], [0, 3, 0]⟩ ==
    ⟨[.project [.col 0] 1, .values [] [], .values [] [], .filter (.gt (.col 0) (.lit 0)) 1,
      lhsNode, .values [] []], [0, 3, 0]⟩)

set_option maxHeartbeats 2000000 in
theorem stepShape : MultiRoot.step uniqueJoinElimPass input = expected := by decide

set_option maxHeartbeats 2000000 in
theorem stepSchemas : (MultiRoot.step uniqueJoinElimPass input).validate sources =
    some [[.number], [.number, .number], [.number]] := by decide

set_option maxHeartbeats 2000000 in
theorem inputSchemas : input.validate sources =
    some [[.number], [.number, .number], [.number]] := by
  decide

set_option maxHeartbeats 2000000 in
theorem nearMissOK : nearMiss = true := by decide

set_option maxHeartbeats 2000000 in
theorem boundariesOK : boundaries = true := by decide

theorem regression : MultiRoot.step uniqueJoinElimPass input = expected ∧
    (MultiRoot.step uniqueJoinElimPass input).validate sources =
      some [[.number], [.number, .number], [.number]] ∧
    input.validate sources =
      some [[.number], [.number, .number], [.number]] ∧
    nearMiss = true ∧ boundaries = true :=
  ⟨stepShape, stepSchemas, inputSchemas, nearMissOK, boundariesOK⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let shape := r.plan == plan
  let costOK := if enabled then r.cost < opt.objective input && r.cost == opt.objective expected
    else r.cost == opt.objective input
  let rows := r.execute db == expectedRows && input.eval db == expectedRows
  let typing := r.plan.validate (request strategy enabled).sources ==
    if enabled then some [[.number], [.number, .number], [.number]]
    else some [[.number], [.number, .number], [.number]]
  return shape && costOK && rows && typing

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The offered alternative for this rewrite is enumerated by the exact search space and the
selected plan is the actual winner. -/
private def selectedIsOffered : Bool := Id.run do
  let req := request .exact true
  let some r := opt.optimize req | return false
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  return xs.contains r.selected && xs.any (fun x => x.logical.output.dag == expected) &&
    xs.all (fun x => r.cost ≤ x.price)

#guard selectedIsOffered

def evidence : Evidence :=
  ⟨"join.elim-outer-unique", ``uniqueJoinElimExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "LEFT JOIN elimination when the right side is unique on the join key (strict key bound by the " ++
   "join predicate) or has at most one row, with left-only projection; includes duplicates, " ++
   "NULL keys, empty and single-row right sides, repeated roots, a shared left input, " ++
   "disabled/near-miss plans, exact/bounded 1/hep 1 strategies and validation"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinElimOuterUnique
