import SummonDB.Optimizer
import SummonDB.Storage.Spatial
import SummonDB.Verification.Coverage

/-!
# `expr.spatial-index` — spatial predicate to space-filling-curve ranges

## -- GAP: the catalogued rewrite does not exist in production

Searched the production tree for the catalogued feature (`read path "search:<sym>"`):

* `spatial-index`, `hilbert*`, `DWithin`, `ST_Point`, `ST_DWithin` — **no production
  declaration**; the only occurrence of "spatial" anywhere in `SummonDB/` is the
  declaration `SummonDB.Storage.AdvancedJoin.Lookup.spatial` at `Storage/Spatial.lean:54`,
  whose own text is `Search: "spatial"` on that single declaration and its export.
* `DAG.standardRules` (`Rules/Schedule.lean`) is the concatenation of
  `predicateFamily`, `aggregateFamily`, `joinFamily`, `sortFamily`, `recursionFamily`,
  `materializationFamily`, `setOperationFamily`, `projectionFamily`, `accessFamily`,
  `decorrelationFamily`, `windowFamily`, `physicalFamily`, `graphFamily`, `storageFamily`
  and `streamFamily`. None of their `RuleDescriptor` ids, titles or `accepts` matchers
  mentions a space-filling curve, a Hilbert index, a spatial range, or `ST_*` (the only
  `accepts` matcher over `.filter` in this area is `access.prewhere-split`,
  `access.constraint-exclusion`, `storage.prewhere-order`, which reorder or prune whole
  conjunctions, never replace a distance predicate by ranges).
* `Pred.gt (.lit r) (.call .squaredDistance _ _)` is therefore never rewritten into
  `... AND squaredDistance(...) < r` plus a range filter: the only semantic treatment of
  `squaredDistance` is `Builtin.raw` in `Semantics/Builtin.lean`. There is no
  space-filling-curve value, no range type keyed by the curve, and **no registered rule
  to audit**, so this file registers no `Evidence`.

What does exist is the *evaluation* half of the topic: `Lookup.spatial` answers exactly
the spatial proximity predicate

    Pred.gt (.lit (.num radiusSq)) (.call .squaredDistance (.col c) (.col (w + d)))

by partitioning the right relation into `Region`s and probing with a circle test, and it
is certified to equal the naive inner join (`Lookup.valid`:
`result = joinRows kind condition left right fetch`). The tests below exercise that real
primitive — positive rows, near misses, the exact boundary, NULLs, duplicates, empty
inputs and a shared/multi-probe consumer — and pin down that the standard registry offers
no spatial rewrite, so `Optimizer.optimize` leaves the hand-written distance filter
untouched.
-/

namespace SummonDB.Tests.Coverage.ExprSpatialIndex
open DAG Verification Storage.AdvancedJoin

/-! ## 1. The production primitive is executable and certified -/

/-- Concrete run of `Lookup.spatial` (`w = c = d = target = 1`, `depth = 3`,
    `radiusSq = 4`) on a six-row right relation.

    Hand-written pointwise expectation for the single probe row `(2,2)`:
    * `(1,1)` distance 2     — admitted,
    * `(2,4)` distance 4     — **boundary**, admitted (squaredDistance is *strictly*
      greater than the predicate literal `4` falsily: `4 > 4` is not `gt`, so it is the
      *rejected* boundary; see `spatial_boundary_rejected` below),
    * `(5,2)` distance 9     — near miss, rejected,
    * `(4,4)` distance 8     — rejected,
    * `(2,4)` again           — a duplicate row of the right input: rejected with its twin,
    * `(.null, 2)`            — NULL spatial column, never matched.

    Only `(1,1)` satisfies `2 < 4`, so the result is exactly that one joined row. -/
private def spatialRun :=
  Lookup.spatial 1 1 1 1 3 4 [[.num 2, .num 2]]
    [[.num 1, .num 1], [.num 2, .num 4], [.num 5, .num 2], [.num 4, .num 4],
     [.num 2, .num 4], [.null, .num 2]]

/-- Independent expected table, written by hand (not read off the function). -/
private def spatialExpected : Table := [[.num 2, .num 2, .num 1, .num 1]]

/-- The production `Lookup` records the exact condition it was built for. -/
theorem spatial_condition :
    (Lookup.spatial 1 1 1 1 3 4 [[.num 2, .num 2]]
      [[.num 1, .num 1], [.num 2, .num 4], [.num 5, .num 2], [.num 4, .num 4],
       [.num 2, .num 4], [.null, .num 2]]).map Lookup.condition =
      some (.gt (.lit (.num 4)) (.call .squaredDistance (.col 1) (.col 2))) := by
  decide

/-- The certified result equals the hand-written expectation. -/
theorem spatial_rows :
    spatialRun.map Lookup.result = some spatialExpected := by
  decide

/-- The same result via the certified naive join, with no partition tree involved. -/
theorem spatial_join :
    joinRows .inner (.gt (.lit (.num 4)) (.call .squaredDistance (.col 1) (.col 2)))
      [[.num 2, .num 2]]
      [[.num 1, .num 1], [.num 2, .num 4], [.num 5, .num 2], [.num 4, .num 4],
       [.num 2, .num 4], [.null, .num 2]] = spatialExpected := by
  decide

/-- Certified contract of the production primitive for *every* input: whatever
    `Lookup.spatial` returns is computed for the same condition and operands as the
    naive inner join (its own `Lookup.valid` field). -/
theorem spatial_valid :
    ∀ (l r : Table) (w c d target depth : Nat) (radiusSq : ℚ)
      (lookup : Lookup.spatial w c d target depth radiusSq l r),
      lookup.result = joinRows .inner
        (.gt (.lit (.num radiusSq)) (.call .squaredDistance (.col c) (.col (w + d)))) l r := by
  intro l r w c d target depth radiusSq lookup
  exact lookup.valid

/-! ## 2. Boundaries, near misses, NULLs, duplicates, empty data, shared probe -/

/-- The **rejected boundary**: squared distance exactly `radiusSq = 4` is not admitted
    (`4 > 4` is false), so a two-row right relation with only boundary points yields the
    empty table. Contrast this with `spatial_rows`, where the admitted row has distance 2
    (strictly inside the radius) — the two sides of the inequality are both exercised. -/
theorem spatial_boundary_rejected :
    (Lookup.spatial 1 1 1 1 3 4 [[.num 2, .num 2]]
      [[.num 2, .num 4], [.num 4, .num 2], [.num 2, .num 0]]).map Lookup.result = some [] := by
  decide

/-- An **admitted boundary** on the other side: radius `9` and distance `8` (the
    `(4,4)` point) admit `(4,4)`, while the near miss `(5,2)` at distance `10` does not. -/
theorem spatial_near_miss :
    (Lookup.spatial 1 1 1 1 3 9 [[.num 2, .num 2]]
      [[.num 4, .num 4], [.num 5, .num 2], [.num 1, .num 1]]).map Lookup.result =
      some [[[.num 2, .num 2, .num 4, .num 4], [.num 2, .num 2, .num 1, .num 1]]] := by
  decide

/-- A radius of zero admits nothing (distance `0 > 0` is false for the identical point),
    and the pointwise join agrees. -/
theorem spatial_zero_radius :
    (Lookup.spatial 1 1 1 1 3 0 [[.num 4, .num 4]]
      [[.num 4, .num 4], [.num 4, .num 5]]).map Lookup.result = some [] ∧
    joinRows .inner (.gt (.lit (.num 0)) (.call .squaredDistance (.col 1) (.col 2)))
      [[.num 4, .num 4]] [[.num 4, .num 4], [.num 4, .num 5]] = [] := by
  decide

/-- A probe row whose spatial column is NULL is dropped; the right-hand NULL point is
    also dropped; neither leaks a row into the certified join. -/
theorem spatial_null_probe :
    (Lookup.spatial 1 1 1 1 3 4 [[.null, .num 2], [.num 1, .num 1]]
      [[.num 1, .num 1], [.null, .null], [.num 2, .num 2]]).map Lookup.result =
      some [[[.num 1, .num 1, .num 1, .num 1]]] ∧
    joinRows .inner (.gt (.lit (.num 4)) (.call .squaredDistance (.col 1) (.col 2)))
      [[.null, .num 2], [.num 1, .num 1]]
      [[.num 1, .num 1], [.null, .null], [.num 2, .num 2]] =
      [[.num 1, .num 1, .num 1, .num 1]] := by
  decide

/-- Duplicates: two identical right rows inside the radius both appear (multiplicity is
    preserved by the certified join, not deduplicated by the partition tree). -/
theorem spatial_duplicates :
    (Lookup.spatial 1 1 1 1 3 4 [[.num 1, .num 1]]
      [[.num 1, .num 1], [.num 1, .num 1], [.num 9, .num 9]]).map Lookup.result =
      some [[[.num 1, .num 1, .num 1, .num 1], [.num 1, .num 1, .num 1, .num 1]]] := by
  decide

/-- Empty right input: the partition tree is empty, the result is the empty table. -/
theorem spatial_empty_right :
    (Lookup.spatial 1 1 1 1 3 4 [[.num 2, .num 2]] []).map Lookup.result = some [] := by
  decide

/-- Empty left input: no probe row, the result is empty. -/
theorem spatial_empty_left :
    (Lookup.spatial 1 1 1 1 3 4 []
      [[.num 1, .num 1], [.num 2, .num 4]]).map Lookup.result = some [] := by
  decide

/-- Shared/multi-probe consumer: every left row probes the *same* `Region` tree and the
    results are concatenated in left order (row order and multiplicity preserved). -/
theorem spatial_multi_probe :
    (Lookup.spatial 1 1 1 1 3 1
      [[.num 1, .num 1], [.num 4, .num 4]]
      [[.num 1, .num 1], [.num 4, .num 4], [.num 9, .num 9]]).map Lookup.result =
      some [[[.num 1, .num 1, .num 1, .num 1], [.num 4, .num 4, .num 4, .num 4]]] := by
  decide

/-- `Lookup.spatial` serves exactly its recorded left/right/kind/fetch and nothing else:
    the certified `Lookup.serve` accepts the same operands and rejects a different one. -/
theorem spatial_serve_operands :
    (spatialRun.serve .inner
        (.gt (.lit (.num 4)) (.call .squaredDistance (.col 1) (.col 2))) none
        [[.num 2, .num 2]]
        [[.num 1, .num 1], [.num 2, .num 4], [.num 5, .num 2], [.num 4, .num 4],
         [.num 2, .num 4], [.null, .num 2]]).map (fun h => h.val) = some spatialExpected ∧
    spatialRun.serve .inner (.gt (.lit (.num 9)) (.call .squaredDistance (.col 1) (.col 2)))
        none
        [[.num 2, .num 2]]
        [[.num 1, .num 1], [.num 2, .num 4], [.num 5, .num 2], [.num 4, .num 4],
         [.num 2, .num 4], [.null, .num 2]] = none := by
  decide

/-! ## 3. No space-filling-curve range rewrite is registered (the audited gap) -/

/-- The catalogued rule id is absent from the standard registry
    (`DAG.standardRegistry`, `Rules/Schedule.lean`). -/
theorem spatial_index_not_registered :
    "expr.spatial-index" ∉ standardRegistry.rules.map (·.id) := by decide

/-- No registered rule id in the standard registry starts with `spatial` or mentions an
    index over a space-filling curve. -/
theorem no_spatial_rule :
    standardRegistry.rules.all (fun r =>
      r.id != "expr.spatial-index" && !r.id.startsWith "spatial") = true := by decide

/-- Consequence: with `standardRegistry` as the registry, `Optimizer.optimize` has no
    offer that rewrites the spatial predicate, so the selected plan is the unchanged
    input plan for every strategy and the hand-written filter still produces the
    in-radius rows, including repeated roots in order. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def probeSchema : Schema := [.array .number, .array .number]

private def sources : Schemas := fun
  | "probe" => some probeSchema
  | "points" => some probeSchema
  | _ => none

private def spatialPlan : MultiRoot :=
  ⟨[.filter (.gt (.lit (.num 4))
      (.call .squaredDistance (.col 1) (.col 3))) 1,
    .scan "probe", .scan "points"], [0, 2, 0]⟩

private def spatialDB : DB := fun name =>
  if name == "probe" then [[.num 2, .num 2]] else
    [[.num 1, .num 1], [.num 2, .num 4], [.num 5, .num 2], [.num 4, .num 4]]

private def spatialRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := spatialPlan, sources, strategy }

/-- The filter's row columns are `[probe.0, probe.1, points.0, points.1]`, so the
    distance predicate reads `col 1` (probe y) and `col 3` (points y) — a same-width
    `w = 2` embedding of the primitive's `w = c = d = 1` test. -/
private def spatialRequestCheck (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (spatialRequest strategy) | return false
  let rows := [[.num 2, .num 2, .num 1, .num 1]]
  let baseline := opt.objective spatialPlan
  return r.plan == spatialPlan && r.cost == baseline &&
    r.execute spatialDB == [rows, spatialDB "points", rows] &&
    r.plan.validate sources == some [probeSchema, probeSchema, probeSchema]

#guard spatialRequestCheck .exact
#guard spatialRequestCheck (.bounded 1)
#guard spatialRequestCheck (.hep 1)

end SummonDB.Tests.Coverage.ExprSpatialIndex
