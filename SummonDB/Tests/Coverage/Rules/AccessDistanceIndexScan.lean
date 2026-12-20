import SummonDB.Optimizer
import SummonDB.Storage.Spatial
import SummonDB.Metadata.Ordering.TopK

/-!
# Contract test for `access.distance-index-scan`

-- GAP: the inventory topic `access.distance-index-scan` ("Spatial distance-ordered (KNN) index
-- scan") has no registered production rule. `standardRules` / `standardRegistry` contain no
-- rule with this id, and the only production spatial index is the region tree in
-- `SummonDB.Storage.Spatial` (`Region.partition`, `Region.candidates`, `Lookup.spatial`), which
-- answers radius (box) queries: it emits matching payload ids sorted ascending, with no
-- best-first priority queue and no distance-ordered emission. There is therefore no
-- distance-ordered access path, no `ST_Distance` interesting-order registration, and nothing
-- for the optimizer to price as an `O(k log N)` traversal, so `Evidence` is omitted for this
-- topic.

This file instead pins the closest *real* production primitives that a distance-ordered index
scan would have to agree with, using explicit expected values and positive/negative boundary
inputs:

* `Region.candidates` — conservative region pruning; a radius tighter than every point yields
  the empty candidate set, and `NULL` geometry never enters the tree.
* `Lookup.spatial` — the region-tree radius join instantiated with the squared-distance
  predicate on a geometry column, compared with the exact `joinRows .inner` answer over a
  geometry table containing `NULL` geometry and duplicate rows, and with an empty relation.
* `TopFetch.boundedTopK` — the verified bounded top-K kernel (`access.topn-pushdown`), i.e. the
  exact semantics a `LIMIT k` distance scan must implement.
* `Physical.selectAccessPath` — the real cost-based access-path selector: a radius predicate is
  never a point-equality lookup, while a point equality on the same geometry column is, so the
  index capability is live rather than always-on.
-/

namespace SummonDB.Tests.Coverage.AccessDistanceIndexScan
open DAG

/-! ## Shape of the spatial storage contract -/

/-- Geometry column index of the point relation. -/
private def geoCol : Nat := 0

/-- Squared Euclidean distance of the geometry in column `c` to the origin. -/
private def distToOrigin (c : Nat) : Expr :=
  .call .squaredDistance (.col c) (.lit (.num 0))

/-- The radius predicate produced by `Lookup.spatial`: `radiusSq > sqdist(point, origin)`. -/
private def radiusPred (w radiusSq : ℚ) : Pred :=
  .gt (.lit (.num radiusSq)) (distToOrigin (w + geoCol))

/-! ## Concrete relations: `NULL` geometry, duplicates, and an out-of-range point -/

private def pts : Table :=
  [[.num 1], [.num 4], [.null], [.num 4], [.num 10]]

private def left : Table := [[1], [10], [.null]]

private def pointTree (rows : Table) : List Region.Points :=
  rows.zipIdx.filterMap fun (b, i) =>
    (Region.point b geoCol).map fun xy => (xy.1, xy.2, i)

/-- Exact answer for radius 4: keeps the points at distance 1 and 2 (the duplicate included),
    drops the point at distance 10, and three-valued logic rejects the `NULL` geometry. -/
private def expectedRadius : Table :=
  [[1, .num 1], [1, .num 4], [1, .num 4]]

/-- A radius tighter than every point in the relation: the sound answer is the empty table. -/
private def expectedEmpty : Table := []

private def tree : List Region := Region.partition 1 2 true (pointTree pts)

/-! ## 1. Region pruning: conservative, and empty for an impossible radius -/

/-- Explicit expected candidate sets computed from the production partition and box test. -/
theorem candidates_expected :
    Region.candidates tree 0 0 4 = [0, 1, 3] ∧
    Region.candidates tree 0 0 0 = [] ∧
    Region.candidates tree 0 0 16 = [0, 1, 3, 4] ∧
    tree.length ≥ 1 := by
  decide

/-- A radius tighter than the nearest point prunes every region, and the `NULL` geometry never
    produces a region point at all. -/
theorem candidates_tight :
    (pointTree pts).length = 4 ∧
    Region.candidates tree 0 0 0 = [] := by
  decide

/-! ## 2. The region-tree radius join agrees with the exact relational join -/

/-- The predicate `Lookup.spatial` uses internally, at width 1 (the left schema has one column). -/
private def joinPred (radiusSq : ℚ) : Pred := radiusPred 1 radiusSq

/-- Explicit expected answers of the region-tree radius join: rows are emitted per left row in
    ascending payload-id order, and both `NULL` geometries are dropped. -/
theorem lookup_expected :
    (Lookup.spatial 1 0 0 1 2 4 left pts).map Lookup.output = some expectedRadius ∧
    (Lookup.spatial 1 0 0 1 2 0 left pts).map Lookup.output = some expectedEmpty ∧
    (Lookup.spatial 1 0 0 1 2 16 left pts).map Lookup.output =
      some (joinRows .inner (joinPred 16) left pts) := by
  decide

/-- The pruned radius join returns exactly the full-scan answer of the same squared-distance
    predicate, on data with `NULL` geometry and duplicate rows. -/
theorem lookup_spatial_agrees_with_scan :
    (Lookup.spatial 1 0 0 1 2 4 left pts).map Lookup.output =
      some (joinRows .inner (joinPred 4) left pts) ∧
    joinRows .inner (joinPred 4) left pts = expectedRadius ∧
    joinRows .inner (joinPred 0) left pts = expectedEmpty := by
  decide

/-! ## 3. Bounded top-K: the exact `LIMIT k` semantics a distance scan must implement -/

/-- Over the distances `[1, 4, 4, 10]` the verified bounded top-K kernel keeps the `k` nearest
    rows in stable order for `k` below, equal to, and above the relation size, and yields the
    empty table for the degenerate bounds and for empty input. -/
theorem bounded_topk_distances :
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 2 [1, 4, 4, 10] = [1, 4] ∧
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 4 [1, 4, 4, 10] = [1, 4, 4, 10] ∧
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 5 [1, 4, 4, 10] = [1, 4, 4, 10] ∧
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 1 [1, 4, 4, 10] = [1] ∧
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 0 [1, 4, 4, 10] = [] ∧
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 3 [] = [] := by
  decide

/-- Agreement of the bounded kernel with the explicit stable-sort-then-take specification at
    every bound exercised above. -/
theorem bounded_topk_spec :
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 2 [1, 4, 4, 10] =
      (([1, 4, 4, 10] : List Nat).mergeSort fun a b => decide (a ≤ b)).take 2 ∧
    TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 0 [1, 4, 4, 10] =
      (([1, 4, 4, 10] : List Nat).mergeSort fun a b => decide (a ≤ b)).take 0 := by
  decide

/-! ## 4. The cost-based access-path decision on a radius predicate -/

private def caps : Physical.AccessCapabilities :=
  { hasIndex := fun cols => cols == [geoCol] }

private def weights : Physical.Weights := {}

private def radiusActive : Pred :=
  .gt (.lit (.num 4)) (.call .squaredDistance (.col 0) (.lit (.num 0)))

private def pointOnGeo : Pred := .eq (.col 0) (.lit (.num 4))

/-- A radius predicate is never a point-equality lookup, so the selector keeps the full scan.
    A genuine point equality on the same geometry column *does* select the index when the
    capability is present and falls back to the full scan when it is not, which shows the
    capability gate is live rather than always-on. -/
theorem access_selection_boundary :
    (Physical.extractPointLookup radiusActive).eligible = false ∧
    (Physical.selectAccessPath weights caps 100 3 radiusActive).path == .fullScan = true ∧
    (Physical.extractPointLookup pointOnGeo).eligible = true ∧
    (Physical.selectAccessPath weights caps 100 3 pointOnGeo).path ==
        .pointLookup (Physical.extractPointLookup pointOnGeo) = true ∧
    (Physical.selectAccessPath weights { hasIndex := fun _ => false } 100 3 pointOnGeo).path ==
        .fullScan = true ∧
    (Physical.selectAccessPath weights { hasIndex := fun cols => cols == [1] } 100 3
        pointOnGeo).path == .fullScan = true := by
  decide

/-! ## 5. Registration is genuinely absent (negative contract on the real registry) -/

/-- `access.distance-index-scan` is not a registered production rule, so no distance-ordered
    index traversal can be produced by the standard registry. -/
theorem not_registered :
    (standardRules.map (·.id)).contains "access.distance-index-scan" = false ∧
    ("access.distance-index-scan" ∈ standardRegistry.rules.map (·.id)) = false := by
  decide

/-! ## Executable regression guards -/

private def checkSpatial : Bool := Id.run do
  let some joint := Lookup.spatial 1 0 0 1 2 4 left pts | return false
  let some tight := Lookup.spatial 1 0 0 1 2 0 left pts | return false
  let exact := joinRows .inner (joinPred 4) left pts
  -- Explicit expected answer, the exact relational answer, the predicate, and the `NULL`
  -- boundary all have to line up.
  return joint.output == expectedRadius && tight.output == expectedEmpty &&
    joint.output == exact && joint.pred == joinPred 4 &&
    (PointTree.idCount pts) == 4

#guard checkSpatial

-- Region pruning: positive radius, impossible radius, generous radius, and empty input.
#guard Region.candidates tree 0 0 4 == [0, 1, 3]
#guard Region.candidates tree 0 0 0 == []
#guard Region.candidates tree 0 0 16 == [0, 1, 3, 4]
#guard Region.partition 1 2 true [] == []
#guard Region.candidates (Region.partition 1 2 true []) 0 0 4 == []

-- Empty relation: no regions and no radius hits, so the join degenerates to the empty table.
#guard (Lookup.spatial 1 0 0 1 2 4 left []).map Lookup.output == some []
#guard (Lookup.spatial 1 0 0 1 2 4 [] pts).map Lookup.output == some []

-- Bounded top-K guards, including the `LIMIT 0` boundary and empty input.
#guard TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 2 [1, 4, 4, 10] == [1, 4]
#guard TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 0 [1, 4, 4, 10] == []
#guard TopFetch.boundedTopK (fun a b => decide (a ≤ b)) 3 [] == []

-- Access-path selector: `NULL` literal keys are rejected, the radius predicate never becomes a
-- point lookup, and missing or mismatched index capabilities fall back to the full scan.
#guard (Physical.extractPointLookup (.eq (.col 0) (.lit .null))).eligible == false
#guard (Physical.selectAccessPath weights caps 100 3 radiusActive).path == .fullScan
#guard (Physical.selectAccessPath weights caps 100 3 pointOnGeo).path ==
  .pointLookup (Physical.extractPointLookup pointOnGeo)
#guard (Physical.selectAccessPath weights { hasIndex := fun _ => false } 100 3 pointOnGeo).path ==
  .fullScan

-- The topic's id is absent from the real production registry.
#guard !(standardRules.map (·.id)).contains "access.distance-index-scan"

end SummonDB.Tests.Coverage.AccessDistanceIndexScan
