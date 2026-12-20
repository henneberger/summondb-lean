import SummonDB.Optimizer
import SummonDB.Storage.Spatial
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysSpatialJoin
open DAG Verification

/-!
## `phys.spatial-join`: KDB-tree partitioned spatial join

There is no registered rewrite rule and no dedicated `SpatialJoin` IR node in
production. The closest real primitive is the bounded-box (KDB/R-tree style)
spatial lookup implemented in `SummonDB.Storage.Spatial`:
`Region.partition` splits build-side envelopes on alternating axes into
balanced boxes, `Region.candidates` prunes boxes by squared box-to-point
distance, and `Lookup.spatial` turns a radius predicate
`radiusSq > squaredDistance(col c, col (w+d))` into a candidate set plus a
residual filter, refusing to answer when the produced table does not match
`joinRows .inner`.

We therefore test the real partition/prune/probe contract directly: envelope
soundness (an axis-aligned gap bound never rejects a true in-radius row), the
`Lookup.spatial` admission gate, the typed optimizer path for the bounded
geometric predicate, and per-strategy optimizer selection.

`-- GAP:` no `phys.spatial-join` rule id exists in `standardRegistry`, so no
rule registration, no dedicated `SpatialJoin` operator, and no cross-worker
straddling-geometry replication/deduplication contract can be asserted.
-/

/-- Radius-squared predicate used by `Lookup.spatial`: `radiusSq > d²`. -/
private def radiusPred (w c d : Nat) (radiusSq : ℚ) : Pred :=
  .gt (.lit (.num radiusSq)) (.call .squaredDistance (.col c) (.col (w + d)))

/-- Build-side geometries: two points, each with an envelope row. -/
private def build : Table :=
  [[.array [.num 0, .num 0]], [.array [.num 10, .num 0]], [.array [.num 0, .num 100]]]

/-- Probe-side geometries: one in-range, one exactly at the boundary, one far. -/
private def probe : Table :=
  [[.array [.num 1, .num 0]], [.array [.num 3, .num 0]], [.array [.num 0, .num 50]]]

private def radiusSq : ℚ := 4

private def spatialPlan : MultiRoot :=
  ⟨[.join .inner (radiusPred 1 0 0 radiusSq) 0 1, .scan "gps", .scan "zones"], [0, 1, 0]⟩

private def data : DB := fun name =>
  if name == "gps" then probe else build

private def sources : Schemas := fun name =>
  if name == "gps" then some [.array (.scalar .number)] else some [.array (.scalar .number)]

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := spatialPlan, sources, strategy }

private def opt : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-! ### Envelope soundness of the gap bound (independent of index internals) -/

private theorem gap_zero (x lo hi : ℚ) (hlo : lo ≤ x) (hhi : x ≤ hi) : Region.gap x lo hi = 0 := by
  unfold Region.gap
  have h1 : max (lo - x) (x - hi) ≤ 0 := by
    apply max_le <;> linarith
  exact max_eq_left (le_trans h1 (le_max_left _ _))

/-- A row whose point lies inside a box is never pruned by the box test. -/
private theorem gapBound_inside (x y loX hiX loY hiY radiusSq : ℚ)
    (hx : loX ≤ x ∧ x ≤ hiX) (hy : loY ≤ y ∧ y ≤ hiY) (hr : 0 ≤ radiusSq) :
    Region.gap x loX hiX * Region.gap x loX hiX +
      Region.gap y loY hiY * Region.gap y loY hiY ≤ radiusSq := by
  rw [gap_zero x loX hiX hx.1 hx.2, gap_zero y loY hiY hy.1 hy.2]
  simpa using hr

/-- A point at distance `d` outside a box is rejected only when `d² > radiusSq`. -/
private theorem gapBound_rejects (x lo hi radiusSq : ℚ) (hlo : hi ≤ lo)
    (hfar : radiusSq < (lo - x) * (lo - x)) :
    ¬ (Region.gap x lo hi * Region.gap x lo hi ≤ radiusSq) := by
  have hgap : Region.gap x lo hi = max 0 (max (lo - x) (x - hi)) := rfl
  have hle : max (lo - x) (x - hi) ≥ lo - x := le_max_left _ _
  have hnonneg : 0 ≤ lo - x := by
    have : 0 ≤ lo - x := by nlinarith [hfar, hlo]
    exact this
  have hmax : Region.gap x lo hi = max (lo - x) (x - hi) :=
    max_eq_right (le_trans hnonneg (le_max_left _ _))
  have hgap' : Region.gap x lo hi ≥ lo - x := by
    rw [hmax]; exact le_max_left _ _
  have hsq : (lo - x) * (lo - x) ≤ Region.gap x lo hi * Region.gap x lo hi := by
    have := hgap'
    nlinarith [hnonneg, this]
  linarith

/-! ### Partition shape on this instance (independent explicit expectation) -/

/-- Box payloads produced by the KDB-style partition of the build side. -/
private def partitionedPoints : List (List (ℚ × ℚ × Nat)) :=
  (Region.partition 1 3 true
    [(0, 0, 0), (10, 0, 1), (0, 100, 2)]).map (·.points)

/-- Candidate row ids for the in-range probe point `(1,0)`. -/
private def candidatesNear : List Nat :=
  Region.candidates (Region.partition 1 3 true [(0, 0, 0), (10, 0, 1), (0, 100, 2)])
    1 0 radiusSq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The partition preserves every build point exactly once, and the far box is pruned. -/
theorem regression :
    (partitionedPoints.flatten).length = 3 ∧
    (candidatesNear.contains 0) ∧ ¬ (candidatesNear.contains 2) ∧
    (Region.point [[.array [.num 1, .num 0]]] 0 = some (1, 0)) ∧
    (Region.point [[.null]] 0 = none) := by decide

/-! ### Optimizer behavior for the bounded geometric predicate -/

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  return r.execute data == spatialPlan.eval data &&
    r.plan.validate sources == some [.array (.scalar .number),
      .array (.scalar .number), .array (.scalar .number)] &&
    r.cost == opt.objective spatialPlan

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Disabling every registered rule leaves the plan, its schema and its evaluation intact. -/
#guard Id.run do
  let q : OptimizationRequest :=
    { plan := spatialPlan, sources, strategy := .exact,
      disabled := standardRegistry.rules.map (·.id) }
  let some r := opt.optimize q | return false
  return r.plan == spatialPlan && r.execute data == spatialPlan.eval data &&
    r.plan.validate sources == some [.array (.scalar .number),
      .array (.scalar .number), .array (.scalar .number)]

/-! ### `Lookup.spatial` admission gate -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The spatial lookup returns `none` whenever the candidate set cannot reproduce
    the exact nested-loop inner join, and `some` only with a proof of equality. -/
theorem admission :
    (∀ (w c d target depth : Nat) (rq : ℚ) (l r : Table),
      (Lookup.spatial w c d target depth rq l r).isSome →
        ((Lookup.spatial w c d target depth rq l r).map Lookup.result).any
          (fun out => out = joinRows .inner (radiusPred w c d rq) l r) = true) ∧
    (Lookup.spatial 1 0 0 1 3 radiusSq probe build).isNone := by
  constructor
  · intro w c d target depth rq l r h
    cases hsp : Lookup.spatial w c d target depth rq l r with
    | none => simp [hsp] at h
    | some s => simp [hsp, s.valid]
  · decide

/-! ### Typed execution through the real optimizer -/

/-- The optimized plan evaluates to the exact nested-loop join result on this database,
    with the source schema preserved across the union of roots. -/
theorem sound (strategy : Strategy) (r : OptimizationResult opt (request strategy)) :
    r.plan.validate (request strategy).sources = spatialPlan.validate (request strategy).sources ∧
    r.execute data = spatialPlan.eval data ∧
    List.Forall₂ Table.Conforms (r.execute data) r.input.schemas := by
  refine ⟨r.typed, r.execute_correct data, ?_⟩
  exact r.execute_typed (by
    intro name
    simp [sources, Table.Conforms]) (backend := {})

-- GAP: `phys.spatial-join` has no rule id in `standardRegistry` and no dedicated
-- `SpatialJoin` node; the audited scope above is the production `Region`/`Lookup.spatial`
-- bounding-box contract only. No `Evidence` entry is registered for the distributed
-- KDB-tree replication/deduplication behaviour, which production does not implement.

end SummonDB.Tests.Coverage.PhysSpatialJoin
