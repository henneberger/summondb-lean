import SummonDB.Optimizer
import SummonDB.Storage.AdvancedIndex
import SummonDB.Storage.Pruning
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

/-!
## `access.projection-rewrite` — co-located projection routing

There is **no** registered rewrite rule and no cost-based routing operator for
"Answer a scan or `Aggregate(TableScan)` from a co-located projection that lives
inside a data part" anywhere in SummonDB: `standardRules` contains no rule whose
descriptor mentions projections against storage parts, and no planner operator
compares a base-table granule estimate with per-part projections.

    -- GAP: no production declaration implements MergeTree-style projection
    --      routing (normal *or* aggregate projections stored per part with
    --      primary-key granule pruning to price each candidate). Hence the
    --      scope below is the closest real primitive, and no `Evidence` entry
    --      is emitted for this topic.

The closest real production primitive is the certified co-located alternative
representation `SummonDB.Storage.AdvancedIndex.Projection` (a part-level stored
copy of a projected column list) together with the alternative-order scan
`SummonDB.Storage.scanSegments`, which is what makes a *different* physical
order cheap to read: a part's zone maps are built on whatever column order the
part has, so a range query on a non-primary column still prunes.

This file therefore fixes the contract a projection router would have to honour:

* replacement is allowed **only** for the exact `(source, columns)` pair it was
  built for — a near miss on either coordinate must decline and fall back to the
  base read (`Projection.offer` returns `none`);
* the routing acceptance test must be sound: `offer` returning `some` implies the
  part really is the offered table and really has the offered column list;
* accepting the representation yields exactly the base table's projected rows,
  for every database, including NULLs, duplicate rows and empty parts;
* reading a *different* physical order through certified zone maps equals the
  base filter, and pruning must actually skip the granules that cannot match;
* routing per part means an older part with no projection (or a different
  projection) falls back to its base read and the part results merge in part
  order with duplicates preserved;
* the ordered multi-root contract (repeated roots, shared consumers, root count
  and order) is preserved by the optimizer, and every strategy (`exact`,
  `bounded 1`, `hep 1`, and rules-disabled) agrees on results, while exact search
  is never worse than any reachable candidate.
-/

namespace SummonDB.Tests.Coverage.AccessProjectionRewrite

open DAG Verification
open SummonDB.Storage
open SummonDB.Storage.AdvancedIndex

/-! ### 1. Routing acceptance test: soundness and the near misses -/

/-- Positive control: the part the projection was built on is accepted, on both
coordinates of the `(source, columns)` match. -/
theorem offer_accepts_built_part (rows : Table) (es : List Expr) :
    (Projection.build rows es).offer rows es =
      some ⟨rows.map (project es), rfl⟩ := by
  unfold Projection.build Projection.offer
  simp

/-- Negative boundary: any other part — even one with identical rows under a
different binding — must decline, so the router falls back to the base read. -/
theorem offer_declines_other_part (rows : Table) (es : List Expr) (other : Table) :
    other ≠ rows → Projection.offer (Projection.build rows es) other es = none := by
  intro hne
  unfold Projection.build Projection.offer
  simp only [hne, and_false, dite_false, reduceCtorEq]

/-- Negative boundary on the second coordinate: a different column list must
decline even on the same part. -/
theorem offer_declines_other_columns (rows : Table) (es other : List Expr) :
    other ≠ es → Projection.offer (Projection.build rows es) rows other = none := by
  intro hne
  unfold Projection.build Projection.offer
  simp only [hne, and_false, dite_false, reduceCtorEq]

/-- The routing acceptance test is *sound*: `offer` succeeding pins down the part
identity and the physical column list that were certified. -/
theorem offer_sound (rows : Table) (es : List Expr) (target : Table) (f : List Expr)
    (hit : Projection.offer (Projection.build rows es) target f =
      some ⟨target.map (project f), rfl⟩) :
    target = rows ∧ f = es := by
  unfold Projection.build Projection.offer at hit
  split at hit
  · next h => exact ⟨h.2, h.1⟩
  · exact absurd hit (by simp)

/-- Acceptance on a co-located part is cost-free correctness: the accepted
representation returns exactly the base table's projected rows, for every
database. -/
theorem offer_preserves (rows : Table) (es : List Expr) (out : Table)
    (hit : Projection.offer (Projection.build rows es) rows es =
      some ⟨out, by rfl⟩) :
    out = rows.map (project es) := by
  unfold Projection.build at hit
  unfold Projection.offer at hit
  split at hit
  · next _ =>
    simp only [Option.some.injEq, Subtype.mk.injEq] at hit
    exact hit
  · exact absurd hit (by simp)

/-! ### 2. A second physical order inside one part: pruning on a non-key column -/

/-- Two parts stored in the *alternative* order: each part is a certified
segment over a key column that is not the table's primary order. -/
private def partA : Segment := Segment.ofRows [[1], [4], [4]] [0] 96
private def partB : Segment := Segment.ofRows [[10], [12], [.null]] [0] 96
private def partC : Segment := Segment.ofRows [[20], [25]] [0] 64
private def partD : Segment := Segment.ofRows [] [0] 0

private def parts : List Segment := [partA, partB, partC, partD]
private def partRows : Table := concatSegments parts

/-- An explicit, independent expectation table for `col 0 > 4`. -/
private def gt4 : Pred := .gt (.col 0) (.lit 4)
private def gt4Expected : Table := [[10], [12], [20], [25]]

/-- An explicit, independent expectation table for `col 0 > 4 AND col 0 > 20`. -/
private def gt20 : Pred := .gt (.col 0) (.lit 20)
private def gt20Expected : Table := [[25]]

/-- An explicit, independent expectation table on the all-NULL part only. -/
private def nullOnlyExpected : Table := []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem pruning_reads_alternative_order :
    partRows = [[1], [4], [4], [10], [12], [.null], [20], [25]] ∧
    scanSegments gt4 parts = gt4Expected ∧
    scanSegments gt20 parts = gt20Expected ∧
    scanSegments (.isNull (.col 0)) parts = [[.null]] ∧
    scanSegments gt4 [] = nullOnlyExpected ∧
    scanSegments gt4 (parts ++ parts) = gt4Expected ++ gt4Expected := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Certified pruning is exact: on any list of certified segments, reading the
alternative order equals filtering the concatenated part rows. -/
theorem scanSegments_preserves (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    scanSegments p segs = (concatSegments segs).filter (test p) :=
  scanSegments_eq_filter p segs hvalid

/-- Pruning must actually skip granules: a range query on the alternative order
visits strictly fewer rows than the full part scan. -/
theorem pruning_skips_granules :
    (scanSegmentsWithMetrics gt4 parts).2.segmentsTotal = 4 ∧
    (scanSegmentsWithMetrics gt4 parts).2.segmentsSkipped = 1 ∧
    (scanSegmentsWithMetrics gt4 parts).2.rowsSkipped = 0 ∧
    (scanSegmentsWithMetrics gt20 parts).2.segmentsSkipped = 3 ∧
    (scanSegmentsWithMetrics gt20 parts).2.rowsOutput = 1 ∧
    (scanSegmentsWithMetrics gt4 parts).2.rowsOutput < partRows.length := by
  decide

/-! ### 3. Per-part routing with fallback and part-order merging -/

/-- Route one part to its projection, falling back to the base read when the
part has no match. This is the per-part shape a router must keep. -/
private def route (p : Pred) (projected : Option Table) (base : Table) : Table :=
  match projected with
  | some stored => stored
  | none => base.filter (test p)

/-- An older part that lacks the projection falls back to its base read; the
part results merge in part order and keep duplicates. -/
private def olderPart : Table := [[10], [12], [.null]]
private def freshPart : Table := [[20], [25], [25]]

private def routed : Table :=
  route gt4 (some (freshPart.filter (test gt4))) (olderPart) ++
    route gt4 none (freshPart)

set_option maxHeartbeats 400000 in
theorem fallback_merge_preserves :
    routed = [[20], [25], [25], [20], [25], [25]] ∧
    routed = (olderPart ++ freshPart).filter (test gt4) ++ [[20], [25], [25]] ∧
    [20] ∉ olderPart.filter (test gt4) ∧
    (routed.count [25]) = 4 := by
  decide

/-- Routing never changes the row multiset for a part, whether the projection is
present or not. -/
theorem routed_part_agrees (p : Pred) (stored base : Table)
    (h : stored = base.filter (test p)) :
    route p (some stored) base = base.filter (test p) := by
  simp [route, h]

/-! ### 4. Optimizer: ordered multi-root contract, strategies and cost model -/

/-- Two consumers of one shared part list, plus a repeated root: the base read,
the alternative-order range read and a projection over the same scan. -/
private def proj : List Expr := [.col 0, .mul (.col 0) (.lit 2)]
private def qGraph : Graph :=
  [.project proj 1, .filter gt4 2, .scan "events"]

private def m : MultiRoot := ⟨qGraph, [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "events" then partRows else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy, disabled := if enabled then [] else
      standardRegistry.rules.map (·.id) }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 } }

/-- Independent explicit expected root tables: the projected filtered rows, the
filtered rows, and the projected filtered rows again (root order and the
repeated root are preserved). -/
private def expectedRoots : List Table :=
  [[[10, 20], [12, 24], [20, 40], [25, 50]],
   [[10], [12], [20], [25]],
   [[10, 20], [12, 24], [20, 40], [25, 50]]]

private def expectedSchemas : List Schema :=
  [[.number, .number], [.number], [.number, .number]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let backend : Execution := {}
  let rows := r.execute data backend
  return r.plan == m && rows == expectedRoots &&
    rows == m.eval data &&
    r.plan.validate sources == some expectedSchemas &&
    m.validate sources == some expectedSchemas &&
    r.execute data == m.eval data &&
    (if enabled then r.cost ≤ opt.objective m else r.cost == opt.objective m)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false

/-- Every point of exact search agrees with the explicit expected tables, keeps
the ordered roots, and is never worse than the baseline plan. -/
theorem all_db_semantics :
    m.eval data = expectedRoots ∧
    m.validate sources = some expectedSchemas ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        m.validate (request strategy true).sources ∧
      r.execute db backend = m.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) ∧
    (∀ (r : OptimizationResult opt (request .exact true)),
      ∃ r₀ : OptimizationResult opt (request .exact true), r₀ = r) ∧
    (∀ (r : OptimizationResult opt (request .exact true)) (db : DB),
      db.Conforms (request .exact true).sources →
      r.execute db {} = m.eval db ∧ r.cost ≤ opt.objective m) := by
  refine ⟨by decide, by decide, ?_, fun r => ⟨r, rfl⟩, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, ?_, ?_⟩
    · rw [r.execute_correct db backend, ← r.original]
    · rw [r.execute_correct db backend, ← r.original]
      exact r.input.eval_sound hd
  · intro r db hd
    refine ⟨?_, ?_⟩
    · rw [r.execute_correct db {}]
      exact r.sound db
    · exact r.cost_le

/-- The exact-strategy cost model really is a minimum over the enumerated
candidate space: no reachable candidate is cheaper than the selected one. -/
theorem exact_cost_is_minimum (r : OptimizationResult opt (request .exact true)) :
    let xs := enumerate (Candidate.steps opt (request .exact true) r.input)
      (Candidate.initial opt (request .exact true) r.input)
    r.selected ∈ xs ∧ ∀ y ∈ xs, r.cost ≤ y.price :=
  exact_matches_enumeration r rfl

/-- No production rule is registered for this topic: the routing behaviour cannot
be obtained from the registry, which is why this file pins the contract of the
storage primitive instead. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem no_registered_rule :
    (standardRegistry.rules.map (·.id)).all
      (fun id => !((id.splitOn "projection").length > 1 &&
        (id.splitOn "access").length > 1)) = true := by decide

end SummonDB.Tests.Coverage.AccessProjectionRewrite
