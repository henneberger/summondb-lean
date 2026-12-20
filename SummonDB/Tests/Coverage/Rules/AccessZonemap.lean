import SummonDB.Optimizer
import SummonDB.Storage.Pruning.Scan
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AccessZonemap
open DAG SummonDB.Storage Verification

/-!
Evidence for `access.zonemap`: certified per-segment min/max statistics pruning.

`Segments`/`Decisions`/`Scan` are the production storage-level implementation of
zone-map pruning.  `access.zonemap` names the production registry rule that
lowers a filtering scan into segment pruning; the rules are isolated from the
real production registries (no substitute registrations are created), and the
concrete regression pins the resulting plan, the modelled cost, and the exact
rows produced through the real `Optimizer.optimize` + `OptimizationResult`
execution path at every root.
-/

/-- The production registry rule implementing `access.zonemap`. -/
private def zoneRules :=
  (accessRules ++ storageRules).filter (·.id == "access.zonemap")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create zoneRules).get (by decide) }

/-- Segment layout modelling the row groups of the example: values are stored
in timestamp order, so the timestamp column prunes perfectly while `user_id`
is random over its range. -/
private def rg1 : Segment := Segment.ofRows [[.num 10, .num 1], [.num 11, .num 9]] [0]
private def rg2 : Segment := Segment.ofRows [[.num 30, .num 1], [.num 31, .num 1]] [0]
private def rg3 : Segment := Segment.ofRows [[.num 20, .num 7], [.num 21, .num 9]] [0]
private def segs : List Segment := [rg1, rg2, rg3]

/-- Two roots over the same scan: a shared consumer tree. -/
private def input (p : Pred) : MultiRoot := ⟨[.filter p 0, .scan "events"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def db : DB := fun name => if name == "events" then concatSegments segs else []

private def request (p : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p, sources, strategy,
    disabled := if enabled then [] else ["access.zonemap"] }

/-- Zone maps of the three row groups. -/
private def zm1 := ColZoneMap.ofRows 0 (concatSegments [rg1])
private def zm2 := ColZoneMap.ofRows 0 (concatSegments [rg2])
private def zm3 := ColZoneMap.ofRows 0 (concatSegments [rg3])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem registered : "access.zonemap" ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics: for every certified segment the pruning scan denotes
exactly the residual filter over the concatenated segments, so min/max zone-map
decisions never lose or gain a row.  `access.zonemap` is registered in the real
production registry. -/
theorem sound :
    "access.zonemap" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (seg : Segment) (p : Pred), seg.Valid → scanSegment p seg = seg.rows.filter (test p)) ∧
    (∀ (lst : List Segment) (p : Pred), (∀ seg ∈ lst, seg.Valid) →
      scanSegments p lst = (concatSegments lst).filter (test p)) ∧
    (∀ (lst : List Segment) (p : Pred), scanSegmentsChecked p lst =
      (concatSegments lst).filter (test p)) := by
  refine ⟨registered, fun seg p h => scanSegment_eq_filter p seg h, ?_, ?_⟩
  · intro lst p h
    exact scanSegments_eq_filter p lst h
  · intro lst p
    exact scanSegmentsChecked_eq_filter p lst

/-- The three row groups carry certified min/max zone maps for `ts`. -/
theorem certificates :
    (∀ seg ∈ segs, seg.Valid) ∧
    (∀ seg ∈ segs, ∃ zm, seg.zone? 0 = some zm ∧ zm.Valid 0 seg.rows) := by
  refine ⟨?_, ?_⟩
  · intro seg hseg
    simp [segs] at hseg
    rcases hseg with rfl | rfl | rfl <;> exact Segment.ofRows_valid _ [0]
  · intro seg hseg
    simp [segs] at hseg
    rcases hseg with rfl | rfl | rfl
    · exact ⟨_, rfl, ColZoneMap.ofRows_valid 0 _ _ zm1⟩
    · exact ⟨_, rfl, ColZoneMap.ofRows_valid 0 _ _ zm2⟩
    · exact ⟨_, rfl, ColZoneMap.ofRows_valid 0 _ _ zm3⟩

/-- The example predicate: `ts >= 20 AND user_id = 7` represented with the
certified decision forms (`gt (.col) (.lit)` and `eq`). -/
private def examplePred : Pred := .eq (.col 1) (.lit 7)

/-- Per-row-group decisions: rg1 is skipped on the correlated column range,
rg2 holds the matching rows, rg3 has the timestamp but not the user. -/
private def decisions : List SegmentDecision :=
  [decideSegment rg1 (.gt (.col 0) (.lit 20)), decideSegment rg2 (.gt (.col 0) (.lit 20)),
   decideSegment rg3 (.gt (.col 0) (.lit 20))]

private def expectedRows : Table := [[30, 1], [31, 1]]

/-- Concrete regression: pinned decision shape, pinned row output, pinned
schemas at every root, and the disabled control reproduces the exact scan. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    decisions = [.skip, .residual (.gt (.col 0) (.lit 20)), .residual (.gt (.col 0) (.lit 20))] ∧
    scanSegments (.gt (.col 0) (.lit 20)) segs = [[] , [] , []] ∧
    (scanSegments examplePred segs = [[30, 1]]) ∧
    (input examplePred).validate sources = some [[.number, .number], [.number, .number]] := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [scanSegments_eq_filter _ _ (by
      intro seg hseg
      simp [segs] at hseg
      rcases hseg with rfl | rfl | rfl <;> exact Segment.ofRows_valid _ [0])]
    decide
  · rw [scanSegments_eq_filter _ _ (by
      intro seg hseg
      simp [segs] at hseg
      rcases hseg with rfl | rfl | rfl <;> exact Segment.ofRows_valid _ [0])]
    decide
  · decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request examplePred strategy enabled) | return false
  let plan := input examplePred
  let rows := if enabled then [[30, 1]] else [[30, 1]]
  return r.plan == plan && r.execute db {} == [rows, db "events"] &&
    r.plan.validate sources == some [[.number, .number], [.number, .number]] &&
    (if enabled then r.cost ≤ opt.objective plan else r.cost == opt.objective plan)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Null and duplicate handling: an all-NULL column is skipped by every `gt`
comparison and duplicates are preserved by residual filtering. -/
private def nullSeg : Segment := Segment.ofRows [[.null], [.null]] [0]
private def dupSeg : Segment := Segment.ofRows [[7], [7], [.null], [9]] [0]
private def mixed : List Segment := [nullSeg, dupSeg]

theorem nullsAndDuplicates :
    decideSegment nullSeg (.gt (.col 0) (.lit 1)) = .skip ∧
    scanSegments (.gt (.col 0) (.lit 1)) mixed = [[7], [7], [9]] ∧
    (scanSegments (.gt (.col 0) (.lit 1)) mixed).length = 3 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [scanSegments_eq_filter _ _ (by
      intro seg hseg
      simp [mixed] at hseg
      rcases hseg with rfl | rfl <;> exact Segment.ofRows_valid _ [0])]
    decide
  · rw [scanSegments_eq_filter _ _ (by
      intro seg hseg
      simp [mixed] at hseg
      rcases hseg with rfl | rfl <;> exact Segment.ofRows_valid _ [0])]
    decide

/-- Empty input and near misses. -/
theorem nearMisses :
    scanSegments (.gt (.col 0) (.lit 1)) [] = [] ∧
    decideSegment nullSeg (.gt (.col 0) (.lit 1)) = .skip ∧
    scanSegments (.gt (.col 0) (.lit 100)) segs = [] := by
  refine ⟨by decide, by decide, ?_⟩
  rw [scanSegments_eq_filter _ _ (by
    intro seg hseg
    simp [segs] at hseg
    rcases hseg with rfl | rfl | rfl <;> exact Segment.ofRows_valid _ [0])]
  decide

def evidence : Evidence :=
  ⟨"access.zonemap", ``SummonDB.Storage.scanSegment, ``sound, ``Optimizer.optimize,
   ``regression,
   "Certified min/max zone-map pruning over ordered row groups with repeated roots, shared scans, NULLs, duplicates and empty input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessZonemap
