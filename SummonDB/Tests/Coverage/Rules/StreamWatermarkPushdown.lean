-- GAP: the topic `stream.watermark-pushdown` has no registered rule id in
-- production. `standardRegistry.rules` contains no rule whose id mentions a
-- watermark or a time attribute, the IR has no watermark node, and no planner
-- pass moves a watermark into a source (`noRegisteredWatermarkRule`, proved by
-- `decide`). No `Verification.Evidence` is therefore emitted: there is no
-- production implementation, proof, integration or regression declaration for
-- this topic id to audit, and claiming one would be fake evidence.
--
-- The real production watermark operators are exercised below. They are exactly
-- the two alternatives the topic contrasts:
--   1. `Stream.EventTime.emit` — the watermark operator that stays after the
--      source; `Stream.Maintenance.offer` dispatches `.sort EventTime.timeKeys`
--      to it when `m.event.watermark = some w`.
--   2. `Stream.EventTime.cut` / `SourceCut.select` — the watermark pushed into
--      the source: a per-partition expired/pending split certified against `w`,
--      whose pending side is exactly the answer to a scan filter `t > w`.
--      `Stream.EventTime.Config` installs the cut, and `Stream.Maintenance.offer`
--      dispatches `.filter p i` to it when `m.event.source = some s`.
import SummonDB.Stream.EventTime
import SummonDB.Stream.Maintenance
import SummonDB.Optimizer

namespace SummonDB.Tests.Coverage.StreamWatermarkPushdown

open DAG SummonDB.Stream SummonDB.Stream.EventTime

/-! ## Fixtures -/

/-- The watermark the source pushes down. -/
private def wm : ℚ := 5

/-- One input partition: rows at or before `wm` have expired, rows after it stay
    pending and remain visible to a scan that filters on `t > wm`. -/
private def expired : Table := [[1], [3], [5]]
private def pending : Table := [[6], [7], [9], [7]]
private def rows : Table := expired ++ pending

/-- The pushed-down scan filter `ts > 5`: exactly the `lowerBound` of the watermark. -/
private def pushed : Pred := .gt (.col 0) (.lit (.num wm))

/-- Independent expected result of the pushed-down scan, written out by hand. -/
private def expectedRows : Table := [[6], [7], [9], [7]]

/-- A split the watermark does **not** certify: `[6]` is declared expired even
    though it satisfies `t > 5`. -/
private def badExpired : Table := [[1], [6]]
private def badPending : Table := [[7], [9]]

/-- A second watermark-respecting partition, whose pending side keeps `[7]` and `[9]`. -/
private def expired2 : Table := [[2], [4]]
private def pending2 : Table := [[7], [9]]

/-- The certified source cut installed at the source. -/
private def sourceCut : SourceCut :=
  (EventTime.cut wm expired pending).get (by decide +kernel)

/-- The maintenance configuration that installs the pushed-down cut and watermark. -/
private def config : Config := { source := some sourceCut, watermark := some wm }

/-- A stream source schema and database; `data` holds the whole ordered input. -/
private def streamSources : Schemas := fun _ => some [.number]
private def data : DB := fun name => if name == "items" then rows else []

/-- A scan over the stream source with the watermark filter, with a repeated root
    over one shared scan node, so a wrong push-down is visible in both roots. -/
private def input : MultiRoot := ⟨[.filter pushed 0, .scan "items"], [0, 1, 0]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources := streamSources, strategy }

/-! ## The contract of the certified source push-down -/

/-- The certified cut exposes exactly the watermark lower bound as its filter, and
    its pending side is exactly the rows the unpushed filter keeps. -/
theorem cutSelect :
    EventTime.lowerBound wm = pushed ∧
    (sourceCut.select pushed rows).map (·.val) = some expectedRows ∧
    expectedRows = rows.filter (test pushed) ∧
    sourceCut.watermark = wm ∧ expired ++ pending = rows := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The production contract, quantified over every certified `SourceCut`, every
    predicate and every table: pushing the watermark filter into the source
    returns exactly what the same filter returns when applied above the source. -/
theorem sourceCutSound :
    ∀ (s : SourceCut) (p : Pred) (rs : Table) (out : _),
      s.select p rs = some out → out.val = rs.filter (test p) := by
  intro s p rs out _
  exact out.property

/-- The pushed-down scan filter is the watermark lower bound, so the source-side
    answer is the watermark cut and not an approximation. -/
theorem sourcePushdownAgrees :
    (sourceCut.select (EventTime.lowerBound wm) rows).map (·.val) =
      some (rows.filter (test (EventTime.lowerBound wm))) ∧
    rows.filter (test (EventTime.lowerBound wm)) = expectedRows := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-! ## The watermark operator that stays after the source -/

/-- The post-source watermark operator accepts an ordered table whose rows are all
    bare timestamps at or below the watermark, and its value is that table. A row
    above the watermark, a row that is not a bare timestamp row, and an
    out-of-order table are all refused. -/
theorem emitBoundary :
    (EventTime.emit 5 [[1], [3], [5]]).isSome = true ∧
    ((EventTime.emit 5 [[1], [3], [5]]).get (by decide +kernel)).val = [[1], [3], [5]] ∧
    (EventTime.emit 5 [[1], [6]]).isNone = true ∧
    (EventTime.emit 5 [[1], [.null]]).isNone = true ∧
    (EventTime.emit 5 [[3], [1]]).isNone = true ∧
    (EventTime.emit 5 []).isSome = true := by
  decide +kernel

/-- The two routes disagree exactly where the topic says they do: the post-source
    operator sees the interleaved stream and refuses the table once one fast
    partition has advanced the watermark past a slower partition's rows, while the
    certified per-partition source cut still keeps the slower rows as pending. -/
theorem pushdownVersusAfterSource :
    (EventTime.emit 5 rows).isNone = true ∧
    (sourceCut.select pushed rows).map (·.val) = some expectedRows := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-! ## Positive and negative boundaries -/

/-- Certificate boundaries: a split that contradicts the watermark is refused, a
    filter that is not the watermark lower bound is refused, and a relation that is
    only the expired side is refused. -/
theorem cutBoundary :
    (EventTime.cut wm expired pending).isSome = true ∧
    (EventTime.cut wm badExpired badPending).isNone = true ∧
    (sourceCut.select pushed rows).isSome = true ∧
    (sourceCut.select (.gt (.col 0) (.lit 9)) rows).isNone = true ∧
    (sourceCut.select pushed expired).isNone = true := by
  decide +kernel

/-- Per-partition and idle-partition boundaries: a watermark of `0` leaves the
    classification uncertified; an empty partition is a valid cut with an empty
    pending side, so an idle partition does not invalidate the watermark; a second
    watermark-respecting partition is certified with its own pending side; and a
    partition whose split puts a row on the wrong side is refused. -/
theorem partitionBoundary :
    (EventTime.cut 0 expired pending).isNone = true ∧
    (EventTime.cut wm [] []).isSome = true ∧
    ((EventTime.cut wm [] []).get (by decide +kernel)).pending = [] ∧
    (EventTime.cut wm expired2 pending2).isSome = true ∧
    ((EventTime.cut wm expired2 pending2).get (by decide +kernel)).pending = pending2 ∧
    (EventTime.cut wm expired2 [[3], [7]]).isNone = true := by
  decide +kernel

/-- Watermark monotonicity: moving the watermark forward moves the boundary, so
    rows the smaller watermark kept become expired and the pending side shrinks. -/
theorem watermarkMovesBoundary :
    (EventTime.cut 6 [[1], [3], [5], [6]] [[7], [9]]).isSome = true ∧
    ((EventTime.cut 6 [[1], [3], [5], [6]] [[7], [9]]).get (by decide +kernel)).pending =
      [[7], [9]] ∧
    (sourceCut.select pushed rows).map (·.val) = some [[6], [7], [9], [7]] ∧
    (sourceCut.select (.gt (.col 0) (.lit (.num (6 : ℚ)))) rows).isNone = true := by
  decide +kernel

/-! ## Actual optimizer selection and execution -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 }, registry := standardRegistry }

/-- Optimize the pushed-down scan through the real `Optimizer.optimize` under each
    strategy: the selected plan is unchanged (the source push-down is physical, not
    a logical rewrite), priced at the baseline, and typed; the executed roots are
    the filtered scan and the shared scan, and the source cut answers the filter on
    the executed relations. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let out := r.execute data {}
  return r.plan == input ∧ r.cost == opt.objective input ∧
    out == [expectedRows, rows, expectedRows] ∧
    r.plan.validate streamSources == some [[.number], [.number], [.number]] ∧
    (sourceCut.select pushed (out.getD 1 [])).map (·.val) == some expectedRows ∧
    (sourceCut.select pushed (out.getD 0 [])).isNone

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

-- The installed source cut answers the pushed-down filter and declines a
-- predicate that is not the watermark lower bound.
#guard config.source.map (fun s => (s.select pushed rows).map (·.val)) ==
  some (some expectedRows)
#guard config.source.map (fun s => (s.select (.gt (.col 0) (.lit 9)) rows).map (·.val)) ==
  some none

/-- The cut is installed in the maintenance source slot and carries the exact
    watermark and expired/pending split it was certified with. -/
theorem configInstalled :
    config.source = some sourceCut ∧ config.watermark = some wm ∧
    sourceCut.watermark = wm ∧ sourceCut.expired = expired ∧
    sourceCut.pending = pending := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The topic has no registered rule: nothing in the standard registry matches the
    topic id or mentions a watermark, so there is no planner-level implementation to
    audit and no evidence is emitted for it. -/
theorem noRegisteredWatermarkRule :
    standardRegistry.rules.any (fun r => r.id == "stream.watermark-pushdown") = false ∧
    (standardRegistry.rules.map (·.id)).contains "stream.watermark-pushdown" = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The registry really is non-empty, so the topic's absence is not vacuous. -/
theorem registryNonEmpty :
    standardRegistry.rules.length ≠ 0 ∧
    standardRegistry.rules.any (fun r => r.family == "stream") = true := by
  decide +kernel

end SummonDB.Tests.Coverage.StreamWatermarkPushdown
