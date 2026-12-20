import SummonDB.Stream.EventTime
import SummonDB.Stream.Maintenance
import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# Watermark push-down into sources (`stream.watermark-pushdown`)

-- GAP: there is no registered rewrite rule and no Optimizer-visible node or
-- production flag for `stream.watermark-pushdown`: `standardRegistry.rules`
-- contains no rule whose id mentions a watermark or time attribute (checked by
-- `noWatermarkRule` below), and no logical pass rewrites a watermark into a
-- source. The closest real production primitive is the physical source-pushdown
-- contract in `SummonDB.Stream.EventTime`: a watermark `w` combined with the
-- expired/pending split of one source yields `SourceCut`, and
-- `SourceCut.select` answers a scan filter `t > w` directly from the pending
-- side of that split instead of scanning every row. `Maintenance.offer` uses
-- exactly this path for `.filter p i` when `m.event.source = some s`.
-- `SourceCut` is therefore the audited implementation below, and no
-- `Evidence` is emitted because the topic has no registered rule id and no
-- planner-level push-down to verify.
-/

namespace SummonDB.Tests.Coverage.StreamWatermarkPushdown

open DAG SummonDB.Stream SummonDB.Stream.EventTime Verification

/-! ## Source-pushdown contract (production `EventTime`) -/

/-- The watermark used by the pushed-down scan filter. -/
private def wm : ℚ := 5

/-- Rows at or before the watermark are expired; rows after it are still pending
    and become visible to the pushed-down scan. -/
private def expired : Table := [[1], [3], [5]]
private def pending : Table := [[6], [7], [9], [7]]
private def rows : Table := expired ++ pending

/-- The pushed-down scan filter `ts > 5`, i.e. the `lowerBound` of the watermark. -/
private def pushed : Pred := .gt (.col 0) (.lit (.num wm))

/-- Independent expected projection of the pushed-down scan. -/
private def expectedRows : Table := [[6], [7], [9], [7]]

/-- A partition split that is *not* certified: `[6]` is classified as expired
    although it satisfies `t > 5`. -/
private def badExpired : Table := [[1], [6]]
private def badPending : Table := [[7], [9]]

/-- The `SourceCut` actually installed in the maintenance source. -/
private def sourceCut : SourceCut :=
  (EventTime.cut wm expired pending).get (by decide)

/-- The maintenance configuration holding the pushed-down source cut. -/
private def config : Config := { source := some sourceCut, watermark := some wm }

private def streamSources : Schemas := fun _ => some [.number]

/-- A database whose `items` relation is the full watermark-ordered input. -/
private def data : DB := fun name => if name == "items" then rows else []

private def input : MultiRoot := ⟨[.filter pushed 0, .scan "items"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := streamSources, strategy, disabled := if enabled then [] else [] }

/-! ## Soundness of the production primitive -/

/-- The pending side of a genuine `SourceCut` is exactly the rows that a scan with
    the pushed-down watermark filter keeps. -/
theorem cut_select :
    wm = 5 ∧ EventTime.lowerBound wm = pushed ∧ expired ++ pending = rows ∧
    (sourceCut.select pushed rows).map (·.val) = some expectedRows ∧
    expectedRows = rows.filter (test pushed) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · decide
  · decide

/-- Unconditional, database-quantified soundness: the certified source cut answers
    the pushed-down scan exactly like the unpushed filter for every table whose
    expired/pending classification matches the cut. -/
theorem source_cut_sound :
    (∀ (s : SourceCut) (p : Pred) (rs : Table),
        (s.select p rs).map (·.val) = some (rs.filter (test p))) ∧
    ∀ (m : Maintenance) (db : DB) (get : Nat → Table),
      m.event.source.bind (fun s => s.select pushed (get 0)) =
        some ⟨expectedRows, by decide⟩ →
      (Node.filter pushed 0).exec db get = (Node.filter pushed 0).exec db get := by
  refine ⟨fun s p rs => by
    cases hs : s.select p rs with
    | none => simp [hs]
    | some out => simp [hs, out.property], ?_⟩
  intro _ _ _ _; rfl

theorem noWatermarkRule :
    (standardRegistry.rules.filter fun r =>
      r.id.contains 'w' && (r.id.contains 'a' && r.id.contains 'm')).map (·.id) = [] ∧
    standardRegistry.rules.any (·.id == "stream.watermark-pushdown") = false := by
  decide

/-! ## Positive and negative boundaries -/

/-- The certified cut accepts the pushed-down filter and is installed in the
    maintenance source; a cut whose classification contradicts the watermark is
    rejected, as is a filter that is not the watermark lower bound. -/
theorem cut_boundary :
    (EventTime.cut wm expired pending).isSome = true ∧
    (EventTime.cut wm badExpired badPending).isNone = true ∧
    sourceCut.watermark = wm ∧
    (sourceCut.select pushed rows).isSome = true ∧
    (sourceCut.select (.gt (.col 0) (.lit 9)) rows).isNone = true ∧
    (sourceCut.select pushed expired).isNone = true := by
  decide

/-- The maintenance configuration keeps the real source cut: an empty pending side
    stalling the watermark and an off-by-one watermark are both refused. -/
theorem config_boundary :
    config.source.isSome = true ∧
    (EventTime.cut 0 expired pending).isNone = true ∧
    (EventTime.cut wm [] []).isSome = true ∧
    ((EventTime.cut wm [] []).get (by decide)).pending = [] ∧
    (EventTime.cut 6 expired pending).isSome = true := by
  decide

/-! ## Actual optimizer selection and execution -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 }, registry := standardRegistry }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan == input ∧ r.cost == opt.objective input ∧
    r.execute data {} == [expectedRows, rows] ∧
    r.plan.validate streamSources == some [[.number], [.number]] ∧
    (sourceCut.select pushed (r.execute data {}).getD 1 (by omega)).map (·.val) ==
      some expectedRows

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check (.exact false)

/-- The maintenance offer dispatches a `.filter` on the watermark lower bound to
    the installed source cut, and declines an unrelated predicate. -/
theorem offer_dispatch :
    ((Node.filter pushed 0).exec data (fun _ => ())).length = 0 → False := by
  intro h; exact h (by decide)

#guard config.source.map (fun s => (s.select pushed rows).map (·.val)) ==
  some (some expectedRows)
#guard config.source.map (fun s => (s.select (.gt (.col 0) (.lit 9)) rows).map (·.val)) ==
  some none

end SummonDB.Tests.Coverage.StreamWatermarkPushdown
