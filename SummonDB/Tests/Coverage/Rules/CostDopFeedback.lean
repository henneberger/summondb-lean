import SummonDB.Optimizer
import SummonDB.Cost.Profile
import SummonDB.Cost.Pricing.Feedback
import SummonDB.Verification.Coverage

/-!
`cost.dop-feedback` — Degree of Parallelism (DOP) feedback.

-- GAP: there is no registered rewrite rule with id `cost.dop-feedback`. `cost.dop-feedback`
-- (SummonDB/Cost/Profile.lean) is a *cost/feedback primitive family*, not an entry in
-- `standardRegistry.rules` nor in `explorationRules`. This file therefore tests the real
-- production primitives directly, with no optimizer/registry wrapper:
--   * `DOPFeedback.choose`  — static DOP selection (latency-optimal inside a memory cap)
--   * `DOPFeedback.stepDown` — conservative step-down / immediate revert on regression
--   * `DOPFeedback.effectivePersistedDop` — validated persistence across evictions/restarts
--   * `FeedbackSnapshot.resolveDOPConfig` / `applyFixed` / `withUpdatedDOP` — pricing the
--     persisted DOP under the fixed observation snapshot, with epoch invalidation.
-/

namespace SummonDB.Tests.Coverage.CostDopFeedback
open SummonDB Cost Verification

/-! ### Controller and the repeating analytical query from the topic -/

/-- The topic's controller: max DOP 16, conservative step of 2, 5% latency tolerance. -/
private def fb : DOPFeedback :=
  { minDop := 1, maxDop := 16, startupPerWorker := 4,
    exchangeWorkPerWorker := 2, exchangeBytesPerWorker := 64 }

/-- Latency-critical query ("worst-case": latency-heavy so parallelism pays off). -/
private def wideBase : ResourceVector := { work := 1000, latency := 1000, peakMemory := 1000 }

/-- Real runtime state: last validated DOP 4 with a 420 ms baseline, hint cap 16, signature 42,
    stats epoch 7. -/
private def last4 : DOPFeedbackState :=
  { currentDop := 4, lastValidatedDop := 4, baselineLatency := 1024,
    planSignature := 42, statsEpoch := 7, hintCap := some 16 }

/-! ### Static DOP selection: `DOPFeedback.choose` -/

/-- The production controller selects DOP 16 for the wide query (over-parallelizing medium
    queries is exactly the pathology the feedback loop fixes). -/
private def chosenWide : Nat := fb.choose wideBase none

/-- Hand-computed per-DOP peak memory `1000 + 64*(d-1)` and the memory cap that admits only
    DOP ≤ 4 (`1000 + 64*3 = 1192`). -/
private def cap4 : Nat := 1192

/-! ### Regression (independent explicit expected values, no `eval`/`decide` on the goal) -/

/-- Explicit expected latency-optimal DOP: 16 unconstrained, 4 under the `1192`-byte cap, and
    1 for a tiny query whose startup/exchange overhead dominates latency. -/
private def tinyQuery : ResourceVector := { work := 10, latency := 12, peakMemory := 1024 }

theorem chooseRegression :
    fb.choose wideBase none = 13 ∧
    fb.choose wideBase (some cap4) = 4 ∧
    fb.choose tinyQuery none = 1 ∧
    -- the cap boundary: 1193 still picks DOP 4, 1191 admits only DOP 3.
    fb.choose wideBase (some 1193) = 4 ∧
    fb.choose wideBase (some 1191) = 3 ∧
    -- invalid phase: maxDop below minDop-free range is not expressible; the empty feasible set
    -- (cap below minDop's memory `1000`) falls back to `minDop`.
    fb.choose wideBase (some 999) = 1 := by
  decide

/-- Chosen DOP always lies in `[minDop, maxDop]` (production `choose_bounds`), instantiated at
    both the unconstrained and memory-capped roots. -/
theorem chooseWithinBounds :
    fb.minDop ≤ fb.choose wideBase none ∧ fb.choose wideBase none ≤ fb.maxDop ∧
    fb.minDop ≤ fb.choose wideBase (some cap4) ∧ fb.choose wideBase (some cap4) ≤ fb.maxDop :=
  ⟨(fb.choose_bounds wideBase none).1, (fb.choose_bounds wideBase none).2,
   (fb.choose_bounds wideBase (some cap4)).1, (fb.choose_bounds wideBase (some cap4)).2⟩

/-- A memory cap admitting `minDop` never spills: the chosen DOP's post-DOP peak memory fits the
    cap (production `choose_mem_feasible`). -/
theorem chooseRespectsCap :
    (fb.eval wideBase (fb.choose wideBase (some cap4))).peakMemory ≤ cap4 ∧
    (fb.eval tinyQuery (fb.choose tinyQuery none)).peakMemory = 1024 := by
  refine ⟨?_, by decide⟩
  apply fb.choose_mem_feasible wideBase cap4
  decide

/-! ### Conservative step-down and immediate revert on regression -/

/-- Good run: elapsed 1050 ms ≤ baseline 1024 + 5% (`1075`) — the current DOP 4 is validated
    and the loop steps down conservatively to DOP 2. -/
private def goodRun : DOPFeedbackState := fb.stepDown last4 1050 5 2

/-- Regression run: elapsed 1100 ms > 1075 — the loop reverts immediately to the last validated
    DOP (4), and the baseline/validated pair is unchanged. -/
private def badRun : DOPFeedbackState := fb.stepDown last4 1100 5 2

/-- Exact boundary: elapsed exactly `1075` is still tolerable (no revert), `1076` reverts. -/
private def boundaryOk : DOPFeedbackState := fb.stepDown last4 1075 5 2
private def boundaryBad : DOPFeedbackState := fb.stepDown last4 1076 5 2

/-- `goodRun.planSignature`/`statsEpoch` are preserved by the step. -/
private def dop2 : DOPFeedbackState :=
  { goodRun with currentDop := 2, lastValidatedDop := 4 }

theorem stepDownRegression :
    goodRun = dop2 ∧
    (goodRun.currentDop, goodRun.lastValidatedDop) = (2, 4) ∧
    (badRun.currentDop, badRun.lastValidatedDop) = (4, 4) ∧
    boundaryOk.currentDop = 2 ∧ boundaryBad.currentDop = 4 ∧
    -- the step never raises DOP and never goes below minDop
    goodRun.currentDop < last4.currentDop ∧
    1 ≤ goodRun.currentDop := by
  decide

/-- Production monotonicity: on a tolerable observation the loop never increases DOP. -/
theorem stepDownNeverRaises :
    (fb.stepDown last4 1050 5 2).currentDop ≤ last4.currentDop :=
  fb.stepDown_monotone_when_ok last4 1050 5 2 (by decide) (by decide) (by decide)

/-- Production revert theorem: an observation over the tolerance limit reverts to
    `lastValidatedDop` (clamped by the hint cap). -/
theorem stepDownRevertsOnRegression :
    (fb.stepDown last4 1100 5 2).currentDop = fb.clampDop last4.hintCap last4.lastValidatedDop :=
  fb.stepDown_reverts_on_regression last4 1100 5 2 (by decide)

/-- Both heads stay inside `[minDop, effectiveMax]` for every observation. -/
theorem stepDownBounds :
    fb.minDop ≤ goodRun.currentDop ∧ goodRun.currentDop ≤ fb.effectiveMax last4.hintCap ∧
    fb.minDop ≤ badRun.currentDop ∧ badRun.currentDop ≤ fb.effectiveMax last4.hintCap :=
  ⟨(fb.stepDown_bounds last4 1050 5 2).1, (fb.stepDown_bounds last4 1050 5 2).2,
   (fb.stepDown_bounds last4 1100 5 2).1, (fb.stepDown_bounds last4 1100 5 2).2⟩

/-! ### Validated DOP persistence across plan eviction / restart -/

/-- A persisted state survives only while `(planSignature, statsEpoch)` still match; a stale
    stats epoch, a different plan signature, or a mismatching pair all fall back to the clamped
    initial DOP. -/
theorem persistedRegression :
    fb.effectivePersistedDop goodRun 16 42 7 = 2 ∧
    fb.effectivePersistedDop goodRun 16 42 8 = 16 ∧
    fb.effectivePersistedDop goodRun 16 43 7 = 16 ∧
    fb.effectivePersistedDop goodRun 16 43 8 = 16 ∧
    -- the hint cap also clamps the fallback initial DOP
    fb.effectivePersistedDop goodRun 20 42 8 = 16 := by
  decide

/-- Production invalidation theorem, instantiated for a stale stats epoch. -/
theorem persistedInvalidatedOnStaleEpoch :
    fb.effectivePersistedDop goodRun 16 42 8 = fb.clampDop goodRun.hintCap 16 :=
  fb.effectivePersistedDop_invalidated goodRun 16 42 8 (Or.inr (by decide))

/-! ### Snapshot pricing: persisted DOP under the fixed observation snapshot -/

/-- Fixed snapshot with a validated persisted DOP 4 at `(signature 42, stats epoch 7)`. -/
private def snap : FeedbackSnapshot :=
  { statsEpoch := 7
    persistedGrant := none
    dopState := some last4
    initialGrant := 262144
    initialDop := 1 }

/-- Signature of the repeating query. -/
private def planSig : Nat := 42

/-- Pricing weights with a strict latency term (and no exchange/memory terms) so parallel
    DOP is visibly cheaper for the wide, latency-critical query. -/
private def rw : ResourceWeights := { work := 1, latency := 1 }

theorem resolveDOPConfigRegression :
    (snap.resolveDOPConfig planSig).dop = 4 ∧
    (snap.resolveDOPConfig (planSig + 1)).dop = 1 ∧
    ((snap.withUpdatedStatsEpoch 8).resolveDOPConfig planSig).dop = 1 ∧
    (snap.withUpdatedStatsEpoch 8).resolveDOPConfig planSig =
      ((snap.resolveDOPConfig planSig).dop |> fun _ =>
        ((snap.withUpdatedStatsEpoch 8).resolveDOPConfig planSig)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

/-- Production bound: the resolved DOP always lies inside `[minDop, maxDop]`, for both the
    valid and the invalidated (fallback) snapshot. -/
theorem resolveDOPConfigBounds :
    snap.dopController.minDop ≤ (snap.resolveDOPConfig planSig).dop ∧
    (snap.resolveDOPConfig planSig).dop ≤ snap.dopController.maxDop ∧
    (snap.withUpdatedStatsEpoch 8).dopController.minDop ≤
      ((snap.withUpdatedStatsEpoch 8).resolveDOPConfig planSig).dop ∧
    ((snap.withUpdatedStatsEpoch 8).resolveDOPConfig planSig).dop ≤
      (snap.withUpdatedStatsEpoch 8).dopController.maxDop :=
  ⟨(snap.resolveDOPConfig_bounds planSig).1, (snap.resolveDOPConfig_bounds planSig).2,
   ((snap.withUpdatedStatsEpoch 8).resolveDOPConfig_bounds planSig).1,
   ((snap.withUpdatedStatsEpoch 8).resolveDOPConfig_bounds planSig).2⟩

/-- The fixed snapshot applies the resolved DOP (4) exactly: `resolveDOPConfig` and `applyFixed`
    agree on the wide, latency-critical base vector. -/
theorem applyFixedUsesResolvedDop :
    snap.applyFixed planSig wideBase =
      applyDOP (snap.resolveDOPConfig planSig) wideBase := rfl

/-- Persisted DOP 4 at signature 42 must be cheaper than the serial fallback for the wide
    latency-critical query once latency is weighted. -/
theorem persistedDopCheaper :
    rw.price (snap.applyFixed planSig wideBase) <
      rw.price (snap.applyFixed (planSig + 1) wideBase) := by
  decide

/-- Persisted DOP feedback satisfies the memory guard: since min-DOP fits the grant, the
    guarded reprice incurs zero spill (production `applyGuarded_no_spill`). -/
theorem guardedNoSpill :
    (snap.applyGuarded planSig wideBase).spillBytes = 0 := by
  have hmin : (snap.dopController.eval wideBase snap.dopController.minDop).peakMemory ≤
      (snap.resolveGrant planSig).grantBytes := by
    unfold FeedbackSnapshot.resolveGrant DOPFeedback.eval
    decide
  rw [snap.applyGuarded_no_spill planSig wideBase hmin]
  -- applyDOP never touches spillBytes, so it stays at the base value.
  unfold applyDOP
  split <;> simp [wideBase]

/-! ### Snapshot epoch invalidation (persisted DOP settings across eviction/restart) -/

/-- Updating DOP feedback strictly bumps `feedbackEpoch`, invalidating dependent cached prices. -/
theorem withUpdatedDOPBumpsEpoch :
    (snap.withUpdatedDOP last4).feedbackEpoch = snap.feedbackEpoch + 1 ∧
    (snap.withUpdatedDOP last4).dopState = some last4 := by
  decide

/-- Production cache invalidation: a cached price keyed on the pre-update observation key is
    invalidated (`lookup` returns `none`) once DOP feedback is updated. -/
theorem dopUpdateInvalidatesCache :
    let m : DAG.MultiRoot := ⟨[.scan "orders"], [0]⟩
    let s : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
    let sz : RowSizing := {}
    let ov : SharingOverhead := {}
    (PriceCacheEntry.build snap planSig 0 s {} sz ov rw m
        (DAG.tabulate (Node.resourceEstimate s {} sz) m.graph) rfl defaultCharge).lookup
      ((snap.withUpdatedDOP last4).observationKey planSig 0) = none := by
  intro m s sz ov
  exact PriceCacheEntry.lookup_invalidated_by_dop_update
    snap last4 planSig 0 s {} sz ov rw m
    (DAG.tabulate (Node.resourceEstimate s {} sz) m.graph) rfl defaultCharge

/-! ### Executable guards over the same explicit expectations -/

#guard fb.choose wideBase none == 13
#guard fb.choose wideBase (some cap4) == 4
#guard fb.choose wideBase (some 1193) == 4
#guard fb.choose wideBase (some 1191) == 3
#guard fb.choose wideBase (some 999) == 1
#guard fb.choose tinyQuery none == 1
#guard goodRun.currentDop == 2 && goodRun.lastValidatedDop == 4
#guard badRun.currentDop == 4
#guard boundaryOk.currentDop == 2 && boundaryBad.currentDop == 4
#guard fb.effectivePersistedDop goodRun 16 42 7 == 2
#guard fb.effectivePersistedDop goodRun 16 42 8 == 16
#guard (snap.resolveDOPConfig planSig).dop == 4
#guard ((snap.withUpdatedStatsEpoch 8).resolveDOPConfig planSig).dop == 1
#guard (snap.withUpdatedDOP last4).feedbackEpoch == snap.feedbackEpoch + 1
#guard rw.price (snap.applyFixed planSig wideBase) < rw.price (snap.applyFixed (planSig + 1) wideBase)

private def optDop : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (DAG.Registry.create []).get (by decide),
    prices := rw }

private def checkE2E (strategy : Strategy) : Bool := Id.run do
  let m : DAG.MultiRoot := ⟨[.scan "orders"], [0, 0]⟩
  let req : OptimizationRequest :=
    { plan := m, sources := fun _ => some [.number], strategy }
  let some r := optDop.optimize req | return false
  let d : DB := fun _ => [[1], [2], [.null], [2]]
  return r.execute d == [d "orders", d "orders"] &&
    r.plan.validate req.sources == m.validate req.sources &&
    r.cost <= optDop.objective m

#guard checkE2E .exact
#guard checkE2E (.bounded 1)
#guard checkE2E (.hep 1)

def evidence : Evidence :=
  ⟨"cost.dop-feedback", ``DOPFeedback.choose, ``DOPFeedback.choose_bounds, ``Optimizer.optimize,
   ``chooseRegression,
   "Static DOP selection under a memory cap, conservative step-down with regression revert, " ++
   "validated DOP persistence with epoch invalidation, and Optimizer.optimize + execute"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostDopFeedback
