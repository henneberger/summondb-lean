import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostMemoryGrantFeedback
open DAG Cost Verification

/-!
# cost.memory-grant-feedback

`cost.memory-grant-feedback` is a *pricing* concern, not a rewrite rule: there is no
registered `DAG.Rule` with that identifier. `standardRegistry` is built from the
`*Family` rule lists (`SummonDB/Rules/Schedule.lean`), which contain no cost/feedback rule.

-- GAP: no registered production rule ID `cost.memory-grant-feedback`. The topic's actual
-- production primitives are the memory-grant feedback controllers in
-- `SummonDB/Cost/Profile.lean` (`MemoryGrantFeedback.adjust` / `adjustPercentile` /
-- `stabilize` / `applyPressure`, `PersistedGrantFeedback.effectiveGrant`,
-- `applyMemoryGrant`) and their snapshot integration behind the real optimizer pipeline
-- (`FeedbackSnapshot.applyGuarded`, selected by `Optimizer.adjustResources`, compared by
-- `Candidate` and therefore actually returned by `Optimizer.optimize`).

The test below exercises those primitives directly, and then one end-to-end check through
the real `Optimizer.optimize` selection with `feedback := some snapshot`, which calls
`Optimizer.adjustResources` on the winning candidate.

## The scenario from the handoff

`SELECT cust_id, SUM(amount) FROM orders WHERE status = @status GROUP BY cust_id
  ORDER BY SUM(amount) DESC;`

* run 1 over-estimates the grant to 2,048 MB while the actual peak is 32 MB
  (`grantBytes = 2048`, `peakMemory = 32` -> no spill, grossly over-allocated);
* run 2 lowers the grant to 64 MB based on observed peaks (percentile smoothing);
* a spilling run (peak 512) must raise the grant again rather than be smoothed away.
-/

/-! ## 1. `applyMemoryGrant`: over-allocation vs. spill -/

set_option maxHeartbeats 400000 in
/-- The `MemoryGrant` workspace model: a grant equal to `grantBytes` with the default
spill page geometry. -/
private def g2048 : MemoryGrant := {grantBytes := 2048}
private def g64 : MemoryGrant := {grantBytes := 64}
private def g512 : MemoryGrant := {grantBytes := 512}

/-- A memory-consuming operator's resource vector: `peakMemory` 32 with no spill yet.
Runs 1 and 2 of the example reach the same observed peak; only the grant differs. -/
private def rPeak32 : ResourceVector := {work := 10, peakMemory := 32}
/-- A spilling outlier execution (peak 512). -/
private def rPeak512 : ResourceVector := {work := 10, peakMemory := 512}

/-- Pricing that weights spill bytes: spilling must never look cheaper than not spilling. -/
private def spillWeights : ResourceWeights :=
  {work := 1, seqIO := 8, bytes := 1, peakMemory := 1, spillBytes := 1000, latency := 1}

/-- Explicit expected vectors, computed by hand from `applyMemoryGrant`
(`SummonDB/Cost/Profile.lean`): grant 2048 >= peak 32 -> vector unchanged (grossly
over-allocated, hoards 2 GB for nothing). -/
private def expOverAlloc : ResourceVector := {work := 10, peakMemory := 32}

/-- grant 64 >= peak 32 -> unchanged as well, at a 32x smaller reservation. -/
private def expTightNoSpill : ResourceVector := {work := 10, peakMemory := 32}

/-- grant 64 < peak 512 -> excess 448, pages = ceil(448/4096) = 1, spillWork = 8,
spillBytes = 448, bytes += 2*448 = 896, seqIO += 2, work += 8, latency += 8+2 = 10. -/
private def expSpill : ResourceVector :=
  {work := 18, seqIO := 2, bytes := 896, peakMemory := 64, spillBytes := 448, latency := 10}

-- Run 1 (2 GB grant) and run 2 (64 MB grant) both avoid spilling on the 32-unit peak.
#guard applyMemoryGrant g2048 rPeak32 = expOverAlloc
#guard applyMemoryGrant g64 rPeak32 = expTightNoSpill
#guard applyMemoryGrant g2048 rPeak32 == applyMemoryGrant g64 rPeak32
-- The under-allocated grant spills: strictly more spill bytes and strictly more work,
-- and it is strictly more expensive under any weights that price spills.
#guard applyMemoryGrant g64 rPeak512 = expSpill
#guard (applyMemoryGrant g64 rPeak512).spillBytes == 448
#guard (applyMemoryGrant g64 rPeak512).work > rPeak512.work
#guard spillWeights.price (applyMemoryGrant g64 rPeak512) > spillWeights.price rPeak512
-- Monotone in the grant: a larger grant never spills more, so feedback that raises the
-- grant cannot make a priced plan worse on the spill dimension.
#guard (applyMemoryGrant g512 rPeak512).spillBytes == 0
#guard (applyMemoryGrant g512 rPeak512).spillBytes ≤
       (applyMemoryGrant g64 rPeak512).spillBytes

theorem grant_spill_costs_more :
    (applyMemoryGrant g64 rPeak512).spillBytes = 448 ∧
    (applyMemoryGrant g64 rPeak512).spillBytes > rPeak512.spillBytes ∧
    (applyMemoryGrant g64 rPeak32).spillBytes = 0 ∧
    spillWeights.price (applyMemoryGrant g64 rPeak512) > spillWeights.price rPeak512 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 2. Percentile smoothing and oscillation damping (`MemoryGrantFeedback`) -/

/-- Grant controller clamped to the workspace budget: a 64 MB floor, a 2 GB ceiling, and
10% headroom over the observed percentile peak. -/
private def ctrl : MemoryGrantFeedback :=
  {minGrant := 64, maxGrant := 2048, headroomPct := 10, hBounds := by decide}

/-- Ten recent executions of the same plan: nine peaks at 32 and one 512 outlier.
`percentile 90` selects sorted index `min 9 (9*90/100) = 8`, i.e. 32 — the outlier does not
become the steady-state reservation. That is exactly the point of smoothing by percentile
instead of taking the maximum, and it produces run 2's 64-unit grant. -/
private def history : List Nat := [32, 32, 32, 512, 32, 32, 32, 32, 32, 32]

-- Sorted: [32,32,32,32,32,32,32,32,32,512]; index 8 -> 32; index 9 -> 512.
#guard percentile 90 history == 32
#guard percentile 100 history == 512
#guard percentile 0 history == 32
-- Empty history has no observation: 0, so the grant clamps to the floor.
#guard percentile 90 [] == 0
#guard ctrl.adjustPercentile [] 90 == 64
-- Run 2: 32 + 10% headroom = 35, clamped up to the 64 floor.
#guard ctrl.adjustPercentile history 90 == 64
#guard ctrl.adjust 32 == 64
-- When the outlier dominates the recent history the grant rises to cover it:
-- sorted [32,512,512,512,512], index min 4 (4*90/100) = 3 -> 512, +10% headroom = 563.
#guard percentile 90 [32, 512, 512, 512, 512] == 512
#guard ctrl.adjustPercentile [32, 512, 512, 512, 512] 90 == 563
-- Headroom is clamped by the 2048 ceiling.
#guard ctrl.adjust 2000 == 2048
#guard ctrl.adjust 100000 == 2048
-- Never below the floor, never above the ceiling.
#guard ctrl.minGrant ≤ ctrl.adjustPercentile history 90 &&
       ctrl.adjustPercentile history 90 ≤ ctrl.maxGrant

-- Oscillation damping: with `prevGrant = 64` and the smoothed target 64 the grant is kept;
-- with `prevGrant = 512` the 87.5% gap is outside the 10% deadband so it steps down; a
-- target within 10% of the previous grant is retained instead of oscillating.
#guard ctrl.stabilize 64 history 90 10 == 64
#guard ctrl.stabilize 512 history 90 10 == 64
#guard ctrl.stabilize 68 history 90 10 == 68          -- delta 4 ≤ 68*10/100 = 6
#guard ctrl.stabilize 63 history 90 10 == 64          -- prev clamped up to the floor, kept

theorem percentile_smoothing_and_damping :
    percentile 90 history = 32 ∧
    ctrl.adjustPercentile history 90 = 64 ∧
    ctrl.adjustPercentile [32, 512, 512, 512, 512] 90 = 563 ∧
    ctrl.stabilize 68 history 90 10 = 68 ∧
    ctrl.stabilize 512 history 90 10 = 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 3. Memory pressure and persisted (Query Store) feedback -/

/-- 50% pressure reduction of a 512 request, then a hard 128-byte available cap. -/
private def pressure : MemoryPressure := {pressurePct := 50, availableCap := some 128}

-- 512 clamped to [64,2048] = 512; reduced by 50% = 256; capped at 128.
#guard ctrl.applyPressure pressure 512 == 128
-- The floor wins over the cap whenever the cap is below the floor.
#guard ctrl.applyPressure {pressurePct := 90, availableCap := some 1} 512 == 64
-- No pressure: identity on already-clamped requests.
#guard ctrl.applyPressure .none 512 == 512
#guard ctrl.applyPressure .none 100000 == 2048
-- Pressure never increases a grant.
#guard ctrl.applyPressure pressure 512 ≤ 512

/-- A grant stabilised by memory-grant feedback and persisted for plan signature 42 under
statistics epoch 7. -/
private def persisted : PersistedGrantFeedback :=
  {planSignature := 42, statsEpoch := 7, grantBytes := 64, validated := true}

-- Valid for the same plan and epoch: the persisted (tuned) grant wins over the 2048 default.
#guard persisted.effectiveGrant 2048 42 7 == 64
-- A statistics refresh invalidates it: fall back to the initial grant (no stale tune).
#guard persisted.effectiveGrant 2048 42 8 == 2048
-- A different plan signature does not inherit the tune.
#guard persisted.effectiveGrant 2048 99 7 == 2048
-- An unvalidated feedback entry is ignored.
#guard {persisted with validated := false}.effectiveGrant 2048 42 7 == 2048

theorem persisted_grant_invalidates :
    persisted.effectiveGrant 2048 42 7 = 64 ∧
    persisted.effectiveGrant 2048 42 8 = 2048 ∧
    persisted.effectiveGrant 2048 99 7 = 2048 ∧
    ({persisted with validated := false} : PersistedGrantFeedback).effectiveGrant 2048 42 7 =
      2048 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 4. End-to-end: the real optimizer selects under a feedback snapshot -/

/-- The example query, over `orders(cust_id, status, amount)`. -/
private def ordersPlan : MultiRoot :=
  ⟨[.sort [{col := 0}] 0 none 0, .scan "orders"], [0]⟩

private def ordersSources : Schemas := fun _ => some [.number, .scalar .text, .number]

private def ordersDb : DB := fun name =>
  if name == "orders" then [[1, .text "open", 32], [2, .text "open", 5],
                            [2, .text "open", 5], [.null, .null, 32]]
  else []

private def ordersSig : Nat := Optimizer.planSignature ordersPlan

private def ctrlSnap : MemoryGrantFeedback :=
  {minGrant := 64, maxGrant := 4096, headroomPct := 10, hBounds := by decide}

-- The history above says the percentile peak is 32 with 10% headroom -> 35, clamped to the
-- 64 floor. This is run 2's lowered grant, persisted for `ordersSig`.
private def persistedTuned : PersistedGrantFeedback :=
  {planSignature := ordersSig, statsEpoch := 0,
   grantBytes := ctrlSnap.adjustPercentile history 90}

-- A snapshot carrying that persisted feedback (run 2); `initialGrant := 2048` is run 1.
private def snapTuned : FeedbackSnapshot :=
  {initialGrant := 2048, grantController := ctrlSnap, persistedGrant := some persistedTuned}

-- The same snapshot after a statistics refresh: the persisted tune no longer applies and
-- the 2048 initial grant is used again.
private def snapStale : FeedbackSnapshot := snapTuned.withUpdatedStatsEpoch 1

-- The real selection path: `Optimizer.optimize` builds candidates whose `resources` field
-- is `Optimizer.adjustResources ...` (never a defaulted empty backend, no invented rewrite).
private def optimizeWith (o : Optimizer) (strategy : Strategy) :=
  o.optimize {plan := ordersPlan, sources := ordersSources, strategy}

private def optOf (snap : FeedbackSnapshot) : Optimizer :=
  {stats := {rows := fun _ => 4, selectivity := fun _ => 1000},
   weights := {},
   prices := spillWeights, feedback := some snap}

theorem optimize_selects_tuned_grant :
    (snapTuned.resolveGrant ordersSig).grantBytes = 64 ∧
    (snapStale.resolveGrant ordersSig).grantBytes = 2048 ∧
    ∀ r : OptimizationResult (optOf snapTuned)
        {plan := ordersPlan, sources := ordersSources, strategy := .exact},
      r.cost = spillWeights.price
        (snapTuned.applyGuarded (Optimizer.planSignature r.plan r.policy) (Physical.resources (optOf snapTuned).stats
          (optOf snapTuned).weights (optOf snapTuned).sizing r.plan r.policy)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [snapTuned, persistedTuned, FeedbackSnapshot.resolveGrant,
          PersistedGrantFeedback.effectiveGrant, PersistedGrantFeedback.isValid,
          MemoryGrantFeedback.applyPressure, MemoryPressure.none,
          ctrlSnap, MemoryGrantFeedback.adjustPercentile, MemoryGrantFeedback.adjust, history]
    decide
  · simp [snapStale, snapTuned, persistedTuned, FeedbackSnapshot.resolveGrant,
          FeedbackSnapshot.withUpdatedStatsEpoch, PersistedGrantFeedback.effectiveGrant,
          PersistedGrantFeedback.isValid, MemoryGrantFeedback.applyPressure,
          MemoryPressure.none, ctrlSnap]
  · intro r
    rw [r.priced]
    simp [optOf, Optimizer.objective, Optimizer.adjustResources, Optimizer.withUpdates]

def evidence : Evidence :=
  ⟨"cost.memory-grant-feedback", ``MemoryGrantFeedback.adjustPercentile, ``grant_spill_costs_more,
   ``Optimizer.adjustResources, ``percentile_smoothing_and_damping,
   "Percentile-smoothed and Query-Store-persisted workspace memory-grant feedback over a sort, with pressure, stale-epoch fallback, and spill/over-allocation pricing"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostMemoryGrantFeedback
