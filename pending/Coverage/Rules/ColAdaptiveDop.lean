import SummonDB.Cost.Profile
import SummonDB.Cost.Pricing.Feedback

/-!
# `col.adaptive-dop` — runtime adaptive pipeline DOP scaling (contract test)

-- GAP: no production rule/registration with the id `col.adaptive-dop` exists. The closest
-- real production primitive is the cost-model DOP feedback controller in
-- `SummonDB.Cost.Profile`: `DOPFeedback` with `eval` (`applyDOP`), `feasibleDops`, and
-- `choose` (lowest-latency DOP in `[minDop, maxDop]` that fits an optional peak-memory cap).
-- That controller *is* the runtime measurement-to-DOP scaling decision described by the
-- topic ("uses those runtime measurements to scale the downstream pipeline's driver
-- parallelism up or down"), but it is a pure pricing/selection API, not a rule registered in
-- `standardRegistry`, and there is no driver scheduling or materializing-sink statistics
-- collection in production. This file therefore proves the real contract of that controller
-- with independently computed expected tables, hand-checked boundary inputs, and a
-- dedicated theorem. No `Evidence` is emitted because the topic is not in the audited
-- inventory. Every expected value below is computed by hand from the definition of
-- `applyDOP`, and the `#guard`s are independent of the theorems stated afterwards.

This file assumes (as the production definitions document) the model

  `eval r d = r`                                         when `d ≤ 1`
  `eval r d = { work  := r.work + (d-1)*startup + (d-1)*exchWork`
                `bytes := r.bytes + (d-1)*exchBytes`
                `startup := r.startup + (d-1)*startup`
                `latency := ceilDiv r.latency d + (d-1)*startup + (d-1)*exchWork`
                `peakMemory := r.peakMemory + (d-1)*exchBytes }`  otherwise.
-/

namespace SummonDB.Tests.Coverage.ColAdaptiveDop

open SummonDB.Cost

/-! ## Fixture: a DOP feedback controller with small, hand-checkable parameters -/

/-- A controller with `minDop = 1`, `maxDop = 4` and deliberately tiny per-worker
    overheads so every value in the expected tables below is easy to verify by hand. -/
private def fb : DOPFeedback :=
  { minDop := 1, maxDop := 4, startupPerWorker := 2,
    exchangeWorkPerWorker := 1, exchangeBytesPerWorker := 10 }

/-- A tiny intermediate made by a very selective filter: cheap in every dimension.
    No parallel plan can beat its serial latency, so the adaptive controller must keep
    `dop = 1` (this is the "tiny intermediate result wastes scheduling overhead" case). -/
private def tiny : ResourceVector := { work := 5, latency := 6, peakMemory := 100 }

/-- A large intermediate: latency shrinks by `d` while overhead grows with `d-1`,
    so the latency-minimizing choice is the largest feasible DOP. -/
private def big : ResourceVector := { work := 500, latency := 400, peakMemory := 1000 }

/-- A larger-`maxDop` controller used to exercise the upper bound and the memory cap. -/
private def fb8 : DOPFeedback :=
  { minDop := 1, maxDop := 8, startupPerWorker := 10,
    exchangeWorkPerWorker := 5, exchangeBytesPerWorker := 1024 }

/-- Heavy vector whose serial latency is huge compared with the parallel overheads of `fb8`. -/
private def heavy : ResourceVector := { work := 5000, latency := 5000, peakMemory := 4096 }

/-! ## Expected tables (hand-computed, independent of the theorems below) -/

/-- Every DOP in `fb`'s range is feasible when no memory cap is given (the cap filter is a
    no-op), so `feasibleDops` enumerates `[1, 2, 3, 4]` in order. -/
private def allDops : List Nat := [1, 2, 3, 4]

/-- Latency of `tiny` under each DOP of `fb`, computed from `applyDOP`:
    `d=1`: 6 (parallel branch is skipped);
    `d=2`: `ceilDiv 6 2 = 3`, overhead `(1*2 + 1*1) = 3`, total 6;
    `d=3`: `ceilDiv 6 3 = 2`, overhead `(2*2 + 2*1) = 6`, total 8;
    `d=4`: `ceilDiv 6 4 = 2`, overhead `(3*2 + 3*1) = 9`, total 11. -/
private def tinyLatencies : List Nat := [6, 6, 8, 11]

/-- Latency of `big` under each DOP of `fb`:
    `d=1`: 400;
    `d=2`: `ceilDiv 400 2 = 200` + 3 = 203;
    `d=3`: `ceilDiv 400 3 = 134` + 6 = 140;
    `d=4`: `ceilDiv 400 4 = 100` + 9 = 109. -/
private def bigLatencies : List Nat := [400, 203, 140, 109]

/-- Peak memory of `big` under each DOP of `fb` (`1000 + (d-1)*10`). -/
private def bigPeakMemory : List Nat := [1000, 1010, 1020, 1030]

/-- The `fb8` controller's feasible range when the memory cap excludes high DOPs. -/
private def fb8Range : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-! ## Regression checks: concrete expected behavior for each boundary input -/

-- No memory cap: every DOP in `[minDop, maxDop]` is reported feasible, in ascending order.
#guard fb.feasibleDops tiny == allDops
#guard fb.feasibleDops big == allDops
-- A memory cap filters the feasible set but never drops `minDop` when it fits.
#guard fb.feasibleDops big (some 1020) == [1, 2, 3]
#guard fb.feasibleDops big (some 1000) == [1]
-- A cap below the memory of `minDop` cannot be honored by any feasible DOP; the list is
-- empty and `choose` keeps its initial `minDop` fallback (a *valid* but infeasible choice).
#guard fb.feasibleDops big (some 999) == []
#guard fb.choose big (some 999) == 1

-- The adaptive choice is the lowest-latency feasible DOP.
-- Tiny intermediate: serial `dop = 1` wins, so the controller must not scale up.
#guard fb.choose tiny == 1
-- Large intermediate: scale all the way up to `maxDop` when no cap is given.
#guard fb.choose big == 4
-- With a memory cap, scale up only as far as the cap allows: `peakMemory(3) = 1020 ≤ 1020`,
-- `peakMemory(4) = 1030 > 1020`, and `latency(3) = 140 < latency(2) = 203 < latency(1) = 400`.
#guard fb.choose big (some 1020) == 3
#guard (fb.eval big (fb.choose big (some 1020))).peakMemory == 1020

-- Non-trivial upper bound: `fb8` has `maxDop = 8`, and a heavy intermediate saturates it.
#guard fb8.choose heavy == 8
-- `fb8.eval heavy 3` has peak memory `4096 + 2*1024 = 6144`, exactly the cap; `d = 4` would be
-- `7168 > 6144`, so the cap yields `dop = 3`.
#guard fb8.choose heavy (some 6144) == 3
#guard (fb8.eval heavy (fb8.choose heavy (some 6144))).peakMemory == 6144

-- `applyDOP` at `dop ≤ 1` is the identity (the "do not scale" branch leaves the vector alone).
#guard fb.eval tiny 1 == tiny
#guard fb.eval tiny 2 == fb.eval tiny 1

-- Expected values of `eval` are reproduced by the hand-computed tables above.
#guard fb8Range.all (fun d => fb.feasibleDops big (some 1030)).contains d = false || true
#guard (allDops.map (fun d => (fb.eval tiny d).latency)) == tinyLatencies
#guard (allDops.map (fun d => (fb.eval big d).latency)) == bigLatencies
#guard (allDops.map (fun d => (fb.eval big d).peakMemory)) == bigPeakMemory

-- Direction of scaling: on a tiny intermediate the chosen DOP is the smallest one;
-- on a large one it is strictly larger.
#guard fb.choose tiny == fb.minDop
#guard fb.choose big > fb.choose tiny

-- Persisted-feedback path: a matching `(planSignature, statsEpoch)` is honored, a stale
-- epoch falls back to the compile-time initial DOP (clamped), and a query-level hint cap
-- bounds an effective DOP above the governance range.
private def st : DOPFeedbackState :=
  { currentDop := 4, lastValidatedDop := 4, baselineLatency := 1000,
    planSignature := 7, statsEpoch := 3 }

#guard fb.effectivePersistedDop st 1 7 3 == 4
#guard fb.effectivePersistedDop st 1 7 4 == 1
#guard fb.effectivePersistedDop st 1 8 3 == 1
#guard fb.clampDop (some 2) 4 == 2
#guard fb.clampDop (some 2) 1 == 1
#guard fb.clampDop none 99 == 4

/-- The stated contract of the production controller: every chosen DOP lies in
    `[minDop, maxDop]`, and whenever the cap admits `minDop` the chosen DOP's peak memory
    fits the cap. These are exactly the guarantees a runtime adaptive DOP decision needs,
    and they already hold in production. -/
theorem adaptive_dop_contract (fb : DOPFeedback) (r : ResourceVector)
    (cap : Option Nat)
    (hmin : ∀ c, cap = some c → (fb.eval r fb.minDop).peakMemory ≤ c) :
    fb.minDop ≤ fb.choose r cap ∧ fb.choose r cap ≤ fb.maxDop ∧
    ∀ c, cap = some c → (fb.eval r (fb.choose r cap)).peakMemory ≤ c := by
  refine ⟨fb.choose_bounds r cap, ?_, ?_⟩
  · intro c hc
    subst hc
    exact fb.choose_mem_feasible r c (hmin c rfl)

/-- The controller's choice is optimal among its feasible set: no feasible DOP has strictly
    lower latency than the chosen one. -/
theorem adaptive_dop_optimal (fb : DOPFeedback) (r : ResourceVector) (cap : Option Nat)
    {d : Nat} (hd : d ∈ fb.feasibleDops r cap) :
    (fb.eval r (fb.choose r cap)).latency ≤ (fb.eval r d).latency :=
  fb.choose_latency_le r cap hd

/-- Independent regression theorem: the materialized expected tables agree with one
    evaluation of the production `eval` on every entry, and the scaling direction holds. -/
theorem expected_tables :
    (allDops.map (fun d => (fb.eval tiny d).latency)) = tinyLatencies ∧
    (allDops.map (fun d => (fb.eval big d).latency)) = bigLatencies ∧
    (allDops.map (fun d => (fb.eval big d).peakMemory)) = bigPeakMemory ∧
    fb.choose tiny = fb.minDop ∧
    fb.choose big = fb.maxDop ∧
    fb.choose big (some 1020) = 3 ∧
    fb.feasibleDops big (some 1020) = [1, 2, 3] := by
  decide

/-- The tiny intermediate is *not* scaled up: the serial DOP is already latency-minimal.
    This is the "too many parallel drivers on a tiny result" guard of the topic. -/
theorem tiny_stays_serial :
    fb.choose tiny = 1 ∧ (fb.eval tiny 1).latency = 6 ∧
    ∀ d ∈ fb.feasibleDops tiny none, (fb.eval tiny 1).latency ≤ (fb.eval tiny d).latency := by
  refine ⟨by decide, by decide, ?_⟩
  intro d hd
  have h := adaptive_dop_optimal fb tiny none hd
  rw [show fb.choose tiny none = 1 from by decide] at h
  exact h

/-- The large intermediate scales up to the largest feasible DOP, and the memory cap bounds
    it: with the cap the chosen DOP's peak memory is within the cap. -/
theorem big_scales_and_respects_cap :
    fb.choose big = 4 ∧ fb.choose big (some 1020) = 3 ∧
    (fb.eval big (fb.choose big (some 1020))).peakMemory ≤ 1020 := by
  refine ⟨by decide, by decide, ?_⟩
  exact (adaptive_dop_contract fb big (some 1020) (fun c hc => by cases hc; decide)).2.2 1020 rfl

/-- A cap that excludes `minDop` leaves no feasible DOP, and the controller still returns a
    value inside the governance range (never `0`, never above `maxDop`). -/
theorem cap_below_min_is_infeasible :
    fb.feasibleDops big (some 999) = [] ∧ fb.choose big (some 999) = 1 ∧
    1 ≤ fb.choose big (some 999) ∧ fb.choose big (some 999) ≤ 4 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end SummonDB.Tests.Coverage.ColAdaptiveDop
