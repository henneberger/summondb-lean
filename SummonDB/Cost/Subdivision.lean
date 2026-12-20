import SummonDB.Statistics.Provider
import SummonDB.Cost.Model
import SummonDB.Cost.Resources
import SummonDB.Cost.Pricing
import SummonDB.Statistics.ZoneSummary

namespace SummonDB.Cost

open SummonDB.Statistics

/-!
# Cost-Based Subdivision Planning (#46–#50)

Wires `SummonDB.Statistics` (`StatsProvider`, `CardInterval`, `FeedbackStore`,
`TableProfile`, `SortedKeyIndex`, `SecondaryStatsProvider`, `SupportRegistry`,
`scaleSampledCount`, `absError`), `SummonDB.Cost` (`Model`, `Resources`,
`ResourceVector`, `ResourceWeights`, `HardwareCalibration`, `estimatedTimeNs`),
and `SummonDB.Storage.Pruning.Segments` (`Segment`, `ColZoneMap`) into a unified
subdivision-aware planning layer covering:

- **#46 Subdivision-aware cardinality estimation**: per-subdivision certified
  `CardInterval` aggregation with pruning elimination, error-width bounds, and
  feedback bound non-interference.
- **#47 Fragmentation-aware costing**: startup + per-subdivision access costs
  modeled via `ResourceVector` and `HardwareCalibration`, proving fragmentation
  lower bounds, monotonicity in surviving subdivision count, and coalescing
  cost reduction.
- **#48 Selectivity-aware subdivision planning**: conjunctive filter / pruning
  step ordering by expected elimination-per-cost ratio (Smith's rule), proving
  exact adjacent-swap optimality and global improvement over arbitrary orders.
- **#49 Metadata acquisition costing**: benefit-vs-acquisition-cost gating and
  budgeted metadata acquisition, proving exact decision optimality, monotonicity,
  and strict budget compliance.
- **#50 Adaptive subdivision planning**: refining remaining subdivision plans
  and filter orders from runtime observations via `FeedbackStore` and
  `scaleSampledCount`, proving certified-bound preservation, containment
  invariance, and termination progress.
-/

/-!
## #46 Subdivision-Aware Cardinality Estimation
-/

/-- A logical subdivision (storage segment, row group, or partition) with its
statistics source key, optional physical `Segment` backing, pruning status, and
encoded byte size. -/
structure Subdivision where
  id : Nat
  source : String
  segment? : Option FragmentData := none
  pruned : Bool := false
  byteSize : Nat := 0
  deriving Repr

/-- Construct a `Subdivision` backed by a physical columnar `Segment`. -/
def Subdivision.fromSegment (id : Nat) (source : String) (seg : FragmentData)
    (pruned : Bool := false) : Subdivision :=
  { id := id
    source := source
    segment? := some seg
    pruned := pruned
    byteSize := seg.byteSize }

/-- Effective encoded byte size of a subdivision, taking the maximum of explicit
metadata and physical segment byte size when present. -/
def Subdivision.effectiveByteSize (sub : Subdivision) : Nat :=
  match sub.segment? with
  | some seg => max sub.byteSize seg.byteSize
  | none => sub.byteSize

/-- Unpruned subdivisions remaining to be scanned. -/
def survivingSubdivisions (subs : List Subdivision) : List Subdivision :=
  subs.filter fun sub => !sub.pruned

/-- Certified cardinality interval for a single subdivision under predicate `p`.
Pruned subdivisions certify an exact count of `0`; surviving subdivisions query
`StatsProvider.filterInterval`. -/
def Subdivision.cardInterval (sp : StatsProvider) (sub : Subdivision) (p : Pred) : CardInterval :=
  if sub.pruned then CardInterval.exact 0
  else sp.filterInterval sub.source p

/-- Point cardinality estimate for a single subdivision under predicate `p`. -/
def Subdivision.estimatedRows (sp : StatsProvider) (sub : Subdivision) (p : Pred) : Nat :=
  (sub.cardInterval sp p).estimate

theorem Subdivision.cardInterval_wf (sp : StatsProvider) (sub : Subdivision) (p : Pred) :
    (sub.cardInterval sp p).WF := by
  unfold Subdivision.cardInterval
  split
  · exact CardInterval.exact_wf 0
  · exact sp.filterInterval_wf sub.source p

private theorem cardInterval_add_wf {a b : CardInterval} (ha : a.WF) (hb : b.WF) :
    (a.add b).WF := by
  unfold CardInterval.add CardInterval.WF at *
  exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩

private theorem cardInterval_add_zero_right (a : CardInterval) :
    a.add (CardInterval.exact 0) = a := by
  cases a; simp [CardInterval.add, CardInterval.exact]

/-- Aggregate certified cardinality interval across all subdivisions. -/
def totalCardInterval (sp : StatsProvider) (subs : List Subdivision) (p : Pred) : CardInterval :=
  subs.foldl (fun acc sub => acc.add (sub.cardInterval sp p)) (CardInterval.exact 0)

/-- Aggregate point cardinality estimate across all subdivisions. -/
def totalEstimatedRows (sp : StatsProvider) (subs : List Subdivision) (p : Pred) : Nat :=
  (totalCardInterval sp subs p).estimate

private theorem foldl_add_wf (sp : StatsProvider) (p : Pred) (acc : CardInterval)
    (hacc : acc.WF) (subs : List Subdivision) :
    (subs.foldl (fun a sub => a.add (sub.cardInterval sp p)) acc).WF := by
  induction subs generalizing acc with
  | nil => exact hacc
  | cons sub rest ih =>
    exact ih (acc.add (sub.cardInterval sp p))
      (cardInterval_add_wf hacc (sub.cardInterval_wf sp p))

theorem totalCardInterval_wf (sp : StatsProvider) (subs : List Subdivision) (p : Pred) :
    (totalCardInterval sp subs p).WF :=
  foldl_add_wf sp p (CardInterval.exact 0) (CardInterval.exact_wf 0) subs

private theorem foldl_add_contains (sp : StatsProvider) (p : Pred)
    (actual : Subdivision → Nat) (acc : CardInterval) (accActual : Nat)
    (hacc : acc.Contains accActual) (subs : List Subdivision)
    (hsubs : ∀ sub ∈ subs, (sub.cardInterval sp p).Contains (actual sub)) :
    (subs.foldl (fun a sub => a.add (sub.cardInterval sp p)) acc).Contains
      (accActual + (subs.map actual).sum) := by
  induction subs generalizing acc accActual with
  | nil =>
    simpa using hacc
  | cons sub rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hsub : (sub.cardInterval sp p).Contains (actual sub) :=
      hsubs sub (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, (s.cardInterval sp p).Contains (actual s) :=
      fun s hs => hsubs s (List.mem_cons_of_mem _ hs)
    have hstep : (acc.add (sub.cardInterval sp p)).Contains (accActual + actual sub) :=
      CardInterval.add_contains hacc hsub
    have hres := ih (acc.add (sub.cardInterval sp p)) (accActual + actual sub) hstep hrest
    simpa [Nat.add_assoc] using hres

/-- Soundness of subdivision-aware cardinality aggregation: if every subdivision's
actual matching row count lies within its certified interval, the total actual row
count lies within `totalCardInterval`. -/
theorem totalCardInterval_contains (sp : StatsProvider) (subs : List Subdivision) (p : Pred)
    (actual : Subdivision → Nat)
    (hsubs : ∀ sub ∈ subs, (sub.cardInterval sp p).Contains (actual sub)) :
    (totalCardInterval sp subs p).Contains ((subs.map actual).sum) := by
  have h := foldl_add_contains sp p actual (CardInterval.exact 0) 0
    (CardInterval.exact_contains 0) subs hsubs
  simpa [totalCardInterval] using h

/-- Certified error bound: the absolute prediction error of `totalEstimatedRows`
is bounded by the aggregate interval width `upper - lower`. -/
theorem totalCardInterval_absError_le_width (sp : StatsProvider) (subs : List Subdivision)
    (p : Pred) (actual : Subdivision → Nat)
    (hsubs : ∀ sub ∈ subs, (sub.cardInterval sp p).Contains (actual sub)) :
    absError ((subs.map actual).sum) (totalEstimatedRows sp subs p) ≤
      (totalCardInterval sp subs p).upper - (totalCardInterval sp subs p).lower :=
  absError_le_width_of_contains (totalCardInterval_wf sp subs p)
    (totalCardInterval_contains sp subs p actual hsubs)

private theorem foldl_add_surviving (sp : StatsProvider) (p : Pred)
    (acc : CardInterval) (subs : List Subdivision) :
    subs.foldl (fun a sub => a.add (sub.cardInterval sp p)) acc =
      (survivingSubdivisions subs).foldl (fun a sub => a.add (sub.cardInterval sp p)) acc := by
  induction subs generalizing acc with
  | nil => rfl
  | cons sub rest ih =>
    unfold survivingSubdivisions at *
    simp only [List.foldl_cons, List.filter_cons]
    cases hpr : sub.pruned with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hci : sub.cardInterval sp p = CardInterval.exact 0 := by
        simp [Subdivision.cardInterval, hpr]
      rw [hci, cardInterval_add_zero_right]
      exact ih acc
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.foldl_cons]
      exact ih (acc.add (sub.cardInterval sp p))

/-- Pruned subdivisions contribute exactly `0` to the aggregate interval. -/
theorem totalCardInterval_eq_surviving (sp : StatsProvider) (subs : List Subdivision) (p : Pred) :
    totalCardInterval sp subs p = totalCardInterval sp (survivingSubdivisions subs) p :=
  foldl_add_surviving sp p (CardInterval.exact 0) subs

private theorem foldl_add_bounds_eq (f g : Subdivision → CardInterval)
    (hfg : ∀ sub, (f sub).lower = (g sub).lower ∧ (f sub).upper = (g sub).upper)
    (acc₁ acc₂ : CardInterval)
    (hacc : acc₁.lower = acc₂.lower ∧ acc₁.upper = acc₂.upper)
    (subs : List Subdivision) :
    (subs.foldl (fun a sub => a.add (f sub)) acc₁).lower =
      (subs.foldl (fun a sub => a.add (g sub)) acc₂).lower ∧
    (subs.foldl (fun a sub => a.add (f sub)) acc₁).upper =
      (subs.foldl (fun a sub => a.add (g sub)) acc₂).upper := by
  induction subs generalizing acc₁ acc₂ with
  | nil => exact hacc
  | cons sub rest ih =>
    simp only [List.foldl_cons]
    apply ih
    have hsub := hfg sub
    exact ⟨by simp [CardInterval.add, hacc.1, hsub.1],
           by simp [CardInterval.add, hacc.2, hsub.2]⟩

/-- Legality non-interference across subdivisions: changing `sp.feedback` never
alters the certified `lower` or `upper` bounds of `totalCardInterval`. -/
theorem totalCardInterval_feedback_bounds_invariant (sp : StatsProvider)
    (fb : FeedbackStore) (subs : List Subdivision) (p : Pred) :
    (totalCardInterval { sp with feedback := fb } subs p).lower =
      (totalCardInterval sp subs p).lower ∧
    (totalCardInterval { sp with feedback := fb } subs p).upper =
      (totalCardInterval sp subs p).upper := by
  unfold totalCardInterval
  apply foldl_add_bounds_eq
  · intro sub
    unfold Subdivision.cardInterval
    split
    · exact ⟨rfl, rfl⟩
    · have h1 := ({ sp with feedback := fb }).filterInterval_bounds_invariant sub.source p
      have h2 := sp.filterInterval_bounds_invariant sub.source p
      have hbase : ({ sp with feedback := fb }).baseFilterInterval sub.source p =
          sp.baseFilterInterval sub.source p := rfl
      rw [hbase] at h1
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · exact ⟨rfl, rfl⟩

/-!
## #47 Fragmentation-Aware Costing
-/

/-- Cost parameters capturing global startup plus per-subdivision access overhead
(file open / footer seek / dispatch) and per-row / per-page scan work. -/
structure FragmentationCostParams where
  baseStartup : Nat := 10
  perSubStartup : Nat := 5
  perSubRandIO : Nat := 1
  perSubWork : Nat := 4
  workPerRow : Nat := 1
  pageSize : Nat := 8192
  deriving Repr, DecidableEq

/-- Fixed per-subdivision access overhead independent of row count or byte size. -/
def perSubdivisionOverhead (params : FragmentationCostParams) : ResourceVector where
  work := params.perSubWork
  randIO := params.perSubRandIO
  startup := params.perSubStartup
  latency := params.perSubStartup

/-- Global query/scan startup resource vector. -/
def baseStartupResource (params : FragmentationCostParams) : ResourceVector where
  startup := params.baseStartup
  latency := params.baseStartup

/-- Pure fragmentation overhead for scanning `survivingCount` subdivisions:
`baseStartup` plus `survivingCount` copies of `perSubdivisionOverhead`. -/
def fragmentationOverhead (params : FragmentationCostParams)
    (survivingCount : Nat) : ResourceVector :=
  ResourceVector.serial (baseStartupResource params)
    (ResourceVector.repeatSerial survivingCount (perSubdivisionOverhead params))

/-- Full resource vector for accessing a single subdivision under predicate `p`.
Pruned subdivisions incur `ResourceVector.zero`. -/
def subdivisionResource (params : FragmentationCostParams) (sp : StatsProvider)
    (sub : Subdivision) (p : Pred) : ResourceVector :=
  if sub.pruned then ResourceVector.zero
  else
    let rows := sub.estimatedRows sp p
    let bytes := sub.effectiveByteSize
    { work := params.perSubWork + rows * params.workPerRow
      seqIO := ceilDiv bytes params.pageSize
      randIO := params.perSubRandIO
      bytes := bytes
      startup := params.perSubStartup
      latency := params.perSubStartup }

/-- Total resource vector for scanning a list of subdivisions serially. -/
def planResource (params : FragmentationCostParams) (sp : StatsProvider)
    (subs : List Subdivision) (p : Pred) : ResourceVector :=
  subs.foldl
    (fun acc sub => ResourceVector.serial acc (subdivisionResource params sp sub p))
    (baseStartupResource params)

/-- Calibrated execution time estimate (nanoseconds) for a subdivision scan plan. -/
def planTimeNs (cal : HardwareCalibration) (params : FragmentationCostParams)
    (sp : StatsProvider) (subs : List Subdivision) (p : Pred) : Nat :=
  estimatedTimeNs cal (planResource params sp subs p)

private theorem serial_mono {a₁ a₂ b₁ b₂ : ResourceVector}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    ResourceVector.serial a₁ b₁ ≤ ResourceVector.serial a₂ b₂ := by
  rcases ha with ⟨w1, s1, r1, by1, pm1, sp1, st1, l1, m1, mn1⟩
  rcases hb with ⟨w2, s2, r2, by2, pm2, sp2, st2, l2, m2, mn2⟩
  exact ⟨Nat.add_le_add w1 w2, Nat.add_le_add s1 s2, Nat.add_le_add r1 r2,
         Nat.add_le_add by1 by2, Nat.max_le.mpr ⟨le_trans pm1 (Nat.le_max_left _ _),
                                                 le_trans pm2 (Nat.le_max_right _ _)⟩,
         Nat.add_le_add sp1 sp2, Nat.add_le_add st1 st2, Nat.add_le_add l1 l2,
         Nat.add_le_add m1 m2, Nat.add_le_add mn1 mn2⟩

theorem perSubdivisionOverhead_le_subdivisionResource (params : FragmentationCostParams)
    (sp : StatsProvider) (sub : Subdivision) (p : Pred) (h : sub.pruned = false) :
    perSubdivisionOverhead params ≤ subdivisionResource params sp sub p := by
  simp only [perSubdivisionOverhead, subdivisionResource, h, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Nat.le_add_right _ _, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, Nat.le_refl _,
         Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem foldl_serial_surviving (params : FragmentationCostParams)
    (sp : StatsProvider) (p : Pred) (acc : ResourceVector) (subs : List Subdivision) :
    subs.foldl (fun a sub => ResourceVector.serial a (subdivisionResource params sp sub p)) acc =
      (survivingSubdivisions subs).foldl
        (fun a sub => ResourceVector.serial a (subdivisionResource params sp sub p)) acc := by
  induction subs generalizing acc with
  | nil => rfl
  | cons sub rest ih =>
    unfold survivingSubdivisions at *
    simp only [List.foldl_cons, List.filter_cons]
    cases hpr : sub.pruned with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hzero : subdivisionResource params sp sub p = ResourceVector.zero := by
        simp [subdivisionResource, hpr]
      rw [hzero, ResourceVector.serial_zero_right]
      exact ih acc
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.foldl_cons]
      exact ih (ResourceVector.serial acc (subdivisionResource params sp sub p))

/-- Pruned subdivisions contribute `ResourceVector.zero` to `planResource`. -/
theorem planResource_eq_surviving (params : FragmentationCostParams)
    (sp : StatsProvider) (subs : List Subdivision) (p : Pred) :
    planResource params sp subs p =
      planResource params sp (survivingSubdivisions subs) p :=
  foldl_serial_surviving params sp p (baseStartupResource params) subs

private theorem foldl_serial_ge_overhead (params : FragmentationCostParams)
    (sp : StatsProvider) (p : Pred) (accLow accHi : ResourceVector)
    (hacc : accLow ≤ accHi) (subs : List Subdivision)
    (hunpruned : ∀ sub ∈ subs, sub.pruned = false) :
    ResourceVector.serial accLow
      (ResourceVector.repeatSerial subs.length (perSubdivisionOverhead params)) ≤
    subs.foldl (fun a sub => ResourceVector.serial a (subdivisionResource params sp sub p)) accHi := by
  induction subs generalizing accLow accHi with
  | nil =>
    simp only [List.length_nil, ResourceVector.repeatSerial_zero,
      ResourceVector.serial_zero_right, List.foldl_nil]
    exact hacc
  | cons sub rest ih =>
    simp only [List.length_cons, List.foldl_cons]
    rw [ResourceVector.repeatSerial_succ, ← ResourceVector.serial_assoc]
    have hsub : sub.pruned = false := hunpruned sub (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s.pruned = false :=
      fun s hs => hunpruned s (List.mem_cons_of_mem _ hs)
    have hstep : ResourceVector.serial accLow (perSubdivisionOverhead params) ≤
        ResourceVector.serial accHi (subdivisionResource params sp sub p) :=
      serial_mono hacc (perSubdivisionOverhead_le_subdivisionResource params sp sub p hsub)
    exact ih _ _ hstep hrest

/-- Fragmentation lower bound: total plan resources always dominate the pure
fragmentation overhead of the surviving subdivisions. -/
theorem fragmentationOverhead_le_planResource (params : FragmentationCostParams)
    (sp : StatsProvider) (subs : List Subdivision) (p : Pred) :
    fragmentationOverhead params (survivingSubdivisions subs).length ≤
      planResource params sp subs p := by
  rw [planResource_eq_surviving]
  unfold fragmentationOverhead planResource
  apply foldl_serial_ge_overhead
  · exact ResourceVector.le_refl _
  · intro sub hmem
    have hf := (List.mem_filter.mp hmem).2
    simpa using hf

/-- Calibrated latency lower bound from fragmentation overhead. -/
theorem estimatedTimeNs_fragmentationOverhead_le_planTimeNs (cal : HardwareCalibration)
    (params : FragmentationCostParams) (sp : StatsProvider)
    (subs : List Subdivision) (p : Pred) :
    estimatedTimeNs cal (fragmentationOverhead params (survivingSubdivisions subs).length) ≤
      planTimeNs cal params sp subs p :=
  estimatedTimeNs_mono cal (fragmentationOverhead_le_planResource params sp subs p)

/-- Monotonicity of fragmentation overhead in the number of surviving subdivisions. -/
theorem fragmentationOverhead_mono (params : FragmentationCostParams)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    fragmentationOverhead params k₁ ≤ fragmentationOverhead params k₂ := by
  unfold fragmentationOverhead
  apply serial_mono (ResourceVector.le_refl _)
  simp only [LE.le, ResourceVector.le, ResourceVector.repeatSerial, perSubdivisionOverhead]
  refine ⟨Nat.mul_le_mul_right _ hk, Nat.le_refl _, Nat.mul_le_mul_right _ hk,
          Nat.le_refl _, ?_, Nat.le_refl _, Nat.mul_le_mul_right _ hk,
          Nat.mul_le_mul_right _ hk, Nat.le_refl _, Nat.le_refl _⟩
  by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0 <;> simp [h1, h2]

theorem ceilDiv_add_le (a b d : Nat) : ceilDiv (a + b) d ≤ ceilDiv a d + ceilDiv b d := by
  unfold ceilDiv
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hda := Nat.div_add_mod (a + d - 1) d
    have hdb := Nat.div_add_mod (b + d - 1) d
    have hma := Nat.mod_lt (a + d - 1) hdpos
    have hmb := Nat.mod_lt (b + d - 1) hdpos
    have hmul : a + b + d - 1 < ((a + d - 1) / d + (b + d - 1) / d + 1) * d := by
      have ha_le : a ≤ ((a + d - 1) / d) * d := by rw [Nat.mul_comm]; omega
      have hb_le : b ≤ ((b + d - 1) / d) * d := by rw [Nat.mul_comm]; omega
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hlt := (Nat.div_lt_iff_lt_mul hdpos).mpr hmul
    omega

/-- Coalescing two unpruned subdivisions with the same total estimated rows and
byte size strictly avoids one unit of `perSubdivisionOverhead` and never increases
any resource dimension. -/
theorem planResource_coalesce_le (params : FragmentationCostParams) (sp : StatsProvider)
    (s₁ s₂ s₁₂ : Subdivision) (p : Pred)
    (h1 : s₁.pruned = false) (h2 : s₂.pruned = false) (h12 : s₁₂.pruned = false)
    (hrows : s₁₂.estimatedRows sp p = s₁.estimatedRows sp p + s₂.estimatedRows sp p)
    (hbytes : s₁₂.effectiveByteSize = s₁.effectiveByteSize + s₂.effectiveByteSize) :
    ResourceVector.serial (planResource params sp [s₁₂] p) (perSubdivisionOverhead params) ≤
      planResource params sp [s₁, s₂] p := by
  simp only [planResource, List.foldl_cons, List.foldl_nil, subdivisionResource,
    h1, h2, h12, Bool.false_eq_true, ↓reduceIte, hrows, hbytes,
    ResourceVector.serial, baseStartupResource, perSubdivisionOverhead,
    LE.le, ResourceVector.le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Nat.add_mul]; omega
  · have hc := ceilDiv_add_le s₁.effectiveByteSize s₂.effectiveByteSize params.pageSize
    simp; omega
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

/-!
## #48 Selectivity-Aware Subdivision Planning (Elimination / Cost Ordering)
-/

/-- A predicate/pruning evaluation step annotated with its evaluation cost,
survival selectivity in basis points (`0..10000`), and expected elimination
rate `elimBp = 10000 - selectivityBp`. -/
structure FilterStep where
  pred : Pred
  evalCost : Nat
  selectivityBp : Nat
  elimBp : Nat
  deriving Repr, DecidableEq

/-- Well-formedness invariant: `selectivityBp ≤ 10000` and `elimBp = 10000 - selectivityBp`. -/
def FilterStep.WF (s : FilterStep) : Prop :=
  s.selectivityBp ≤ 10000 ∧ s.elimBp = 10000 - s.selectivityBp

/-- Construct a `FilterStep` directly from `StatsProvider.selectivityBp`. -/
def FilterStep.fromProvider (sp : StatsProvider) (source : String)
    (p : Pred) (evalCost : Nat) : FilterStep :=
  let sel := sp.selectivityBp source p
  { pred := p
    evalCost := evalCost
    selectivityBp := sel
    elimBp := 10000 - sel }

theorem FilterStep.fromProvider_wf (sp : StatsProvider) (source : String)
    (p : Pred) (evalCost : Nat) :
    (FilterStep.fromProvider sp source p evalCost).WF :=
  ⟨sp.selectivityBp_le source p, rfl⟩

/-- Exact survival probability in `ℚ` (`selectivityBp / 10000`). -/
def FilterStep.survProb (s : FilterStep) : ℚ :=
  (s.selectivityBp : ℚ) / 10000

theorem FilterStep.survProb_nonneg (s : FilterStep) : 0 ≤ s.survProb :=
  div_nonneg (Nat.cast_nonneg _) (by decide)

/-- Exact expected evaluation cost of a conjunctive filter sequence under
independence: `c₁ + p₁ * (c₂ + p₂ * (...))`. -/
def expectedEvalCost : List FilterStep → ℚ
  | [] => 0
  | s :: rest => (s.evalCost : ℚ) + s.survProb * expectedEvalCost rest

/-- Exact integer cross-multiplication comparator for Smith's rule:
`a` precedes `b` iff `elim(a) / cost(a) ≥ elim(b) / cost(b)`, i.e.
`b.elimBp * a.evalCost ≤ a.elimBp * b.evalCost`. -/
def betterFilterOrder (a b : FilterStep) : Bool :=
  decide (b.elimBp * a.evalCost ≤ a.elimBp * b.evalCost)

/-- Insert a `FilterStep` into an already-ordered list by `betterFilterOrder`. -/
def insertFilterStep (x : FilterStep) : List FilterStep → List FilterStep
  | [] => [x]
  | y :: rest =>
    if betterFilterOrder x y then x :: y :: rest
    else y :: insertFilterStep x rest

/-- Selectivity-aware filter planner: orders conjunctive filter/pruning steps
by descending expected elimination per unit cost. -/
def planFilterOrder : List FilterStep → List FilterStep
  | [] => []
  | x :: rest => insertFilterStep x (planFilterOrder rest)

private theorem insertFilterStep_perm (x : FilterStep) (xs : List FilterStep) :
    (insertFilterStep x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y rest ih =>
    unfold insertFilterStep
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y rest)

/-- Soundness: `planFilterOrder` is a permutation of the input steps (every
predicate is preserved). -/
theorem planFilterOrder_perm (steps : List FilterStep) :
    (planFilterOrder steps).Perm steps := by
  induction steps with
  | nil => exact List.Perm.refl _
  | cons x rest ih =>
    exact (insertFilterStep_perm x _).trans (ih.cons x)

/-- Adjacent-swap optimality (Smith's rule): placing `a` before `b` reduces or
preserves expected evaluation cost whenever `b.elimBp * a.evalCost ≤ a.elimBp * b.evalCost`. -/
theorem expectedEvalCost_swap_le (a b : FilterStep) (rest : List FilterStep)
    (ha : a.WF) (hb : b.WF)
    (hord : b.elimBp * a.evalCost ≤ a.elimBp * b.evalCost) :
    expectedEvalCost (a :: b :: rest) ≤ expectedEvalCost (b :: a :: rest) := by
  simp only [expectedEvalCost, FilterStep.survProb]
  rw [mul_add, mul_add, ← add_assoc, ← add_assoc]
  have htail :
      ((a.selectivityBp : ℚ) / 10000) * (((b.selectivityBp : ℚ) / 10000) * expectedEvalCost rest) =
      ((b.selectivityBp : ℚ) / 10000) * (((a.selectivityBp : ℚ) / 10000) * expectedEvalCost rest) :=
    mul_left_comm _ _ _
  rw [htail]
  apply add_le_add_right
  have hnat :
      a.evalCost * 10000 + a.selectivityBp * b.evalCost ≤
      b.evalCost * 10000 + b.selectivityBp * a.evalCost := by
    rw [ha.2, hb.2] at hord
    rw [Nat.sub_mul, Nat.sub_mul] at hord
    have ha_le : a.selectivityBp * b.evalCost ≤ 10000 * b.evalCost :=
      Nat.mul_le_mul_right _ ha.1
    have hb_le : b.selectivityBp * a.evalCost ≤ 10000 * a.evalCost :=
      Nat.mul_le_mul_right _ hb.1
    omega
  have hq :
      ((a.evalCost : ℚ) * 10000 + (a.selectivityBp : ℚ) * (b.evalCost : ℚ)) ≤
      ((b.evalCost : ℚ) * 10000 + (b.selectivityBp : ℚ) * (a.evalCost : ℚ)) := by
    exact_mod_cast hnat
  have hpos : (0 : ℚ) < 10000 := by decide
  have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hpos)
  rw [add_div, add_div, mul_div_cancel_right₀ _ (ne_of_gt hpos),
      mul_div_cancel_right₀ _ (ne_of_gt hpos), mul_div_right_comm, mul_div_right_comm] at hdiv
  exact hdiv

private theorem expectedEvalCost_cons_mono (s : FilterStep) {xs ys : List FilterStep}
    (h : expectedEvalCost xs ≤ expectedEvalCost ys) :
    expectedEvalCost (s :: xs) ≤ expectedEvalCost (s :: ys) :=
  add_le_add_left (mul_le_mul_of_nonneg_left h s.survProb_nonneg) _

/-- Prefix-invariant adjacent swap optimality. -/
theorem expectedEvalCost_swap_prefix_le (pre : List FilterStep) (a b : FilterStep)
    (suf : List FilterStep) (ha : a.WF) (hb : b.WF)
    (hord : b.elimBp * a.evalCost ≤ a.elimBp * b.evalCost) :
    expectedEvalCost (pre ++ a :: b :: suf) ≤ expectedEvalCost (pre ++ b :: a :: suf) := by
  induction pre with
  | nil => exact expectedEvalCost_swap_le a b suf ha hb hord
  | cons s rest ih =>
    simp only [List.cons_append]
    exact expectedEvalCost_cons_mono s ih

private theorem expectedEvalCost_insert_le (x : FilterStep) (xs : List FilterStep)
    (hx : x.WF) (hxs : ∀ s ∈ xs, s.WF) :
    expectedEvalCost (insertFilterStep x xs) ≤ expectedEvalCost (x :: xs) := by
  induction xs with
  | nil => exact le_rfl
  | cons y rest ih =>
    unfold insertFilterStep
    have hy : y.WF := hxs y (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s.WF := fun s hs => hxs s (List.mem_cons_of_mem _ hs)
    cases hcmp : betterFilterOrder x y with
    | true =>
      simp only [↓reduceIte]
      exact le_rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hswap_ord : x.elimBp * y.evalCost ≤ y.elimBp * x.evalCost := by
        unfold betterFilterOrder at hcmp
        have hnot : ¬ (y.elimBp * x.evalCost ≤ x.elimBp * y.evalCost) :=
          of_decide_eq_false hcmp
        omega
      have h1 : expectedEvalCost (y :: insertFilterStep x rest) ≤
          expectedEvalCost (y :: x :: rest) :=
        expectedEvalCost_cons_mono y (ih hrest)
      have h2 : expectedEvalCost (y :: x :: rest) ≤ expectedEvalCost (x :: y :: rest) :=
        expectedEvalCost_swap_le y x rest hy hx hswap_ord
      exact le_trans h1 h2

/-- Global improvement theorem: `planFilterOrder` never increases expected
evaluation cost relative to the input order for any list of well-formed steps. -/
theorem expectedEvalCost_planFilterOrder_le (steps : List FilterStep)
    (hwf : ∀ s ∈ steps, s.WF) :
    expectedEvalCost (planFilterOrder steps) ≤ expectedEvalCost steps := by
  induction steps with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [planFilterOrder]
    have hx : x.WF := hwf x (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s.WF := fun s hs => hwf s (List.mem_cons_of_mem _ hs)
    have hperm_wf : ∀ s ∈ planFilterOrder rest, s.WF :=
      fun s hs => hrest s ((planFilterOrder_perm rest).subset hs)
    have h1 := expectedEvalCost_insert_le x (planFilterOrder rest) hx hperm_wf
    have h2 := expectedEvalCost_cons_mono x (ih hrest)
    exact le_trans h1 h2

/-- Convenience planner building and ordering steps directly from a `StatsProvider`. -/
def planPredicatesFromProvider (sp : StatsProvider) (source : String)
    (preds : List (Pred × Nat)) : List FilterStep :=
  planFilterOrder (preds.map fun pc => FilterStep.fromProvider sp source pc.1 pc.2)

theorem expectedEvalCost_planPredicatesFromProvider_le (sp : StatsProvider)
    (source : String) (preds : List (Pred × Nat)) :
    expectedEvalCost (planPredicatesFromProvider sp source preds) ≤
      expectedEvalCost (preds.map fun pc => FilterStep.fromProvider sp source pc.1 pc.2) := by
  apply expectedEvalCost_planFilterOrder_le
  intro s hs
  rcases List.mem_map.mp hs with ⟨⟨p, c⟩, _, rfl⟩
  exact FilterStep.fromProvider_wf sp source p c

/-!
## #49 Metadata Acquisition Costing (Benefit vs Acquisition Cost)
-/

/-- Specification for an optional metadata acquisition decision (e.g. loading a
segment footer / `ColZoneMap`, running a `SortedKeyIndex` dive, or fetching
secondary stats) on a subdivision. -/
structure MetadataAcquisitionSpec where
  subdivisionId : Nat
  /-- Cost to acquire the metadata (in consistent cost units, e.g. nanoseconds or work). -/
  acqCost : Nat
  /-- Expected probability (`0..10000` bp) that the metadata will prune the subdivision. -/
  pruneProbBp : Nat
  /-- Cost of scanning the subdivision if metadata is not acquired (or does not prune it). -/
  scanCost : Nat
  deriving Repr, DecidableEq

/-- Build a `MetadataAcquisitionSpec` from a `StatsProvider`, `HardwareCalibration`,
and fragmentation parameters. -/
def MetadataAcquisitionSpec.fromSubdivision (cal : HardwareCalibration)
    (params : FragmentationCostParams) (sp : StatsProvider)
    (sub : Subdivision) (p : Pred) (acqResource : ResourceVector) :
    MetadataAcquisitionSpec :=
  let sel := sp.selectivityBp sub.source p
  { subdivisionId := sub.id
    acqCost := estimatedTimeNs cal acqResource
    pruneProbBp := 10000 - sel
    scanCost := estimatedTimeNs cal (subdivisionResource params sp sub p) }

/-- Acquire metadata iff expected pruning benefit strictly exceeds acquisition cost:
`acqCost * 10000 < pruneProbBp * scanCost`. -/
def shouldAcquireMetadata (spec : MetadataAcquisitionSpec) : Bool :=
  decide (spec.acqCost * 10000 < spec.pruneProbBp * spec.scanCost)

/-- Expected cost without acquiring metadata. -/
def costWithoutMetadata (spec : MetadataAcquisitionSpec) : ℚ :=
  (spec.scanCost : ℚ)

/-- Expected cost when acquiring metadata first:
`acqCost + (1 - pruneProbBp / 10000) * scanCost`. -/
def costWithMetadata (spec : MetadataAcquisitionSpec) : ℚ :=
  (spec.acqCost : ℚ) + (1 - (spec.pruneProbBp : ℚ) / 10000) * (spec.scanCost : ℚ)

/-- Expected cost of the optimal acquire-or-skip decision. -/
def plannedMetadataCost (spec : MetadataAcquisitionSpec) : ℚ :=
  if shouldAcquireMetadata spec then costWithMetadata spec else costWithoutMetadata spec

/-- Exact decision equivalence: `shouldAcquireMetadata` holds iff acquiring
metadata strictly reduces expected cost. -/
theorem shouldAcquireMetadata_iff_cost_lt (spec : MetadataAcquisitionSpec) :
    shouldAcquireMetadata spec = true ↔
      costWithMetadata spec < costWithoutMetadata spec := by
  unfold shouldAcquireMetadata costWithMetadata costWithoutMetadata
  simp only [decide_eq_true_eq]
  have hpos : (0 : ℚ) < 10000 := by decide
  rw [sub_mul, one_mul, ← add_sub_assoc, sub_lt_iff_lt_add, add_comm (spec.scanCost : ℚ),
      add_lt_add_iff_right, div_mul_eq_mul_div, lt_div_iff₀ hpos]
  exact_mod_cast Iff.rfl

theorem plannedMetadataCost_le_without (spec : MetadataAcquisitionSpec) :
    plannedMetadataCost spec ≤ costWithoutMetadata spec := by
  unfold plannedMetadataCost
  cases h : shouldAcquireMetadata spec with
  | false => exact le_rfl
  | true => exact le_of_lt ((shouldAcquireMetadata_iff_cost_lt spec).mp h)

theorem plannedMetadataCost_le_with (spec : MetadataAcquisitionSpec) :
    plannedMetadataCost spec ≤ costWithMetadata spec := by
  unfold plannedMetadataCost
  cases h : shouldAcquireMetadata spec with
  | true => exact le_rfl
  | false =>
    have hnot : ¬ (costWithMetadata spec < costWithoutMetadata spec) := by
      intro hlt
      have htrue := (shouldAcquireMetadata_iff_cost_lt spec).mpr hlt
      rw [h] at htrue
      cases htrue
    exact le_of_not_gt hnot

/-- Monotonicity: higher avoided scan cost preserves positive acquisition decisions. -/
theorem shouldAcquireMetadata_mono_scanCost {s₁ s₂ : MetadataAcquisitionSpec}
    (hacq : s₁.acqCost = s₂.acqCost) (hprob : s₁.pruneProbBp = s₂.pruneProbBp)
    (hscan : s₁.scanCost ≤ s₂.scanCost) (h : shouldAcquireMetadata s₁ = true) :
    shouldAcquireMetadata s₂ = true := by
  unfold shouldAcquireMetadata at *
  simp only [decide_eq_true_eq] at h ⊢
  rw [← hacq, ← hprob]
  exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ hscan)

/-- Anti-monotonicity: lower acquisition cost preserves positive acquisition decisions. -/
theorem shouldAcquireMetadata_anti_acqCost {s₁ s₂ : MetadataAcquisitionSpec}
    (hacq : s₂.acqCost ≤ s₁.acqCost) (hprob : s₁.pruneProbBp = s₂.pruneProbBp)
    (hscan : s₁.scanCost = s₂.scanCost) (h : shouldAcquireMetadata s₁ = true) :
    shouldAcquireMetadata s₂ = true := by
  unfold shouldAcquireMetadata at *
  simp only [decide_eq_true_eq] at h ⊢
  rw [← hprob, ← hscan]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hacq) h

/-- Greedy budgeted metadata acquisition: selects specs that have positive net
benefit and fit within the remaining metadata acquisition budget. -/
def planBudgetedMetadata (budget : Nat) :
    List MetadataAcquisitionSpec → List MetadataAcquisitionSpec
  | [] => []
  | spec :: rest =>
    if shouldAcquireMetadata spec && decide (spec.acqCost ≤ budget) then
      spec :: planBudgetedMetadata (budget - spec.acqCost) rest
    else
      planBudgetedMetadata budget rest

/-- Budget soundness: total acquisition cost of all selected metadata operations
never exceeds `budget`. -/
theorem planBudgetedMetadata_cost_le_budget (budget : Nat)
    (specs : List MetadataAcquisitionSpec) :
    ((planBudgetedMetadata budget specs).map MetadataAcquisitionSpec.acqCost).sum ≤ budget := by
  induction specs generalizing budget with
  | nil => simp [planBudgetedMetadata]
  | cons spec rest ih =>
    unfold planBudgetedMetadata
    cases hdec : (shouldAcquireMetadata spec && decide (spec.acqCost ≤ budget)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih budget
    | true =>
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      have hle : spec.acqCost ≤ budget := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
        exact hdec.2
      have hrest := ih (budget - spec.acqCost)
      omega

/-- Every metadata operation selected by `planBudgetedMetadata` has strictly
positive expected net benefit. -/
theorem planBudgetedMetadata_all_beneficial (budget : Nat)
    (specs : List MetadataAcquisitionSpec) :
    ∀ spec ∈ planBudgetedMetadata budget specs, shouldAcquireMetadata spec = true := by
  induction specs generalizing budget with
  | nil => intro _ hm; cases hm
  | cons spec rest ih =>
    intro s hs
    unfold planBudgetedMetadata at hs
    cases hdec : (shouldAcquireMetadata spec && decide (spec.acqCost ≤ budget)) with
    | false =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hs
      exact ih budget s hs
    | true =>
      simp only [hdec, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | hrest
      · exact (Bool.and_eq_true _ _ |>.mp hdec).1
      · exact ih (budget - spec.acqCost) s hrest

/-!
## #50 Adaptive Subdivision Planning (Refining Remaining Plan from Runtime Observations)
-/

/-- Runtime observation collected after executing a subdivision. -/
structure RuntimeObservation where
  subdivisionId : Nat
  source : String
  pred : Pred
  observedRows : Nat
  observedCost : Nat := 0
  deriving Repr, DecidableEq

/-- Record a runtime observation into `StatsProvider.feedback`, preserving all
certified profiles, histograms, index dives, and secondary/support hooks. -/
def recordObservation (sp : StatsProvider) (obs : RuntimeObservation) : StatsProvider :=
  { sp with feedback := sp.feedback.record obs.source obs.pred obs.observedRows }

theorem recordObservation_lookup (sp : StatsProvider) (obs : RuntimeObservation) :
    (recordObservation sp obs).feedback.lookup? obs.source obs.pred = some obs.observedRows :=
  sp.feedback.lookup_record_self obs.source obs.pred obs.observedRows

/-- Adaptive execution state tracking the live `StatsProvider`, executed
subdivisions, remaining subdivisions, and runtime observations. -/
structure AdaptiveState where
  provider : StatsProvider
  executed : List Subdivision := []
  remaining : List Subdivision := []
  observations : List RuntimeObservation := []

/-- Process the next remaining subdivision using its runtime observation:
moves it from `remaining` to `executed` and updates `provider.feedback`. -/
def AdaptiveState.step (st : AdaptiveState) (obs : RuntimeObservation) : AdaptiveState :=
  match st.remaining with
  | [] =>
    { st with
      provider := recordObservation st.provider obs
      observations := obs :: st.observations }
  | sub :: rest =>
    { provider := recordObservation st.provider obs
      executed := sub :: st.executed
      remaining := rest
      observations := obs :: st.observations }

/-- Re-estimate certified cardinality interval for all remaining subdivisions
using the updated `StatsProvider`. -/
def AdaptiveState.remainingCardInterval (st : AdaptiveState) (p : Pred) : CardInterval :=
  totalCardInterval st.provider st.remaining p

/-- Re-estimate fragmentation-aware resources for remaining subdivisions. -/
def AdaptiveState.remainingResource (st : AdaptiveState)
    (params : FragmentationCostParams) (p : Pred) : ResourceVector :=
  planResource params st.provider st.remaining p

/-- Re-plan predicate evaluation order for remaining subdivisions using the
feedback-updated `StatsProvider`. -/
def AdaptiveState.refineFilterOrder (st : AdaptiveState) (source : String)
    (preds : List (Pred × Nat)) : List FilterStep :=
  planPredicatesFromProvider st.provider source preds

/-- Empirically scale observed matching rows from executed subdivisions
(`observedMatched` out of `executedTotalRows`) to the remaining subdivisions'
capacity (`remainingTotalRows`), reusing `scaleSampledCount`. -/
def adaptiveScaleRemaining (observedMatched executedTotalRows remainingTotalRows : Nat) : Nat :=
  scaleSampledCount observedMatched executedTotalRows remainingTotalRows

theorem adaptiveScaleRemaining_zero_executed (observedMatched remainingTotalRows : Nat) :
    adaptiveScaleRemaining observedMatched 0 remainingTotalRows = 0 :=
  scaleSampledCount_zero_sample observedMatched remainingTotalRows

theorem adaptiveScaleRemaining_le_remaining (observedMatched executedTotalRows remainingTotalRows : Nat) :
    adaptiveScaleRemaining observedMatched executedTotalRows remainingTotalRows ≤ remainingTotalRows :=
  scaleSampledCount_le_population observedMatched executedTotalRows remainingTotalRows

/-- Soundness / legality non-interference: recording a runtime observation never
alters the certified `lower` or `upper` bounds of `totalCardInterval` for any
remaining subdivisions. -/
theorem recordObservation_bounds_invariant (sp : StatsProvider)
    (obs : RuntimeObservation) (subs : List Subdivision) (p : Pred) :
    (totalCardInterval (recordObservation sp obs) subs p).lower =
      (totalCardInterval sp subs p).lower ∧
    (totalCardInterval (recordObservation sp obs) subs p).upper =
      (totalCardInterval sp subs p).upper :=
  totalCardInterval_feedback_bounds_invariant sp
    (sp.feedback.record obs.source obs.pred obs.observedRows) subs p

theorem recordObservation_preserves_wf (sp : StatsProvider)
    (obs : RuntimeObservation) (subs : List Subdivision) (p : Pred) :
    (totalCardInterval (recordObservation sp obs) subs p).WF :=
  totalCardInterval_wf (recordObservation sp obs) subs p

/-- Containment invariance: runtime adaptation via `recordObservation` preserves
certified interval containment unconditionally. -/
theorem recordObservation_preserves_contains (sp : StatsProvider)
    (obs : RuntimeObservation) (subs : List Subdivision) (p : Pred) {actual : Nat}
    (hcon : (totalCardInterval sp subs p).Contains actual) :
    (totalCardInterval (recordObservation sp obs) subs p).Contains actual := by
  have ⟨hlo, hhi⟩ := recordObservation_bounds_invariant sp obs subs p
  exact ⟨by rw [hlo]; exact hcon.1, by rw [hhi]; exact hcon.2⟩

/-- Refined filter ordering after adaptive updates never increases expected
evaluation cost under the updated `StatsProvider`. -/
theorem AdaptiveState.refineFilterOrder_le_original (st : AdaptiveState)
    (source : String) (preds : List (Pred × Nat)) :
    expectedEvalCost (st.refineFilterOrder source preds) ≤
      expectedEvalCost (preds.map fun pc => FilterStep.fromProvider st.provider source pc.1 pc.2) :=
  expectedEvalCost_planPredicatesFromProvider_le st.provider source preds

/-- Progress / termination: stepping a non-empty `AdaptiveState` strictly
decreases `remaining.length` while preserving total subdivision count. -/
theorem AdaptiveState.step_progress (st : AdaptiveState) (obs : RuntimeObservation)
    (hne : st.remaining ≠ []) :
    (st.step obs).remaining.length + 1 = st.remaining.length ∧
    (st.step obs).executed.length + (st.step obs).remaining.length =
      st.executed.length + st.remaining.length := by
  cases hrem : st.remaining with
  | nil => exact (hne hrem).elim
  | cons sub rest =>
    simp [AdaptiveState.step, hrem]
    omega

end SummonDB.Cost
