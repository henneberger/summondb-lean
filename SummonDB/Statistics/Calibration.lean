import SummonDB.Statistics.Extended

namespace SummonDB.Statistics

/-!
# Histogram/MCV Calibration, Sampling Fallbacks, and Cardinality Feedback (`cost.histograms`, `cost.feedback`)

- MCV + non-MCV mass conservation equality estimator for skewed vs uniform distributions
- Absolute prediction error metrics and interval-width error bound theorem
- Safe sampling scale-up with explicit empty-sample fallback
- Source-keyed, epoch-versioned cardinality feedback store with per-source invalidation
  and certified interval reconciliation (feedback never breaks exact bounds or becomes a legality premise)
-/

/-!
## MCV + Non-MCV Equality Estimation and Error Bounds (`cost.histograms`)
-/

/-- MCV-aware equality estimator: uses exact MCV frequency on hit; otherwise distributes
remaining non-MCV mass uniformly across remaining distinct values. Returns `0` for `NULL`
or empty/all-NULL columns. -/
def mcvEqEstimate (d : ColumnDistribution) (v : Cell) : Nat :=
  if v = .null then 0
  else
    match d.mcvs.find? fun p => p.1 == v with
    | some (_, cnt) => cnt
    | none =>
      let mcvMass := freqSum d.mcvs
      let remMass := d.nonNullCount - mcvMass
      let remNdv := d.ndv - d.mcvs.length
      if remNdv = 0 then 0 else remMass / remNdv

theorem mcvEqEstimate_null (d : ColumnDistribution) : mcvEqEstimate d .null = 0 := by
  simp [mcvEqEstimate]

theorem mcvEqEstimate_hit {d : ColumnDistribution} {v : Cell} {cnt : Nat}
    (hne : v ≠ .null) (hfind : d.mcvs.find? (fun p => p.1 == v) = some (v, cnt)) :
    mcvEqEstimate d v = cnt := by
  simp [mcvEqEstimate, hne, hfind]

private theorem freqLookup_le_freqSum_of_find {α : Type} [DecidableEq α]
    {fs : List (α × Nat)} {x : α} {k : α} {cnt : Nat}
    (hfind : fs.find? (fun p => p.1 == x) = some (k, cnt)) :
    cnt ≤ freqSum fs := by
  induction fs with
  | nil => simp [List.find?] at hfind
  | cons p rest ih =>
    simp only [List.find?] at hfind
    cases hp : (p.1 == x)
    · simp only [hp] at hfind
      have h := ih hfind
      simp only [freqSum, List.map_cons, List.sum_cons] at h ⊢
      omega
    · simp only [hp, Option.some.injEq] at hfind
      subst hfind
      simp only [freqSum, List.map_cons, List.sum_cons]
      omega

theorem mcvEqEstimate_le_nonNull {d : ColumnDistribution}
    (hmass : freqSum d.mcvs ≤ d.nonNullCount) (v : Cell) :
    mcvEqEstimate d v ≤ d.nonNullCount := by
  unfold mcvEqEstimate
  by_cases hv : v = .null
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    cases hfind : d.mcvs.find? (fun p => p.1 == v) with
    | none =>
      dsimp only
      by_cases hrem : d.ndv - d.mcvs.length = 0
      · simp [hrem]
      · simp only [hrem, ↓reduceIte]
        exact le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    | some p =>
      rcases p with ⟨k, cnt⟩
      dsimp only
      exact le_trans (freqLookup_le_freqSum_of_find hfind) hmass

/-- Uniform-NDV equality estimate (baseline without MCVs): `nonNullCount / ndv`. -/
def uniformEqEstimate (d : ColumnDistribution) (v : Cell) : Nat :=
  if v = .null || d.ndv = 0 then 0 else d.nonNullCount / d.ndv

/-- Absolute prediction error `|actual - predicted|`. -/
def absError (actual predicted : Nat) : Nat :=
  if actual ≤ predicted then predicted - actual else actual - predicted

theorem absError_self (n : Nat) : absError n n = 0 := by
  simp [absError]

theorem absError_symm (a b : Nat) : absError a b = absError b a := by
  unfold absError
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp [h1, h2]
  omega

/-- Any well-formed interval containing the actual count bounds the estimator's absolute error
by the interval width `upper - lower`. -/
theorem absError_le_width_of_contains {iv : CardInterval} {actual : Nat}
    (hwf : iv.WF) (hcon : iv.Contains actual) :
    absError actual iv.estimate ≤ iv.upper - iv.lower := by
  unfold absError CardInterval.WF CardInterval.Contains at *
  split <;> omega

/-!
## Sampling Scale-Up with Explicit Empty-Sample Fallback
-/

/-- Scale an observed count from a sample of size `sampleRows` to a table of size `populationRows`.
Explicitly returns `0` when `sampleRows = 0` and caps at `populationRows`. -/
def scaleSampledCount (sampleCount sampleRows populationRows : Nat) : Nat :=
  if sampleRows = 0 then 0
  else min populationRows ((sampleCount * populationRows) / sampleRows)

theorem scaleSampledCount_zero_sample (sampleCount populationRows : Nat) :
    scaleSampledCount sampleCount 0 populationRows = 0 := rfl

theorem scaleSampledCount_le_population (sampleCount sampleRows populationRows : Nat) :
    scaleSampledCount sampleCount sampleRows populationRows ≤ populationRows := by
  unfold scaleSampledCount
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem scaleSampledCount_exact_when_full {sampleCount populationRows : Nat}
    (hle : sampleCount ≤ populationRows) :
    scaleSampledCount sampleCount populationRows populationRows = sampleCount := by
  unfold scaleSampledCount
  by_cases h0 : populationRows = 0
  · subst h0
    simp only [↓reduceIte]
    omega
  · simp only [h0, ↓reduceIte]
    rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0)]
    exact Nat.min_eq_right hle

/-!
## Cardinality Feedback with Source Identity and Epoch Invalidation (`cost.feedback`)
-/

structure FeedbackKey where
  source : String
  pred : Pred
  deriving Repr, DecidableEq

structure FeedbackEntry where
  key : FeedbackKey
  observedRows : Nat
  sourceEpoch : Nat
  deriving Repr, DecidableEq

structure FeedbackStore where
  entries : List FeedbackEntry := []
  sourceEpochs : String → Nat := fun _ => 0

def FeedbackStore.empty : FeedbackStore := {}

/-- Record an observed row count for `(source, p)` stamped with `source`'s current epoch. -/
def FeedbackStore.record (fs : FeedbackStore) (source : String) (p : Pred)
    (observedRows : Nat) : FeedbackStore :=
  let key : FeedbackKey := ⟨source, p⟩
  let filtered := fs.entries.filter fun e => e.key != key
  { fs with
    entries := { key := key, observedRows := observedRows, sourceEpoch := fs.sourceEpochs source } :: filtered }

/-- Increment `source`'s epoch, invalidating all prior feedback entries for `source` while
leaving other sources intact. -/
def FeedbackStore.bumpEpoch (fs : FeedbackStore) (source : String) : FeedbackStore :=
  { fs with
    sourceEpochs := fun s => if s == source then fs.sourceEpochs source + 1 else fs.sourceEpochs s }

/-- Drop all entries for `source` and advance its epoch. -/
def FeedbackStore.invalidateSource (fs : FeedbackStore) (source : String) : FeedbackStore :=
  { entries := fs.entries.filter fun e => e.key.source != source
    sourceEpochs := fun s => if s == source then fs.sourceEpochs source + 1 else fs.sourceEpochs s }

/-- Lookup fresh feedback for `(source, p)`. Stale-epoch entries are ignored (`none`). -/
def FeedbackStore.lookup? (fs : FeedbackStore) (source : String) (p : Pred) : Option Nat :=
  let key : FeedbackKey := ⟨source, p⟩
  match fs.entries.find? fun e => e.key == key && e.sourceEpoch == fs.sourceEpochs source with
  | some e => some e.observedRows
  | none => none

/-- Reconcile fresh feedback with a certified `CardInterval`. Clamps the observed estimate inside
`[base.lower, base.upper]`, preserving `WF` and `Contains` unconditionally. -/
def FeedbackStore.applyToInterval (fs : FeedbackStore) (source : String) (p : Pred)
    (base : CardInterval) : CardInterval :=
  match fs.lookup? source p with
  | some obs => CardInterval.ofBounds base.lower obs base.upper
  | none => base

/-- Estimate rows using fresh feedback if available (clamped to `maxRows`), else `fallback`. -/
def FeedbackStore.estimateRows (fs : FeedbackStore) (source : String) (p : Pred)
    (fallback maxRows : Nat) : Nat :=
  match fs.lookup? source p with
  | some obs => min maxRows obs
  | none => fallback

theorem FeedbackStore.lookup_record_self (fs : FeedbackStore) (source : String) (p : Pred)
    (obs : Nat) :
    (fs.record source p obs).lookup? source p = some obs := by
  simp [FeedbackStore.record, FeedbackStore.lookup?]

private theorem find?_filter_ne {α : Type} (xs : List α) (p q : α → Bool)
    (himp : ∀ x, p x = true → q x = true) :
    (xs.filter q).find? p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases hq : q x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.find?]
      cases hp : p x
      · exact ih
      · have := himp x hp; rw [hq] at this; cases this
    · simp only [↓reduceIte, List.find?]
      cases hp : p x
      · exact ih
      · rfl

theorem FeedbackStore.lookup_record_other_source (fs : FeedbackStore)
    {s1 s2 : String} (hne : s2 ≠ s1) (p1 p2 : Pred) (obs : Nat) :
    (fs.record s1 p1 obs).lookup? s2 p2 = fs.lookup? s2 p2 := by
  unfold FeedbackStore.record FeedbackStore.lookup?
  dsimp only
  have hkeyne : (({ source := s1, pred := p1 } : FeedbackKey) == ⟨s2, p2⟩) = false := by
    simp [Ne.symm hne]
  simp only [List.find?, hkeyne, Bool.false_and]
  have hfilt : (fs.entries.filter (fun e => e.key != ⟨s1, p1⟩)).find?
      (fun e => e.key == ⟨s2, p2⟩ && e.sourceEpoch == fs.sourceEpochs s2) =
      fs.entries.find? (fun e => e.key == ⟨s2, p2⟩ && e.sourceEpoch == fs.sourceEpochs s2) := by
    apply find?_filter_ne
    intro e he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    simp only [bne_iff_ne, ne_eq]
    rw [he.1]
    intro hEq
    have hs : s2 = s1 := congrArg FeedbackKey.source hEq
    exact hne hs
  rw [hfilt]

theorem FeedbackStore.lookup_bumpEpoch_other_source (fs : FeedbackStore)
    {s1 s2 : String} (hne : s2 ≠ s1) (p : Pred) :
    (fs.bumpEpoch s1).lookup? s2 p = fs.lookup? s2 p := by
  unfold FeedbackStore.bumpEpoch FeedbackStore.lookup?
  simp [hne]

theorem FeedbackStore.lookup_invalidateSource_self (fs : FeedbackStore)
    (source : String) (p : Pred) :
    (fs.invalidateSource source).lookup? source p = none := by
  unfold FeedbackStore.invalidateSource FeedbackStore.lookup?
  dsimp only
  have hnone :
      (fs.entries.filter (fun e => e.key.source != source)).find?
        (fun e => e.key == ⟨source, p⟩ && e.sourceEpoch == (if (source == source) = true then fs.sourceEpochs source + 1 else fs.sourceEpochs source)) = none := by
    rw [List.find?_eq_none]
    intro e he
    have hne := (List.mem_filter.mp he).2
    simp only [bne_iff_ne] at hne
    intro hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hs : e.key.source = source := congrArg FeedbackKey.source hmatch.1
    exact hne hs
  rw [hnone]

theorem FeedbackStore.lookup_invalidateSource_other_source (fs : FeedbackStore)
    {s1 s2 : String} (hne : s2 ≠ s1) (p : Pred) :
    (fs.invalidateSource s1).lookup? s2 p = fs.lookup? s2 p := by
  unfold FeedbackStore.invalidateSource FeedbackStore.lookup?
  dsimp only
  have hbeq : (s2 == s1) = false := by simp [hne]
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  have hfilt :
      (fs.entries.filter (fun e => e.key.source != s1)).find?
        (fun e => e.key == ⟨s2, p⟩ && e.sourceEpoch == fs.sourceEpochs s2) =
      fs.entries.find? (fun e => e.key == ⟨s2, p⟩ && e.sourceEpoch == fs.sourceEpochs s2) := by
    apply find?_filter_ne
    intro e he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    simp only [bne_iff_ne]
    rw [he.1]
    exact hne
  rw [hfilt]

theorem FeedbackStore.lookup_bumpEpoch_record_invalidates (fs : FeedbackStore)
    (source : String) (p : Pred) (obs : Nat)
    (hfresh : ∀ e ∈ fs.entries, e.key.source = source → e.sourceEpoch ≤ fs.sourceEpochs source) :
    ((fs.record source p obs).bumpEpoch source).lookup? source p = none := by
  unfold FeedbackStore.record FeedbackStore.bumpEpoch FeedbackStore.lookup?
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  have hnone :
      (({ key := ⟨source, p⟩, observedRows := obs, sourceEpoch := fs.sourceEpochs source } ::
          fs.entries.filter (fun e => e.key != ⟨source, p⟩)).find?
        (fun e => e.key == ⟨source, p⟩ && e.sourceEpoch == fs.sourceEpochs source + 1)) = none := by
    rw [List.find?_eq_none]
    intro e he hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases List.mem_cons.mp he with rfl | hmem
    · have h2 := hmatch.2; dsimp only at h2; omega
    · have hsrc : e.key.source = source := congrArg FeedbackKey.source hmatch.1
      have hle := hfresh e (List.mem_filter.mp hmem).1 hsrc
      have h2 := hmatch.2
      omega
  rw [hnone]

theorem FeedbackStore.applyToInterval_wf (fs : FeedbackStore) (source : String) (p : Pred)
    {base : CardInterval} (hwf : base.WF) :
    (fs.applyToInterval source p base).WF := by
  unfold FeedbackStore.applyToInterval
  cases fs.lookup? source p with
  | none => exact hwf
  | some obs => exact CardInterval.ofBounds_wf _ _ _

theorem FeedbackStore.applyToInterval_preserves_contains (fs : FeedbackStore)
    (source : String) (p : Pred) {base : CardInterval} {actual : Nat}
    (hcon : base.Contains actual) :
    (fs.applyToInterval source p base).Contains actual := by
  unfold FeedbackStore.applyToInterval
  cases fs.lookup? source p with
  | none => exact hcon
  | some obs => exact CardInterval.ofBounds_contains hcon.1 hcon.2

theorem FeedbackStore.estimateRows_le_max (fs : FeedbackStore) (source : String) (p : Pred)
    {fallback maxRows : Nat} (hfb : fallback ≤ maxRows) :
    fs.estimateRows source p fallback maxRows ≤ maxRows := by
  unfold FeedbackStore.estimateRows
  cases fs.lookup? source p with
  | none => exact hfb
  | some obs => exact Nat.min_le_left _ _

/-- Version validity check for a single feedback entry against the store's current source epoch. -/
def FeedbackStore.isValidEntry (fs : FeedbackStore) (e : FeedbackEntry) : Bool :=
  e.sourceEpoch == fs.sourceEpochs e.key.source

/-- Any store in which every entry for `(source, p)` has a mismatched epoch returns `none`. -/
theorem FeedbackStore.lookup_rejects_stale_epoch (fs : FeedbackStore) (source : String) (p : Pred)
    (hstale : ∀ e ∈ fs.entries, e.key = ⟨source, p⟩ → e.sourceEpoch ≠ fs.sourceEpochs source) :
    fs.lookup? source p = none := by
  unfold FeedbackStore.lookup?
  dsimp only
  have hnone :
      (fs.entries.find? fun e => e.key == ⟨source, p⟩ && e.sourceEpoch == fs.sourceEpochs source) = none := by
    rw [List.find?_eq_none]
    intro e he hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    exact hstale e he hmatch.1 hmatch.2
  rw [hnone]

/-- Legality non-interference: feedback reconciliation NEVER alters certified `lower` or `upper`
bounds of a well-formed interval, so erroneous or stale observations can never tighten bounds
or supply legality evidence. -/
theorem FeedbackStore.applyToInterval_bounds_invariant (fs : FeedbackStore) (source : String) (p : Pred)
    {base : CardInterval} (hwf : base.WF) :
    (fs.applyToInterval source p base).lower = base.lower ∧
    (fs.applyToInterval source p base).upper = base.upper := by
  unfold FeedbackStore.applyToInterval
  cases fs.lookup? source p with
  | none => exact ⟨rfl, rfl⟩
  | some obs =>
    unfold CardInterval.ofBounds
    have hle : base.lower ≤ base.upper := le_trans hwf.1 hwf.2
    simp [Nat.max_eq_right hle]

end SummonDB.Statistics
