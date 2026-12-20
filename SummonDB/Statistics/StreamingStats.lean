import SummonDB.Statistics.Changes
import SummonDB.Statistics.Profile
import SummonDB.Semantics.Predicates

namespace SummonDB.Statistics

/-! Pure signed-change representation for `Statistics` (zero dependency on `Stream`). -/

structure WeightedChange where
  row : Row
  weight : Int
  deriving Repr, DecidableEq, Hashable

abbrev StatDelta := List WeightedChange

namespace StatDelta

def totalWeight : StatDelta → Int
  | [] => 0
  | c :: cs => c.weight + totalWeight cs

def ofTable (t : Table) : StatDelta := t.map fun r => ⟨r, 1⟩
def retractTable (t : Table) : StatDelta := t.map fun r => ⟨r, -1⟩

def filterPred (p : Pred) (d : StatDelta) : StatDelta :=
  d.filter fun c => test p c.row

def filterPred_cons (p : Pred) (c : WeightedChange) (cs : StatDelta) :
    filterPred p (c :: cs) = if test p c.row then c :: filterPred p cs else filterPred p cs := by
  simp only [filterPred, List.filter_cons]

def addEntry (r : Row) (w : Int) : StatDelta → StatDelta
  | [] => if w == 0 then [] else [⟨r, w⟩]
  | c :: cs =>
    if c.row = r then
      let w' := c.weight + w
      if w' == 0 then cs else ⟨r, w'⟩ :: cs
    else
      c :: addEntry r w cs

def compact : StatDelta → StatDelta
  | [] => []
  | c :: cs => addEntry c.row c.weight (compact cs)

end StatDelta

/-!
# Versioned and Streaming Statistics (#31–#40)

Formalizes the ten versioned and streaming statistics reusing `SummonDB.Statistics.Changes`,
`SummonDB.Statistics.Profile`, and `SummonDB.Stream.Updates.Delta`:

- **#31** Insert, update, and deletion rates (`MutationRates`, `mutationRates`)
- **#32** Change amplification per operator (`OperatorAmplification`, `operatorAmplification`)
- **#33** Snapshot overlap (`SnapshotOverlapStats`, `snapshotOverlapStats`)
- **#34** Unchanged fragment ratios (`FragmentStability`, `fragmentStability`)
- **#35** Materialized state growth rates (`StateGrowthStats`, `stateGrowthStats`)
- **#36** Retraction frequencies (`RetractionStats`, `retractionStats`)
- **#37** Event-time lateness distributions (`LatenessSummary`, `latenessSummary`)
- **#38** Key lifetime distributions (`LifetimeSummary`, `lifetimeSummary`)
- **#39** Temporal correlation (`TemporalCorrelationStats`, `temporalCorrelationStats`)
- **#40** Incremental maintenance selectivity (`MaintenanceSelectivityStats`, `maintenanceSelectivityStats`)
-/

/-! ## Shared Rational and Delta Helpers -/

theorem ratio?_none_of_zero (n : Nat) : ratio? n 0 = none := by
  simp [ratio?]

theorem ratio?_some_of_pos {n d : Nat} (hd : 0 < d) :
    ratio? n d = some ((n : ℚ) / d) := by
  have hne : d ≠ 0 := Nat.ne_of_gt hd
  simp [ratio?, hne]

theorem ratio?_nonneg {n d : Nat} {q : ℚ} (h : ratio? n d = some q) : 0 ≤ q := by
  unfold ratio? at h
  split at h
  · cases h
  · injection h with hq
    rw [← hq]
    exact div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)

theorem ratio?_le_one {n d : Nat} {q : ℚ} (hle : n ≤ d) (h : ratio? n d = some q) : q ≤ 1 := by
  unfold ratio? at h
  split at h
  · cases h
  · injection h with hq
    rw [← hq]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg d)

theorem ratio?_bounds {n d : Nat} {q : ℚ} (hle : n ≤ d) (h : ratio? n d = some q) :
    0 ≤ q ∧ q ≤ 1 :=
  ⟨ratio?_nonneg h, ratio?_le_one hle h⟩

theorem ratio?_self {d : Nat} (hd : 0 < d) : ratio? d d = some 1 := by
  rw [ratio?_some_of_pos hd]
  have hne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  simp [div_self hne]

theorem ratio?_zero_num {d : Nat} (hd : 0 < d) : ratio? 0 d = some 0 := by
  rw [ratio?_some_of_pos hd]
  simp

theorem ratio?_mono {n₁ n₂ d : Nat} {q₁ q₂ : ℚ} (hle : n₁ ≤ n₂)
    (h₁ : ratio? n₁ d = some q₁) (h₂ : ratio? n₂ d = some q₂) : q₁ ≤ q₂ := by
  unfold ratio? at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₂
    · cases h₂
    · rename_i hne
      simp only [hne, ↓reduceIte, Option.some.injEq] at h₁ h₂
      rw [← h₁, ← h₂]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg d)

/-- Total positive multiplicity in a signed `StatDelta`. -/
def deltaPositiveCount : StatDelta → Nat
  | [] => 0
  | c :: cs => (if 0 < c.weight then c.weight.toNat else 0) + deltaPositiveCount cs

/-- Total negative (retracted) multiplicity in a signed `StatDelta`. -/
def deltaNegativeCount : StatDelta → Nat
  | [] => 0
  | c :: cs => (if c.weight < 0 then (-c.weight).toNat else 0) + deltaNegativeCount cs

/-- Total absolute multiplicity turnover `∑ |w|` in a signed `StatDelta`. -/
def deltaTotalTurnover : StatDelta → Nat
  | [] => 0
  | c :: cs => c.weight.natAbs + deltaTotalTurnover cs

theorem deltaPositiveCount_add_negative (d : StatDelta) :
    deltaPositiveCount d + deltaNegativeCount d = deltaTotalTurnover d := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    simp only [deltaPositiveCount, deltaNegativeCount, deltaTotalTurnover]
    have hcell :
        (if 0 < c.weight then c.weight.toNat else 0) +
        (if c.weight < 0 then (-c.weight).toNat else 0) = c.weight.natAbs := by
      split <;> split <;> omega
    omega

theorem deltaPositiveCount_sub_negative (d : StatDelta) :
    (deltaPositiveCount d : Int) - (deltaNegativeCount d : Int) = StatDelta.totalWeight d := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    simp only [deltaPositiveCount, deltaNegativeCount, StatDelta.totalWeight]
    have hcell :
        ((if 0 < c.weight then c.weight.toNat else 0 : Nat) : Int) -
        ((if c.weight < 0 then (-c.weight).toNat else 0 : Nat) : Int) = c.weight := by
      split <;> split <;> omega
    omega

theorem deltaTotalTurnover_append (d₁ d₂ : StatDelta) :
    deltaTotalTurnover (d₁ ++ d₂) = deltaTotalTurnover d₁ + deltaTotalTurnover d₂ := by
  induction d₁ with
  | nil => simp [deltaTotalTurnover]
  | cons c cs ih => simp [deltaTotalTurnover, ih, Nat.add_assoc]

theorem deltaPositiveCount_ofTable (t : Table) :
    deltaPositiveCount (StatDelta.ofTable t) = t.length := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    change 1 + deltaPositiveCount (StatDelta.ofTable rs) = rs.length + 1
    omega

theorem deltaNegativeCount_ofTable (t : Table) :
    deltaNegativeCount (StatDelta.ofTable t) = 0 := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    change 0 + deltaNegativeCount (StatDelta.ofTable rs) = 0
    omega

theorem deltaPositiveCount_retractTable (t : Table) :
    deltaPositiveCount (StatDelta.retractTable t) = 0 := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    change 0 + deltaPositiveCount (StatDelta.retractTable rs) = 0
    omega

theorem deltaNegativeCount_retractTable (t : Table) :
    deltaNegativeCount (StatDelta.retractTable t) = t.length := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    change 1 + deltaNegativeCount (StatDelta.retractTable rs) = rs.length + 1
    omega

theorem deltaTotalTurnover_filterPred_le (p : Pred) (d : StatDelta) :
    deltaTotalTurnover (StatDelta.filterPred p d) ≤ deltaTotalTurnover d := by
  induction d with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [StatDelta.filterPred_cons]
    cases test p c.row
    · simp only [Bool.false_eq_true, ↓reduceIte, deltaTotalTurnover]
      omega
    · simp only [↓reduceIte, deltaTotalTurnover]
      omega

private theorem deltaTotalTurnover_addEntry_le (r : Row) (w : Int) (d : StatDelta) :
    deltaTotalTurnover (StatDelta.addEntry r w d) ≤ w.natAbs + deltaTotalTurnover d := by
  induction d with
  | nil =>
    unfold StatDelta.addEntry
    by_cases hw : w = 0
    · subst hw; simp [deltaTotalTurnover]
    · have hbeq : (w == 0) = false := beq_false_of_ne hw
      simp [hbeq, deltaTotalTurnover]
  | cons c cs ih =>
    unfold StatDelta.addEntry
    by_cases hcr : c.row = r
    · simp only [hcr, ↓reduceIte]
      by_cases hzero : c.weight + w = 0
      · have hbeq : (c.weight + w == 0) = true := beq_iff_eq.mpr hzero
        simp only [hbeq, ↓reduceIte, deltaTotalTurnover]
        omega
      · have hbeq : (c.weight + w == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, deltaTotalTurnover]
        have htri : (c.weight + w).natAbs ≤ c.weight.natAbs + w.natAbs :=
          Int.natAbs_add_le c.weight w
        omega
    · simp only [hcr, ↓reduceIte, deltaTotalTurnover]
      omega

/-- Consolidating a `StatDelta` never increases total absolute multiplicity turnover. -/
theorem deltaTotalTurnover_compact_le (d : StatDelta) :
    deltaTotalTurnover (StatDelta.compact d) ≤ deltaTotalTurnover d := by
  induction d with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [StatDelta.compact, deltaTotalTurnover]
    have h1 := deltaTotalTurnover_addEntry_le c.row c.weight (StatDelta.compact cs)
    omega

/-- Construct a `Changes` measurement window directly from input and output `StatDelta`s. -/
def changesOfDeltas (duration : Nat) (inDelta outDelta : StatDelta)
    (updates : Nat := 0) (affected : Option Nat := none)
    (initialBytes finalBytes : Nat := 0)
    (buckets : List Int := []) (events : List TimedKey := []) : Changes :=
  { duration := duration
    inserts := deltaPositiveCount inDelta
    updates := updates
    deletes := deltaNegativeCount inDelta
    affected := affected
    positive := deltaPositiveCount outDelta
    negative := deltaNegativeCount outDelta
    initialBytes := initialBytes
    finalBytes := finalBytes
    buckets := buckets
    events := events }

theorem changesOfDeltas_emitted (duration : Nat) (inDelta outDelta : StatDelta) :
    (changesOfDeltas duration inDelta outDelta).emitted = deltaTotalTurnover outDelta := by
  simp [changesOfDeltas, Changes.emitted, deltaPositiveCount_add_negative]

theorem changesOfDeltas_consumed (duration : Nat) (inDelta outDelta : StatDelta) :
    (changesOfDeltas duration inDelta outDelta).consumed = deltaTotalTurnover inDelta := by
  simp [changesOfDeltas, Changes.consumed, deltaPositiveCount_add_negative]

/-! ## #31 Insert, Update, and Deletion Rates -/

/-- Per-window insert, update, delete, and aggregate mutation rates (events per unit duration). -/
structure MutationRates where
  insertRate : Option ℚ
  updateRate : Option ℚ
  deleteRate : Option ℚ
  totalRate : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #31 insert, update, delete, and total mutation rates from a `Changes` window. -/
def mutationRates (c : Changes) (provenance : StatProvenance := {}) : MutationRates :=
  let (ins, upd, del) := c.rates
  { insertRate := ins
    updateRate := upd
    deleteRate := del
    totalRate := ratio? c.consumed c.duration
    provenance := provenance }

/-- Compute #31 mutation rates directly from a signed `StatDelta` and update count. -/
def mutationRatesOfDelta (duration : Nat) (d : StatDelta) (updates : Nat := 0)
    (provenance : StatProvenance := {}) : MutationRates :=
  mutationRates (changesOfDeltas duration d [] updates) provenance

theorem mutationRates_zero_duration {c : Changes} (hd : c.duration = 0)
    (prov : StatProvenance := {}) :
    let m := mutationRates c prov
    m.insertRate = none ∧ m.updateRate = none ∧ m.deleteRate = none ∧ m.totalRate = none := by
  simp [mutationRates, Changes.rates, hd, ratio?]

theorem mutationRates_nonneg {c : Changes} (hd : 0 < c.duration)
    (prov : StatProvenance := {}) :
    ∃ ri ru rd rt,
      (mutationRates c prov).insertRate = some ri ∧
      (mutationRates c prov).updateRate = some ru ∧
      (mutationRates c prov).deleteRate = some rd ∧
      (mutationRates c prov).totalRate = some rt ∧
      0 ≤ ri ∧ 0 ≤ ru ∧ 0 ≤ rd ∧ 0 ≤ rt := by
  refine ⟨(c.inserts : ℚ) / c.duration, (c.updates : ℚ) / c.duration,
    (c.deletes : ℚ) / c.duration, (c.consumed : ℚ) / c.duration, ?_⟩
  simp only [mutationRates, Changes.rates, ratio?_some_of_pos hd, true_and]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-- Exact rate conservation: insert + update + delete rate equals total consumption rate. -/
theorem mutationRates_sum_eq_total {c : Changes} {ri ru rd rt : ℚ}
    (prov : StatProvenance := {})
    (hi : (mutationRates c prov).insertRate = some ri)
    (hu : (mutationRates c prov).updateRate = some ru)
    (hd : (mutationRates c prov).deleteRate = some rd)
    (ht : (mutationRates c prov).totalRate = some rt) :
    ri + ru + rd = rt := by
  simp only [mutationRates, Changes.rates, ratio?] at hi hu hd ht
  split at hi
  · cases hi
  · rename_i hne
    simp only [hne, ↓reduceIte, Option.some.injEq] at hi hu hd ht
    rw [← hi, ← hu, ← hd, ← ht, Changes.consumed]
    rw [← add_div, ← add_div]
    push_cast
    rfl

theorem mutationRates_parts_le_total {c : Changes} {ri ru rd rt : ℚ}
    (prov : StatProvenance := {})
    (hi : (mutationRates c prov).insertRate = some ri)
    (hu : (mutationRates c prov).updateRate = some ru)
    (hd : (mutationRates c prov).deleteRate = some rd)
    (ht : (mutationRates c prov).totalRate = some rt) :
    ri ≤ rt ∧ ru ≤ rt ∧ rd ≤ rt := by
  simp only [mutationRates, Changes.rates] at hi hu hd ht
  refine ⟨ratio?_mono ?_ hi ht, ratio?_mono ?_ hu ht, ratio?_mono ?_ hd ht⟩ <;>
    simp [Changes.consumed] <;> omega

/-! ## #32 Change Amplification per Operator -/

/-- Operator-level change amplification: ratio of emitted to consumed change records. -/
structure OperatorAmplification where
  operatorName : String
  consumed : Nat
  emitted : Nat
  factor : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #32 operator change amplification from a `Changes` window. -/
def operatorAmplification (operatorName : String) (c : Changes)
    (provenance : StatProvenance := {}) : OperatorAmplification :=
  { operatorName := operatorName
    consumed := c.consumed
    emitted := c.emitted
    factor := c.amplification
    provenance := provenance }

/-- Compute #32 operator change amplification directly from input and output `StatDelta`s. -/
def deltaAmplification (operatorName : String) (inDelta outDelta : StatDelta)
    (provenance : StatProvenance := {}) : OperatorAmplification :=
  operatorAmplification operatorName (changesOfDeltas 1 inDelta outDelta) provenance

theorem operatorAmplification_none_of_zero {name : String} {c : Changes}
    (hc : c.consumed = 0) (prov : StatProvenance := {}) :
    (operatorAmplification name c prov).factor = none := by
  simp [operatorAmplification, Changes.amplification, hc, ratio?]

theorem operatorAmplification_nonneg {name : String} {c : Changes} {q : ℚ}
    (prov : StatProvenance := {})
    (h : (operatorAmplification name c prov).factor = some q) : 0 ≤ q :=
  ratio?_nonneg h

theorem operatorAmplification_le_one_of_le {name : String} {c : Changes} {q : ℚ}
    (prov : StatProvenance := {})
    (hle : c.emitted ≤ c.consumed)
    (h : (operatorAmplification name c prov).factor = some q) : q ≤ 1 :=
  ratio?_le_one hle h

/-- Filtering a `StatDelta` never amplifies change volume (`factor ≤ 1`). -/
theorem filterPred_deltaAmplification_le_one (name : String) (p : Pred) (d : StatDelta)
    {q : ℚ} (prov : StatProvenance := {})
    (h : (deltaAmplification name d (StatDelta.filterPred p d) prov).factor = some q) :
    0 ≤ q ∧ q ≤ 1 := by
  have hle : (changesOfDeltas 1 d (StatDelta.filterPred p d)).emitted ≤
      (changesOfDeltas 1 d (StatDelta.filterPred p d)).consumed := by
    rw [changesOfDeltas_emitted, changesOfDeltas_consumed]
    exact deltaTotalTurnover_filterPred_le p d
  exact ratio?_bounds hle h

/-- Compacting a `StatDelta` never amplifies change volume (`factor ≤ 1`). -/
theorem compact_deltaAmplification_le_one (name : String) (d : StatDelta)
    {q : ℚ} (prov : StatProvenance := {})
    (h : (deltaAmplification name d (StatDelta.compact d) prov).factor = some q) :
    0 ≤ q ∧ q ≤ 1 := by
  have hle : (changesOfDeltas 1 d (StatDelta.compact d)).emitted ≤
      (changesOfDeltas 1 d (StatDelta.compact d)).consumed := by
    rw [changesOfDeltas_emitted, changesOfDeltas_consumed]
    exact deltaTotalTurnover_compact_le d
  exact ratio?_bounds hle h

/-! ## #33 Snapshot Overlap -/

/-- Multiset overlap statistics between two versioned snapshots. -/
structure SnapshotOverlapStats where
  beforeCount : Nat
  afterCount : Nat
  overlap : Nat
  beforeCoverage : Option ℚ
  afterCoverage : Option ℚ
  jaccard : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #33 snapshot overlap, directional coverages, and multiset Jaccard similarity. -/
def snapshotOverlapStats {α : Type} [DecidableEq α] (before after : List α)
    (provenance : StatProvenance := {}) : SnapshotOverlapStats :=
  let ov := snapshotOverlap before after
  let unionCount := before.length + after.length - ov
  { beforeCount := before.length
    afterCount := after.length
    overlap := ov
    beforeCoverage := ratio? ov before.length
    afterCoverage := ratio? ov after.length
    jaccard := ratio? ov unionCount
    provenance := provenance }

private theorem sum_map_min_le_fst {α : Type} (fs : List (α × Nat)) (g : α → Nat) :
    (fs.map fun p => min p.2 (g p.1)).sum ≤ freqSum fs := by
  induction fs with
  | nil => simp [freqSum]
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, freqSum] at ih ⊢
    have hmin : min p.2 (g p.1) ≤ p.2 := Nat.min_le_left _ _
    omega

private theorem sum_map_min_le_snd {α : Type} (fs : List (α × Nat)) (g : α → Nat) :
    (fs.map fun p => min p.2 (g p.1)).sum ≤ (fs.map fun p => g p.1).sum := by
  induction fs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hmin : min p.2 (g p.1) ≤ g p.1 := Nat.min_le_right _ _
    omega

private theorem sum_indicator_nodup_le_one {α : Type} [DecidableEq α] (a : α) :
    ∀ {keys : List α}, keys.Nodup →
      (keys.map fun k => if a == k then 1 else 0).sum ≤ 1
  | [], _ => by simp
  | k :: ks, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases h : a = k
    · subst h
      have hzero : (ks.map fun x => if a == x then 1 else 0).sum = 0 := by
        have hnot : a ∉ ks := hnd.1
        clear hnd
        induction ks with
        | nil => simp
        | cons y ys ih =>
          simp only [List.mem_cons, not_or] at hnot
          have hne : (a == y) = false := beq_false_of_ne hnot.1
          simp only [List.map_cons, List.sum_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih hnot.2
      simp only [beq_self_eq_true, ↓reduceIte, hzero, Nat.add_zero]
      exact le_rfl
    · have hne : (a == k) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact sum_indicator_nodup_le_one a hnd.2

private theorem sum_count_nodup_le_length {α : Type} [DecidableEq α]
    {keys : List α} (hnd : keys.Nodup) (ys : List α) :
    (keys.map fun k => ys.count k).sum ≤ ys.length := by
  induction ys with
  | nil =>
    have hzero : (keys.map fun k => ([] : List α).count k).sum = 0 := by
      induction keys with
      | nil => simp
      | cons _ _ ih => simp [ih]
    simp [hzero]
  | cons a rest ih =>
    have hsplit :
        (keys.map fun k => (a :: rest).count k).sum =
        (keys.map fun k => rest.count k).sum +
        (keys.map fun k => if a == k then 1 else 0).sum := by
      clear ih hnd
      induction keys with
      | nil => simp
      | cons k ks ihk =>
        simp only [List.map_cons, List.sum_cons, List.count_cons]
        have hcomm : (k == a) = (a == k) := by
          by_cases h : k = a
          · subst h; simp
          · have h1 : (k == a) = false := beq_false_of_ne h
            have h2 : (a == k) = false := beq_false_of_ne (Ne.symm h)
            simp [h1, h2]
        simp only [List.count_cons] at ihk
        omega
    have hind := sum_indicator_nodup_le_one a hnd
    simp only [List.length_cons]
    omega

private theorem freqLookup_of_nodup_mem {α : Type} [DecidableEq α]
    {fs : List (α × Nat)} (hnd : (fs.map Prod.fst).Nodup) {p : α × Nat} (hp : p ∈ fs) :
    freqLookup fs p.1 = p.2 := by
  induction fs with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨k, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [freqLookup]
    · have hne : k ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
      simp [freqLookup, hne, ih hnd.2 hmem]

theorem snapshotOverlap_le_left {α : Type} [DecidableEq α] (before after : List α) :
    snapshotOverlap before after ≤ before.length := by
  unfold snapshotOverlap
  calc
    ((buildFreqTable before).map fun p => min p.2 (freqLookup (buildFreqTable after) p.1)).sum
        ≤ freqSum (buildFreqTable before) := sum_map_min_le_fst _ _
    _ = before.length := freqSum_buildFreqTable before

theorem snapshotOverlap_le_right {α : Type} [DecidableEq α] (before after : List α) :
    snapshotOverlap before after ≤ after.length := by
  unfold snapshotOverlap
  have h1 := sum_map_min_le_snd (buildFreqTable before) (freqLookup (buildFreqTable after))
  have h2 :
      ((buildFreqTable before).map fun p => freqLookup (buildFreqTable after) p.1).sum =
      (((buildFreqTable before).map Prod.fst).map fun k => after.count k).sum := by
    rw [List.map_map]
    rw [List.map_congr_left fun p _ => freqLookup_buildFreqTable after p.1]
    rfl
  have h3 := sum_count_nodup_le_length (buildFreqTable_nodup_keys before) after
  rw [h2] at h1
  exact le_trans h1 h3

theorem snapshotOverlap_self {α : Type} [DecidableEq α] (xs : List α) :
    snapshotOverlap xs xs = xs.length := by
  unfold snapshotOverlap
  have hmap :
      List.map (fun p => min p.2 (freqLookup (buildFreqTable xs) p.1)) (buildFreqTable xs) =
      List.map Prod.snd (buildFreqTable xs) := by
    apply List.map_congr_left
    intro p hp
    rw [freqLookup_of_nodup_mem (buildFreqTable_nodup_keys xs) hp, Nat.min_self]
  exact (congrArg List.sum hmap).trans (freqSum_buildFreqTable xs)

theorem snapshotOverlap_nil_left {α : Type} [DecidableEq α] (after : List α) :
    snapshotOverlap ([] : List α) after = 0 := by
  simp [snapshotOverlap, buildFreqTable]

theorem snapshotOverlap_nil_right {α : Type} [DecidableEq α] (before : List α) :
    snapshotOverlap before ([] : List α) = 0 := by
  have h := snapshotOverlap_le_right before []
  simp at h
  exact h

theorem snapshotOverlapStats_beforeCoverage_bounds {α : Type} [DecidableEq α]
    (before after : List α) {q : ℚ} (prov : StatProvenance := {})
    (h : (snapshotOverlapStats before after prov).beforeCoverage = some q) :
    0 ≤ q ∧ q ≤ 1 :=
  ratio?_bounds (snapshotOverlap_le_left before after) h

theorem snapshotOverlapStats_afterCoverage_bounds {α : Type} [DecidableEq α]
    (before after : List α) {q : ℚ} (prov : StatProvenance := {})
    (h : (snapshotOverlapStats before after prov).afterCoverage = some q) :
    0 ≤ q ∧ q ≤ 1 :=
  ratio?_bounds (snapshotOverlap_le_right before after) h

theorem snapshotOverlapStats_jaccard_bounds {α : Type} [DecidableEq α]
    (before after : List α) {q : ℚ} (prov : StatProvenance := {})
    (h : (snapshotOverlapStats before after prov).jaccard = some q) :
    0 ≤ q ∧ q ≤ 1 := by
  have hl := snapshotOverlap_le_left before after
  have hr := snapshotOverlap_le_right before after
  have hle : snapshotOverlap before after ≤
      before.length + after.length - snapshotOverlap before after := by omega
  exact ratio?_bounds hle h

/-! ## #34 Unchanged Fragment Ratios -/

/-- Fragment-level version stability between consecutive storage snapshots. -/
structure FragmentStability where
  beforeFragments : Nat
  afterFragments : Nat
  unchangedCount : Nat
  unchangedRatio : Option ℚ
  churnRatio : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #34 unchanged fragment ratio and complementary churn ratio. -/
def fragmentStability (before after : List (String × Nat))
    (provenance : StatProvenance := {}) : FragmentStability :=
  let b := before.eraseDups
  let a := after.eraseDups
  let unchanged := snapshotOverlap b a
  { beforeFragments := b.length
    afterFragments := a.length
    unchangedCount := unchanged
    unchangedRatio := unchangedRatio before after
    churnRatio := ratio? (a.length - unchanged) a.length
    provenance := provenance }

theorem unchangedRatio_nil_right (before : List (String × Nat)) :
    unchangedRatio before [] = none := by
  simp [unchangedRatio, ratio?, List.eraseDups, List.eraseDups.loop]

theorem unchangedRatio_bounds (before after : List (String × Nat)) {q : ℚ}
    (h : unchangedRatio before after = some q) : 0 ≤ q ∧ q ≤ 1 :=
  ratio?_bounds (snapshotOverlap_le_right before.eraseDups after.eraseDups) h

theorem unchangedRatio_self {xs : List (String × Nat)} (hne : xs ≠ []) :
    unchangedRatio xs xs = some 1 := by
  unfold unchangedRatio
  rw [snapshotOverlap_self]
  have hpos : 0 < xs.eraseDups.length := by
    have hacc : ∀ (l acc : List (String × Nat)), acc ≠ [] →
        List.eraseDups.loop l acc ≠ [] := by
      intro l
      induction l with
      | nil => intro acc h; simpa [List.eraseDups.loop] using h
      | cons y ys ih =>
        intro acc hacc
        unfold List.eraseDups.loop
        split
        · exact ih acc hacc
        · exact ih (y :: acc) (List.cons_ne_nil _ _)
    have hne' : xs.eraseDups ≠ [] := by
      cases xs with
      | nil => exact absurd rfl hne
      | cons x rest =>
        unfold List.eraseDups List.eraseDups.loop
        simp only [List.elem_eq_contains, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
        exact hacc rest [x] (List.cons_ne_nil _ _)
    exact List.length_pos_iff.mpr hne'
  exact ratio?_self hpos

theorem fragmentStability_partition (before after : List (String × Nat)) {u ch : ℚ}
    (prov : StatProvenance := {})
    (hu : (fragmentStability before after prov).unchangedRatio = some u)
    (hc : (fragmentStability before after prov).churnRatio = some ch) :
    u + ch = 1 := by
  simp only [fragmentStability, unchangedRatio, ratio?] at hu hc
  split at hu
  · cases hu
  · rename_i hne
    simp only [hne, ↓reduceIte, Option.some.injEq] at hu hc
    rw [← hu, ← hc, ← add_div]
    have hle : snapshotOverlap before.eraseDups after.eraseDups ≤ after.eraseDups.length :=
      snapshotOverlap_le_right _ _
    have hsum : snapshotOverlap before.eraseDups after.eraseDups +
        (after.eraseDups.length - snapshotOverlap before.eraseDups after.eraseDups) =
        after.eraseDups.length := Nat.add_sub_of_le hle
    have hcast :
        (snapshotOverlap before.eraseDups after.eraseDups : ℚ) +
        ((after.eraseDups.length - snapshotOverlap before.eraseDups after.eraseDups : Nat) : ℚ) =
        (after.eraseDups.length : ℚ) := by
      exact_mod_cast hsum
    rw [hcast]
    have hqne : (after.eraseDups.length : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact div_self hqne

/-! ## #35 Materialized State Growth Rates -/

/-- Materialized operator state growth metrics over a measurement window. -/
structure StateGrowthStats where
  initialBytes : Nat
  finalBytes : Nat
  peakBytes : Nat
  duration : Nat
  netDeltaBytes : Int
  growthRate : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #35 materialized state growth rate and footprint summary from `Changes`. -/
def stateGrowthStats (c : Changes) (provenance : StatProvenance := {}) : StateGrowthStats :=
  { initialBytes := c.initialBytes
    finalBytes := c.finalBytes
    peakBytes := c.peak
    duration := c.duration
    netDeltaBytes := (c.finalBytes : Int) - c.initialBytes
    growthRate := c.growth
    provenance := provenance }

/-- Certified `CardInterval` bounding observed state bytes across the window `[min, final, peak]`. -/
def stateBytesInterval (c : Changes) : CardInterval :=
  CardInterval.ofBounds (min c.initialBytes c.finalBytes) c.finalBytes c.peak

theorem stateGrowthStats_peak_ge (c : Changes) (prov : StatProvenance := {}) :
    c.initialBytes ≤ (stateGrowthStats c prov).peakBytes ∧
    c.finalBytes ≤ (stateGrowthStats c prov).peakBytes := by
  simp [stateGrowthStats, Changes.peak]

theorem stateGrowthStats_zero_duration {c : Changes} (hd : c.duration = 0)
    (prov : StatProvenance := {}) :
    (stateGrowthStats c prov).growthRate = none := by
  simp [stateGrowthStats, Changes.growth, hd]

theorem stateGrowthStats_nonneg_iff {c : Changes} {g : ℚ}
    (prov : StatProvenance := {})
    (hg : (stateGrowthStats c prov).growthRate = some g) :
    0 ≤ g ↔ c.initialBytes ≤ c.finalBytes := by
  simp only [stateGrowthStats, Changes.growth] at hg
  split at hg
  · cases hg
  · rename_i hne
    injection hg with hg'
    rw [← hg']
    have hden_pos : (0 : ℚ) < c.duration := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [le_div_iff₀ hden_pos, zero_mul]
    exact by
      constructor
      · intro hnum
        have : (c.initialBytes : ℚ) ≤ c.finalBytes := sub_nonneg.mp hnum
        exact Nat.cast_le.mp this
      · intro hle
        exact sub_nonneg.mpr (Nat.cast_le.mpr hle)

theorem stateGrowthStats_zero_of_unchanged {c : Changes} (hd : 0 < c.duration)
    (heq : c.finalBytes = c.initialBytes) (prov : StatProvenance := {}) :
    (stateGrowthStats c prov).growthRate = some 0 := by
  have hne : c.duration ≠ 0 := Nat.ne_of_gt hd
  simp [stateGrowthStats, Changes.growth, hne, heq]

theorem stateBytesInterval_wf (c : Changes) : (stateBytesInterval c).WF :=
  CardInterval.ofBounds_wf _ _ _

theorem stateBytesInterval_contains_endpoints (c : Changes) :
    (stateBytesInterval c).Contains c.initialBytes ∧
    (stateBytesInterval c).Contains c.finalBytes := by
  refine ⟨CardInterval.ofBounds_contains ?_ ?_, CardInterval.ofBounds_contains ?_ ?_⟩ <;>
    simp [Changes.peak]

/-! ## #36 Retraction Frequencies -/

/-- Retraction frequency statistics over emitted positive and negative change records. -/
structure RetractionStats where
  positive : Nat
  negative : Nat
  emitted : Nat
  retractionRatio : Option ℚ
  appendOnly : Bool
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #36 retraction frequency from a `Changes` window. -/
def retractionStats (c : Changes) (provenance : StatProvenance := {}) : RetractionStats :=
  { positive := c.positive
    negative := c.negative
    emitted := c.emitted
    retractionRatio := c.retractions
    appendOnly := c.negative == 0
    provenance := provenance }

/-- Compute #36 retraction frequency directly from a signed `StatDelta`. -/
def retractionStatsOfDelta (d : StatDelta) (provenance : StatProvenance := {}) :
    RetractionStats :=
  retractionStats (changesOfDeltas 1 [] d) provenance

theorem retractionStats_bounds {c : Changes} {q : ℚ} (prov : StatProvenance := {})
    (h : (retractionStats c prov).retractionRatio = some q) : 0 ≤ q ∧ q ≤ 1 := by
  have hle : c.negative ≤ c.emitted := by simp [Changes.emitted]
  exact ratio?_bounds hle h

theorem retractionStats_zero_of_appendOnly {c : Changes}
    (hn : c.negative = 0) (hp : 0 < c.positive) (prov : StatProvenance := {}) :
    (retractionStats c prov).retractionRatio = some 0 := by
  simp only [retractionStats, Changes.retractions, Changes.emitted, hn]
  exact ratio?_zero_num (by omega)

theorem retractionStats_one_of_pureRetraction {c : Changes}
    (hp : c.positive = 0) (hn : 0 < c.negative) (prov : StatProvenance := {}) :
    (retractionStats c prov).retractionRatio = some 1 := by
  simp only [retractionStats, Changes.retractions, Changes.emitted, hp, Nat.zero_add]
  exact ratio?_self hn

theorem retractionStatsOfDelta_ofTable_appendOnly (t : Table) (prov : StatProvenance := {}) :
    (retractionStatsOfDelta (StatDelta.ofTable t) prov).negative = 0 ∧
    (retractionStatsOfDelta (StatDelta.ofTable t) prov).appendOnly = true := by
  simp [retractionStatsOfDelta, retractionStats, changesOfDeltas, deltaNegativeCount_ofTable]

theorem retractionStatsOfDelta_retractTable_pure (t : Table) (prov : StatProvenance := {}) :
    (retractionStatsOfDelta (StatDelta.retractTable t) prov).positive = 0 ∧
    (retractionStatsOfDelta (StatDelta.retractTable t) prov).negative = t.length := by
  simp [retractionStatsOfDelta, retractionStats, changesOfDeltas,
    deltaPositiveCount_retractTable, deltaNegativeCount_retractTable]

/-! ## #37 Event-Time Lateness Distributions -/

/-- Event-time lateness distribution summary derived from `TimedKey` arrivals. -/
structure LatenessSummary where
  eventCount : Nat
  histogram : List (Nat × Nat)
  maxLateness : Nat
  totalLateness : Nat
  lateCount : Nat
  meanLateness : Option ℚ
  lateFraction : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #37 event-time lateness distribution summary reusing `Changes.lateness`. -/
def latenessSummary (events : List TimedKey) (provenance : StatProvenance := {}) :
    LatenessSummary :=
  let lags := events.map fun e => e.arrival - e.event
  let total := lags.sum
  let maxLag := lags.foldl max 0
  let late := (lags.filter (0 < ·)).length
  { eventCount := events.length
    histogram := lateness events
    maxLateness := maxLag
    totalLateness := total
    lateCount := late
    meanLateness := ratio? total events.length
    lateFraction := ratio? late events.length
    provenance := provenance }

/-- Fraction of events arriving within `watermarkLag` of their event time. -/
def watermarkCoverage (events : List TimedKey) (watermarkLag : Nat) : Option ℚ :=
  let covered := (events.filter fun e => decide (e.arrival - e.event ≤ watermarkLag)).length
  ratio? covered events.length

private theorem foldl_max_ge_init (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left acc x) (ih (max acc x))

private theorem le_foldl_max_of_mem {xs : List Nat} {x acc : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (Nat.le_max_right acc x) (foldl_max_ge_init rest (max acc x))
    · exact ih hmem

private theorem sum_le_length_mul_bound (xs : List Nat) (b : Nat)
    (hb : ∀ x ∈ xs, x ≤ b) : xs.sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : x ≤ b := hb x (List.mem_cons_self ..)
    have hrest : rest.sum ≤ rest.length * b :=
      ih fun y hy => hb y (List.mem_cons_of_mem _ hy)
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem lateness_freqSum_eq_length (events : List TimedKey) :
    freqSum (lateness events) = events.length := by
  unfold lateness
  rw [freqSum_buildFreqTable, List.length_map]

theorem latenessSummary_mean_bounds (events : List TimedKey) {m : ℚ}
    (prov : StatProvenance := {})
    (h : (latenessSummary events prov).meanLateness = some m) :
    0 ≤ m ∧ m ≤ (latenessSummary events prov).maxLateness := by
  refine ⟨ratio?_nonneg h, ?_⟩
  simp only [latenessSummary, ratio?] at h ⊢
  split at h
  · cases h
  · rename_i hne
    injection h with hm
    rw [← hm]
    set lags := events.map fun e => e.arrival - e.event
    have hsum : lags.sum ≤ lags.length * lags.foldl max 0 :=
      sum_le_length_mul_bound lags (lags.foldl max 0) fun x hx => le_foldl_max_of_mem hx
    have hlen : lags.length = events.length := List.length_map ..
    rw [hlen] at hsum
    have hdpos : (0 : ℚ) < events.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [div_le_iff₀ hdpos]
    have hq : (lags.sum : ℚ) ≤ ((lags.foldl max 0 : Nat) : ℚ) * (events.length : ℚ) := by
      have hnat : lags.sum ≤ lags.foldl max 0 * events.length := by
        simpa [Nat.mul_comm] using hsum
      have hcast : (lags.sum : ℚ) ≤ ((lags.foldl max 0 * events.length : Nat) : ℚ) :=
        Nat.cast_le.mpr hnat
      rwa [Nat.cast_mul] at hcast
    exact hq

theorem latenessSummary_lateFraction_bounds (events : List TimedKey) {f : ℚ}
    (prov : StatProvenance := {})
    (h : (latenessSummary events prov).lateFraction = some f) : 0 ≤ f ∧ f ≤ 1 := by
  have hle : ((events.map fun e => e.arrival - e.event).filter (0 < ·)).length ≤ events.length := by
    calc
      ((events.map fun e => e.arrival - e.event).filter (0 < ·)).length
          ≤ (events.map fun e => e.arrival - e.event).length := List.length_filter_le _ _
      _ = events.length := List.length_map ..
  exact ratio?_bounds hle h

theorem watermarkCoverage_bounds (events : List TimedKey) (lag : Nat) {q : ℚ}
    (h : watermarkCoverage events lag = some q) : 0 ≤ q ∧ q ≤ 1 :=
  ratio?_bounds (List.length_filter_le _ _) h

theorem watermarkCoverage_at_maxLateness {events : List TimedKey} (hne : events ≠ []) :
    watermarkCoverage events (latenessSummary events).maxLateness = some 1 := by
  unfold watermarkCoverage latenessSummary
  dsimp only
  have hall :
      events.filter (fun e => decide (e.arrival - e.event ≤
        (events.map fun e => e.arrival - e.event).foldl max 0)) = events := by
    apply List.filter_eq_self.mpr
    intro e he
    simp only [decide_eq_true_eq]
    exact le_foldl_max_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  rw [hall]
  have hpos : 0 < events.length := List.length_pos_iff.mpr hne
  exact ratio?_self hpos

theorem watermarkCoverage_mono (events : List TimedKey) {lag₁ lag₂ : Nat} (hle : lag₁ ≤ lag₂)
    {q₁ q₂ : ℚ}
    (h₁ : watermarkCoverage events lag₁ = some q₁)
    (h₂ : watermarkCoverage events lag₂ = some q₂) : q₁ ≤ q₂ := by
  have hcount :
      (events.filter fun e => decide (e.arrival - e.event ≤ lag₁)).length ≤
      (events.filter fun e => decide (e.arrival - e.event ≤ lag₂)).length := by
    clear h₁ h₂
    induction events with
    | nil => exact le_rfl
    | cons e es ih =>
      simp only [List.filter_cons]
      by_cases h1 : e.arrival - e.event ≤ lag₁
      · have h2 : e.arrival - e.event ≤ lag₂ := le_trans h1 hle
        simp only [h1, h2, decide_true, ↓reduceIte, List.length_cons]
        exact Nat.add_le_add_right ih 1
      · by_cases h2 : e.arrival - e.event ≤ lag₂
        · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.le_succ_of_le ih
        · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih
  exact ratio?_mono hcount h₁ h₂

/-! ## #38 Key Lifetime Distributions -/

/-- Key lifetime distribution summary across distinct keys in `TimedKey` events. -/
structure LifetimeSummary where
  distinctKeys : Nat
  histogram : List (Nat × Nat)
  maxLifetime : Nat
  totalLifetime : Nat
  meanLifetime : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #38 key lifetime distribution summary reusing `Changes.lifetimes`. -/
def lifetimeSummary (events : List TimedKey) (provenance : StatProvenance := {}) :
    LifetimeSummary :=
  let spans := (events.map (·.key)).eraseDups.map fun k =>
    let times := (events.filter (·.key == k)).map (·.event)
    times.foldl max 0 - times.foldl min (times.headD 0)
  let total := spans.sum
  let maxSpan := spans.foldl max 0
  { distinctKeys := spans.length
    histogram := lifetimes events
    maxLifetime := maxSpan
    totalLifetime := total
    meanLifetime := ratio? total spans.length
    provenance := provenance }

theorem lifetimes_freqSum_eq_distinctKeys (events : List TimedKey) :
    freqSum (lifetimes events) = (events.map (·.key)).eraseDups.length := by
  unfold lifetimes
  rw [freqSum_buildFreqTable, List.length_map]

private theorem length_eraseDups_le {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  have hloop : ∀ (l acc : List α), (List.eraseDups.loop l acc).length ≤ l.length + acc.length := by
    intro l
    induction l with
    | nil => intro acc; simp [List.eraseDups.loop]
    | cons a rest ih =>
      intro acc
      unfold List.eraseDups.loop
      split
      · have := ih acc; simp only [List.length_cons]; omega
      · have := ih (a :: acc); simp only [List.length_cons] at this ⊢; omega
  simpa [List.eraseDups] using hloop xs []

theorem lifetimeSummary_distinctKeys_le_events (events : List TimedKey)
    (prov : StatProvenance := {}) :
    (lifetimeSummary events prov).distinctKeys ≤ events.length := by
  simp only [lifetimeSummary, List.length_map]
  calc
    (events.map (·.key)).eraseDups.length ≤ (events.map (·.key)).length :=
      length_eraseDups_le _
    _ = events.length := List.length_map ..

theorem lifetimeSummary_mean_bounds (events : List TimedKey) {m : ℚ}
    (prov : StatProvenance := {})
    (h : (lifetimeSummary events prov).meanLifetime = some m) :
    0 ≤ m ∧ m ≤ (lifetimeSummary events prov).maxLifetime := by
  refine ⟨ratio?_nonneg h, ?_⟩
  simp only [lifetimeSummary, ratio?] at h ⊢
  split at h
  · cases h
  · rename_i hne
    injection h with hm
    rw [← hm]
    set spans := (events.map (·.key)).eraseDups.map fun k =>
      let times := (events.filter (·.key == k)).map (·.event)
      times.foldl max 0 - times.foldl min (times.headD 0)
    have hsum : spans.sum ≤ spans.length * spans.foldl max 0 :=
      sum_le_length_mul_bound spans (spans.foldl max 0) fun x hx => le_foldl_max_of_mem hx
    have hdpos : (0 : ℚ) < spans.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [div_le_iff₀ hdpos]
    have hq : (spans.sum : ℚ) ≤ ((spans.foldl max 0 : Nat) : ℚ) * (spans.length : ℚ) := by
      have hnat : spans.sum ≤ spans.foldl max 0 * spans.length := by
        simpa [Nat.mul_comm] using hsum
      have hcast : (spans.sum : ℚ) ≤ ((spans.foldl max 0 * spans.length : Nat) : ℚ) :=
        Nat.cast_le.mpr hnat
      rwa [Nat.cast_mul] at hcast
    exact hq

theorem lifetimeSummary_singleton_zero (e : TimedKey) (prov : StatProvenance := {}) :
    (lifetimeSummary [e] prov).maxLifetime = 0 ∧
    (lifetimeSummary [e] prov).meanLifetime = some 0 := by
  simp [lifetimeSummary, ratio?, List.eraseDups, List.eraseDups.loop]

/-! ## #39 Temporal Correlation -/

/-- Lag-1 temporal autocorrelation statistics for a bucketed time series. -/
structure TemporalCorrelationStats where
  bucketCount : Nat
  lagPairs : Nat
  lag1Correlation : Option ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Lag-`k` signed squared Pearson autocorrelation of a bucketed series. -/
def lagCorrelation (series : List Int) (lag : Nat) : Option ℚ :=
  correlation (series.zip (series.drop lag))

/-- Compute #39 temporal correlation summary reusing `Changes.temporal`. -/
def temporalCorrelationStats (c : Changes) (provenance : StatProvenance := {}) :
    TemporalCorrelationStats :=
  { bucketCount := c.buckets.length
    lagPairs := (c.buckets.zip c.buckets.tail).length
    lag1Correlation := c.temporal
    provenance := provenance }

theorem lagCorrelation_one_eq_temporal (c : Changes) :
    lagCorrelation c.buckets 1 = c.temporal := by
  unfold lagCorrelation Changes.temporal
  cases c.buckets <;> simp

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    exact this ▸ Int.mul_nonneg hneg hneg

private theorem sum_quad_nonneg (ps : List (Int × Int)) (u v : Int) :
    0 ≤ (ps.map fun p => (u * p.2 - v * p.1) * (u * p.2 - v * p.1)).sum := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (int_sq_nonneg _) ih

private theorem int_sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  rw [Int.two_mul, Int.add_mul]
  omega

private theorem sum_quad_expand (ps : List (Int × Int)) (u v : Int) :
    (ps.map fun p => (u * p.2 - v * p.1) * (u * p.2 - v * p.1)).sum =
      u * u * (ps.map fun p => p.2 * p.2).sum -
      2 * u * v * (ps.map fun p => p.1 * p.2).sum +
      v * v * (ps.map fun p => p.1 * p.1).sum := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, int_sq_sub_expand] at ih ⊢
    have h1 : (u * p.2) * (u * p.2) = u * u * (p.2 * p.2) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h2 : 2 * (u * p.2) * (v * p.1) = 2 * u * v * (p.1 * p.2) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h3 : (v * p.1) * (v * p.1) = v * v * (p.1 * p.1) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [ih, h1, h2, h3, Int.mul_add (u * u), Int.mul_add (2 * u * v), Int.mul_add (v * v)]
    set a := u * u * (p.2 * p.2)
    set b := u * u * (rest.map fun q => q.2 * q.2).sum
    set c := 2 * u * v * (p.1 * p.2)
    set d := 2 * u * v * (rest.map fun q => q.1 * q.2).sum
    set e := v * v * (p.1 * p.1)
    set f := v * v * (rest.map fun q => q.1 * q.1).sum
    have hrearr : (a - c + e) + (b - d + f) = (a + b) - (c + d) + (e + f) := by omega
    exact hrearr

private theorem sum_sq_nonneg (ps : List (Int × Int)) :
    0 ≤ (ps.map fun p => p.1 * p.1).sum := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (int_sq_nonneg _) ih

private theorem sum_xy_zero_of_sum_xx_zero (ps : List (Int × Int))
    (h : (ps.map fun p => p.1 * p.1).sum = 0) :
    (ps.map fun p => p.1 * p.2).sum = 0 := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have h1 : 0 ≤ p.1 * p.1 := int_sq_nonneg p.1
    have h2 : 0 ≤ (rest.map fun q => q.1 * q.1).sum := sum_sq_nonneg rest
    have hp : p.1 * p.1 = 0 := by omega
    have hrest : (rest.map fun q => q.1 * q.1).sum = 0 := by omega
    have hp1 : p.1 = 0 := (Int.mul_eq_zero.mp hp).elim id id
    simp [hp1, ih hrest]

private theorem cauchy_schwarz_int (ps : List (Int × Int)) :
    (ps.map fun p => p.1 * p.2).sum * (ps.map fun p => p.1 * p.2).sum ≤
      (ps.map fun p => p.1 * p.1).sum * (ps.map fun p => p.2 * p.2).sum := by
  set sxx := (ps.map fun p => p.1 * p.1).sum
  set syy := (ps.map fun p => p.2 * p.2).sum
  set sxy := (ps.map fun p => p.1 * p.2).sum
  have hxx_nn : 0 ≤ sxx := sum_sq_nonneg ps
  by_cases h0 : sxx = 0
  · have hxy0 : sxy = 0 := sum_xy_zero_of_sum_xx_zero ps h0
    simp [h0, hxy0]
  · have hxx_pos : 0 < sxx := lt_of_le_of_ne hxx_nn (Ne.symm h0)
    have hq := sum_quad_nonneg ps sxx sxy
    rw [sum_quad_expand] at hq
    have hfact : sxx * (sxx * syy - sxy * sxy) =
        sxx * sxx * syy - 2 * sxx * sxy * sxy + sxy * sxy * sxx := by
      rw [Int.mul_sub, Int.mul_assoc]
      have h1 : sxx * (sxy * sxy) = sxy * sxy * sxx := Int.mul_comm _ _
      have h2 : 2 * sxx * sxy * sxy = 2 * (sxy * sxy * sxx) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2]
      omega
    have hprod : 0 ≤ sxx * (sxx * syy - sxy * sxy) := hfact ▸ hq
    have hdiff : 0 ≤ sxx * syy - sxy * sxy := by
      by_contra hneg
      have : sxx * (sxx * syy - sxy * sxy) < 0 :=
        Int.mul_neg_of_pos_of_neg hxx_pos (by omega)
      omega
    omega

private theorem centered_sum_xx (ps : List (Int × Int)) (n x : Int) :
    (ps.map fun p => (n * p.1 - x) * (n * p.1 - x)).sum =
      n * n * (ps.map fun p => p.1 * p.1).sum -
      2 * n * x * (ps.map Prod.fst).sum +
      (ps.length : Int) * x * x := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      int_sq_sub_expand] at ih ⊢
    have h1 : (n * p.1) * (n * p.1) = n * n * (p.1 * p.1) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h2 : 2 * (n * p.1) * x = 2 * n * x * p.1 := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [ih, h1, h2, Int.mul_add, Int.mul_add, Int.add_mul, Int.one_mul]
    rw [Int.add_mul]
    set a := n * n * (p.1 * p.1)
    set b := n * n * (rest.map fun q => q.1 * q.1).sum
    set c := 2 * n * x * p.1
    set d := 2 * n * x * (rest.map Prod.fst).sum
    set e := (rest.length : Int) * x * x
    set f := x * x
    have : a - c + f + (b - d + e) = (a + b) - (c + d) + (e + f) := by omega
    exact this

private theorem centered_sum_yy (ps : List (Int × Int)) (n y : Int) :
    (ps.map fun p => (n * p.2 - y) * (n * p.2 - y)).sum =
      n * n * (ps.map fun p => p.2 * p.2).sum -
      2 * n * y * (ps.map Prod.snd).sum +
      (ps.length : Int) * y * y := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      int_sq_sub_expand] at ih ⊢
    have h1 : (n * p.2) * (n * p.2) = n * n * (p.2 * p.2) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h2 : 2 * (n * p.2) * y = 2 * n * y * p.2 := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [ih, h1, h2, Int.mul_add, Int.mul_add, Int.add_mul, Int.one_mul]
    rw [Int.add_mul]
    set a := n * n * (p.2 * p.2)
    set b := n * n * (rest.map fun q => q.2 * q.2).sum
    set c := 2 * n * y * p.2
    set d := 2 * n * y * (rest.map Prod.snd).sum
    set e := (rest.length : Int) * y * y
    set f := y * y
    have : a - c + f + (b - d + e) = (a + b) - (c + d) + (e + f) := by omega
    exact this

private theorem centered_sum_xy (ps : List (Int × Int)) (n x y : Int) :
    (ps.map fun p => (n * p.1 - x) * (n * p.2 - y)).sum =
      n * n * (ps.map fun p => p.1 * p.2).sum -
      n * y * (ps.map Prod.fst).sum -
      n * x * (ps.map Prod.snd).sum +
      (ps.length : Int) * x * y := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (n * p.1) * (n * p.2) = n * n * (p.1 * p.2) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    have h2 : (n * p.1) * y = n * y * p.1 := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h3 : x * (n * p.2) = n * x * p.2 := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [h1, h2, h3, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul]
    omega

/-- Soundness of `Changes.correlation`: signed squared Pearson correlation always lies in `[-1, 1]`. -/
theorem correlation_bounds (pairs : List (Int × Int)) {q : ℚ}
    (h : correlation pairs = some q) : -1 ≤ q ∧ q ≤ 1 := by
  unfold correlation at h
  dsimp only [bind, Option.bind, guard, pure] at h
  set n : Int := (pairs.length : Int)
  set x := (pairs.map Prod.fst).sum
  set y := (pairs.map Prod.snd).sum
  set xy := n * (pairs.map fun p => p.1 * p.2).sum - x * y
  set xx := n * (pairs.map fun p => p.1 * p.1).sum - x * x
  set yy := n * (pairs.map fun p => p.2 * p.2).sum - y * y
  by_cases hpos : xx * yy > 0
  · rw [if_pos hpos] at h
    injection h with hq
    rw [← hq]
    have hn_ne : n ≠ 0 := by
      intro hn0
      have hlen : pairs.length = 0 := by omega
      have hnil : pairs = [] := List.eq_nil_of_length_eq_zero hlen
      have hxx0 : xx = 0 := by simp [xx, x, hnil]
      simp [hxx0] at hpos
    have hcs := cauchy_schwarz_int (pairs.map fun p => (n * p.1 - x, n * p.2 - y))
    simp only [List.map_map, Function.comp_def] at hcs
    rw [centered_sum_xy, centered_sum_xx, centered_sum_yy] at hcs
    have hxy_eq :
        n * n * (pairs.map fun p => p.1 * p.2).sum - n * y * x - n * x * y + n * x * y =
        n * xy := by
      dsimp only [xy]
      rw [Int.mul_sub]
      have h1 : n * (n * (pairs.map fun p => p.1 * p.2).sum) =
          n * n * (pairs.map fun p => p.1 * p.2).sum := by rw [Int.mul_assoc]
      have h2 : n * (x * y) = n * y * x := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2]; omega
    have hxx_eq :
        n * n * (pairs.map fun p => p.1 * p.1).sum - 2 * n * x * x + n * x * x =
        n * xx := by
      dsimp only [xx]
      rw [Int.mul_sub]
      have h1 : n * (n * (pairs.map fun p => p.1 * p.1).sum) =
          n * n * (pairs.map fun p => p.1 * p.1).sum := by rw [Int.mul_assoc]
      have h2 : 2 * n * x * x = 2 * (n * (x * x)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h3 : n * x * x = n * (x * x) := by rw [Int.mul_assoc]
      rw [h1, h2, h3]; omega
    have hyy_eq :
        n * n * (pairs.map fun p => p.2 * p.2).sum - 2 * n * y * y + n * y * y =
        n * yy := by
      dsimp only [yy]
      rw [Int.mul_sub]
      have h1 : n * (n * (pairs.map fun p => p.2 * p.2).sum) =
          n * n * (pairs.map fun p => p.2 * p.2).sum := by rw [Int.mul_assoc]
      have h2 : 2 * n * y * y = 2 * (n * (y * y)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have h3 : n * y * y = n * (y * y) := by rw [Int.mul_assoc]
      rw [h1, h2, h3]; omega
    have hcs' : (n * xy) * (n * xy) ≤ (n * xx) * (n * yy) := by
      have hx_def : (pairs.map Prod.fst).sum = x := rfl
      have hy_def : (pairs.map Prod.snd).sum = y := rfl
      have hn_def : (pairs.length : Int) = n := rfl
      rw [hx_def, hy_def, hn_def, hxy_eq, hxx_eq, hyy_eq] at hcs
      exact hcs
    have hn_pos : 0 < n := by
      have : 0 ≤ n := Int.natCast_nonneg _
      omega
    have hn2_pos : 0 < n * n := Int.mul_pos hn_pos hn_pos
    have hcs_fact : n * n * (xy * xy) ≤ n * n * (xx * yy) := by
      have hl : (n * xy) * (n * xy) = n * n * (xy * xy) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      have hr : (n * xx) * (n * yy) = n * n * (xx * yy) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rwa [hl, hr] at hcs'
    have hsq : xy * xy ≤ xx * yy := Int.le_of_mul_le_mul_left hcs_fact hn2_pos
    have int_cast_le_q : ∀ {a b : Int}, a ≤ b → (a : ℚ) ≤ (b : ℚ) := by
      intro a b hab
      have hsub : 0 ≤ b - a := Int.sub_nonneg_of_le hab
      have hnat : ((b - a).toNat : Int) = b - a := Int.toNat_of_nonneg hsub
      have hq : (0 : ℚ) ≤ (((b - a).toNat : Nat) : ℚ) := Nat.cast_nonneg _
      have heq : (((b - a).toNat : Nat) : ℚ) = (b : ℚ) - (a : ℚ) := by
        calc (((b - a).toNat : Nat) : ℚ)
            = (((b - a).toNat : Int) : ℚ) := by rw [Int.cast_natCast]
          _ = ((b - a : Int) : ℚ) := congrArg (fun z : Int => (z : ℚ)) hnat
          _ = (b : ℚ) - (a : ℚ) := Int.cast_sub b a
      exact sub_nonneg.mp (heq ▸ hq)
    have hden_pos : (0 : ℚ) < ((xx * yy : Int) : ℚ) := by
      have hpos' : (1 : Int) ≤ xx * yy := Int.le_of_lt_add_one (by omega)
      have h1 : ((1 : Int) : ℚ) ≤ ((xx * yy : Int) : ℚ) := int_cast_le_q hpos'
      exact lt_of_lt_of_le (by decide) h1
    have habs_int : -(xx * yy) ≤ xy * (xy.natAbs : Int) ∧ xy * (xy.natAbs : Int) ≤ xx * yy := by
      by_cases hxy : 0 ≤ xy
      · have hna : (xy.natAbs : Int) = xy := Int.natAbs_of_nonneg hxy
        rw [hna]
        exact ⟨by have : 0 ≤ xy * xy := int_sq_nonneg xy; omega, hsq⟩
      · have hna : (xy.natAbs : Int) = -xy := by omega
        rw [hna, Int.mul_neg]
        exact ⟨by omega, by have : 0 ≤ xy * xy := int_sq_nonneg xy; omega⟩
    have habs_q : -((xx * yy : Int) : ℚ) ≤ (xy : ℚ) * (xy.natAbs : ℚ) ∧
        (xy : ℚ) * (xy.natAbs : ℚ) ≤ ((xx * yy : Int) : ℚ) := by
      constructor
      · have h2 := int_cast_le_q habs_int.1
        rwa [Int.cast_neg, Int.cast_mul xy] at h2
      · have h2 := int_cast_le_q habs_int.2
        rwa [Int.cast_mul xy] at h2
    constructor
    · rw [le_div_iff₀ hden_pos]
      have hcast : (((xy.natAbs : Int) : ℚ)) = ((xy.natAbs : Nat) : ℚ) := rfl
      have h1 := habs_q.1
      simpa using h1
    · rw [div_le_iff₀ hden_pos]
      have h1 := habs_q.2
      simpa using h1
  · simp [hpos] at h

theorem temporalCorrelationStats_bounds (c : Changes) {q : ℚ} (prov : StatProvenance := {})
    (h : (temporalCorrelationStats c prov).lag1Correlation = some q) : -1 ≤ q ∧ q ≤ 1 :=
  correlation_bounds _ h

theorem temporalCorrelationStats_short_none {c : Changes} (hlen : c.buckets.length ≤ 1)
    (prov : StatProvenance := {}) :
    (temporalCorrelationStats c prov).lag1Correlation = none := by
  unfold temporalCorrelationStats Changes.temporal correlation
  cases hb : c.buckets with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rs => simp [hb] at hlen

/-! ## #40 Incremental Maintenance Selectivity -/

/-- Incremental maintenance selectivity and bounded maintenance work summary. -/
structure MaintenanceSelectivityStats where
  consumed : Nat
  affected : Option Nat
  emitted : Nat
  maintenanceWork : Nat
  selectivity : Option ℚ
  workBound : CardInterval
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Compute #40 incremental maintenance selectivity and certified work interval. -/
def maintenanceSelectivityStats (c : Changes) (provenance : StatProvenance := {}) :
    MaintenanceSelectivityStats :=
  let hi := match c.affected with
    | some n => max n c.consumed + c.emitted
    | none => c.consumed + c.emitted
  { consumed := c.consumed
    affected := c.affected
    emitted := c.emitted
    maintenanceWork := c.maintenance
    selectivity := c.selectivity
    workBound := CardInterval.ofBounds c.emitted c.maintenance hi
    provenance := provenance }

theorem selectivity_bounds {c : Changes} {s : ℚ} (h : c.selectivity = some s) :
    0 ≤ s ∧ s ≤ 1 := by
  unfold Changes.selectivity at h
  cases ha : c.affected with
  | none => simp [ha] at h
  | some n =>
    simp only [ha, Option.bind_some] at h
    have hsplit : (if n ≤ c.consumed then ratio? n c.consumed else none) = some s := h
    by_cases hle : n ≤ c.consumed
    · rw [if_pos hle] at hsplit; exact ratio?_bounds hle hsplit
    · rw [if_neg hle] at hsplit; cases hsplit

theorem selectivity_none_of_none_affected {c : Changes} (ha : c.affected = none) :
    c.selectivity = none := by
  simp [Changes.selectivity, ha]

theorem selectivity_none_of_gt_consumed {c : Changes} {n : Nat}
    (ha : c.affected = some n) (hgt : c.consumed < n) :
    c.selectivity = none := by
  have hnot : ¬ (n ≤ c.consumed) := by omega
  simp [Changes.selectivity, ha, hnot]

theorem maintenance_ge_emitted (c : Changes) : c.emitted ≤ c.maintenance := by
  simp [Changes.maintenance]

theorem maintenance_le_consumed_add_emitted {c : Changes}
    (h : ∀ n, c.affected = some n → n ≤ c.consumed) :
    c.maintenance ≤ c.consumed + c.emitted := by
  unfold Changes.maintenance
  cases ha : c.affected with
  | none => simp
  | some n =>
    have hle := h n ha
    simp only [Option.getD_some]
    omega

theorem maintenanceSelectivityStats_workBound_sound (c : Changes) (prov : StatProvenance := {}) :
    (maintenanceSelectivityStats c prov).workBound.WF ∧
    (maintenanceSelectivityStats c prov).workBound.Contains c.maintenance := by
  refine ⟨CardInterval.ofBounds_wf _ _ _, ?_⟩
  apply CardInterval.ofBounds_contains (maintenance_ge_emitted c)
  unfold Changes.maintenance
  cases c.affected with
  | none => simp
  | some n =>
    simp only [Option.getD_some]
    have hle : n ≤ max n c.consumed := Nat.le_max_left _ _
    omega

/-! ## Unified Streaming Statistics Profile (#31–#40) -/

/-- Complete bundle of versioned and streaming statistics #31–#40 for an operator window. -/
structure StreamingProfile where
  operatorName : String
  rates : MutationRates
  amplification : OperatorAmplification
  snapshotOverlap : Option SnapshotOverlapStats := none
  fragmentStability : Option FragmentStability := none
  stateGrowth : StateGrowthStats
  retractions : RetractionStats
  lateness : LatenessSummary
  lifetimes : LifetimeSummary
  temporalCorrelation : TemporalCorrelationStats
  maintenanceSelectivity : MaintenanceSelectivityStats
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect the full streaming statistics profile #31–#40 from a `Changes` window,
optionally including before/after snapshots (#33) and fragment inventories (#34). -/
def collectStreamingProfile {α : Type} [DecidableEq α]
    (operatorName : String) (c : Changes)
    (snapshots : Option (List α × List α) := none)
    (fragments : Option (List (String × Nat) × List (String × Nat)) := none)
    (provenance : StatProvenance := {}) : StreamingProfile :=
  { operatorName := operatorName
    rates := mutationRates c provenance
    amplification := operatorAmplification operatorName c provenance
    snapshotOverlap := snapshots.map fun p => snapshotOverlapStats p.1 p.2 provenance
    fragmentStability := fragments.map fun p => fragmentStability p.1 p.2 provenance
    stateGrowth := stateGrowthStats c provenance
    retractions := retractionStats c provenance
    lateness := latenessSummary c.events provenance
    lifetimes := lifetimeSummary c.events provenance
    temporalCorrelation := temporalCorrelationStats c provenance
    maintenanceSelectivity := maintenanceSelectivityStats c provenance
    provenance := provenance }

end SummonDB.Statistics
