import SummonDB.Stream.Updates.Snapshot
import SummonDB.Semantics.Sets
import SummonDB.Semantics.Observation

namespace SummonDB.Stream

/-! ## Incremental Distinct / Threshold Maintenance, Deduplication & Signed Cancellation

Implements:
- `Snapshot.distinct` (positive-part threshold `w > 0 → 1 else 0`) and exact `List.Perm`
  agreement with SummonDB's `Table.eraseDups` / `setRows false`.
- `DistinctView`: stateful incremental distinct operator tracking signed multiplicities
  and emitting exact `0 → +k` (`+1`), `+k → 0` (`-1`), `+k₁ → +k₂` (`0`) transitions.
- Threshold elision (`distinct_idempotent`, `distinct_of_isDistinct`).
- Append-only keep-first deduplication (`dedupKeepFirst`) with prefix stability.
- Signed union cancellation (`signedUnion_cancel_equiv`) and no-op update filtering
  (`filterNoopUpdates`).
-/

namespace Delta

/-- Filter out zero-weight entries and coalesce opposite/no-op updates (`stream.noop-update-filter`). -/
def filterNoopUpdates (d : Delta) : Delta :=
  compact d

theorem filterNoopUpdates_equiv (d : Delta) : Equiv (filterNoopUpdates d) d :=
  fun r => weight_compact d r

theorem filterNoopUpdates_canonical (d : Delta) : Canonical (filterNoopUpdates d) :=
  canonical_compact d

/-- Cancelling opposite signed union branches (`stream.signed-union-cancel`):
`(d₁ + d) + (d₂ - d) ≡ d₁ + d₂`. -/
theorem signedUnion_cancel_equiv (d₁ d₂ d : Delta) :
    Equiv ((d₁ ++ d) ++ (d₂ ++ neg d)) (d₁ ++ d₂) := by
  intro r
  simp only [weight_append, weight_neg]
  omega

/-- Threshold indicator for a single integer weight: `1` if strictly positive, `0` otherwise. -/
def thresholdWeight (w : Int) : Int :=
  if 0 < w then 1 else 0

@[simp] theorem thresholdWeight_of_pos {w : Int} (h : 0 < w) : thresholdWeight w = 1 := by
  simp [thresholdWeight, h]

@[simp] theorem thresholdWeight_of_nonpos {w : Int} (h : w ≤ 0) : thresholdWeight w = 0 := by
  have hn : ¬ 0 < w := by omega
  simp [thresholdWeight, hn]

theorem thresholdWeight_idempotent (w : Int) :
    thresholdWeight (thresholdWeight w) = thresholdWeight w := by
  unfold thresholdWeight
  split <;> decide

end Delta

namespace Snapshot

/-- Positive-part threshold (`DISTINCT`): retains each positive-weight entry with weight `1`. -/
def distinct (s : Snapshot) : Snapshot :=
  ⟨(Delta.compact s.entries).filterMap fun c =>
    if 0 < c.weight then some ⟨c.row, 1⟩ else none⟩

/-- A snapshot is already distinct (a set) if every row has multiplicity at most `1`. -/
def IsDistinct (s : Snapshot) : Prop :=
  ∀ r, s.weight r ≤ 1

private theorem map_row_distinct_subset (d : Delta) {r : Row}
    (h : r ∈ (d.filterMap fun c => if 0 < c.weight then some ⟨c.row, 1⟩ else none).map Change.row) :
    r ∈ d.map Change.row := by
  rw [List.mem_map] at h
  rcases h with ⟨e, he, rfl⟩
  rw [List.mem_filterMap] at he
  rcases he with ⟨c, hc, hce⟩
  split at hce
  · injection hce with hEq
    subst hEq
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · cases hce

private theorem canonical_threshold_aux {d : Delta} (hd : Delta.Canonical d) :
    Delta.Canonical (d.filterMap fun c => if 0 < c.weight then some ⟨c.row, 1⟩ else none) := by
  rcases hd with ⟨hnodup, hnz⟩
  induction d with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hcs := ih hnodup.2 (fun e he => hnz e (List.mem_cons_of_mem c he))
    simp only [List.filterMap_cons]
    by_cases hpos : 0 < c.weight
    · simp only [hpos, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => hnodup.1 (map_row_distinct_subset cs hm), hcs.1⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · simp
        · exact hcs.2 e he'
    · simp only [hpos, ↓reduceIte]
      exact hcs

private theorem weight_threshold_aux {d : Delta} (hd : Delta.Canonical d) (r : Row) :
    Delta.weight (d.filterMap fun c => if 0 < c.weight then some ⟨c.row, 1⟩ else none) r =
      Delta.thresholdWeight (Delta.weight d r) := by
  rcases hd with ⟨hnodup, hnz⟩
  induction d with
  | nil => simp [Delta.thresholdWeight]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hcs := ih hnodup.2 (fun e he => hnz e (List.mem_cons_of_mem c he))
    simp only [List.filterMap_cons, Delta.weight_cons]
    by_cases hcr : c.row = r
    · subst hcr
      have hzero : Delta.weight cs c.row = 0 := Delta.weight_eq_zero_of_not_mem hnodup.1
      rw [hzero, Int.add_zero]
      have htail : Delta.weight
          (cs.filterMap fun c => if 0 < c.weight then some ⟨c.row, 1⟩ else none) c.row = 0 := by
        rw [hcs, hzero]; rfl
      by_cases hpos : 0 < c.weight
      · simp [hpos, htail, Delta.thresholdWeight]
      · simp [hpos, htail, Delta.thresholdWeight]
    · by_cases hpos : 0 < c.weight
      · simp [hpos, hcr, hcs]
      · simp [hpos, hcr, hcs]

/-- Pointwise weight of `Snapshot.distinct` is `1` when `s.weight r > 0` and `0` otherwise. -/
@[simp] theorem weight_distinct (s : Snapshot) (r : Row) :
    s.distinct.weight r = Delta.thresholdWeight (s.weight r) := by
  unfold distinct weight
  rw [weight_threshold_aux (Delta.canonical_compact s.entries) r, Delta.weight_compact]

/-- `Snapshot.distinct` is always valid (canonical and non-negative weights). -/
theorem valid_distinct (s : Snapshot) : s.distinct.Valid := by
  refine ⟨canonical_threshold_aux (Delta.canonical_compact s.entries), fun r => ?_⟩
  rw [weight_distinct]
  unfold Delta.thresholdWeight
  split <;> omega

/-- `Snapshot.distinct` always satisfies `IsDistinct`. -/
theorem isDistinct_distinct (s : Snapshot) : s.distinct.IsDistinct := by
  intro r
  rw [weight_distinct]
  unfold Delta.thresholdWeight
  split <;> omega

/-- **Threshold Elision (Idempotence)** (`stream.threshold-elision`):
Applying `distinct` twice is equivalent to applying it once. -/
theorem distinct_idempotent (s : Snapshot) : s.distinct.distinct.Equiv s.distinct := by
  intro r
  simp [weight_distinct, Delta.thresholdWeight_idempotent]

/-- **Threshold Elision on Already-Distinct Snapshots**:
If `s` is valid and already distinct (`∀ r, s.weight r ≤ 1`), `distinct` is a no-op. -/
theorem distinct_of_isDistinct {s : Snapshot} (hs : s.Valid) (hd : s.IsDistinct) :
    s.distinct.Equiv s := by
  intro r
  rw [weight_distinct]
  have h0 := hs.2 r
  have h1 := hd r
  unfold Delta.thresholdWeight
  split <;> omega

private theorem count_nodup_one {xs : Table} (hnd : xs.Nodup) {r : Row} (hm : r ∈ xs) :
    xs.count r = 1 := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.count_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hc0 : xs.count r = 0 := List.count_eq_zero.mpr hnd.1
      simp [hc0]
    · have hne : x ≠ r := fun h => hnd.1 (h ▸ hm')
      have hbeq : (x == r) = false := beq_false_of_ne hne
      simp [hbeq, ih hnd.2 hm']

private theorem count_eraseDups_eq (t : Table) (r : Row) :
    (t.eraseDups.count r : Int) = if 0 < t.count r then 1 else 0 := by
  have hnd : t.eraseDups.Nodup := SetEq.nodup_eraseDups t
  have hmem : r ∈ t.eraseDups ↔ r ∈ t := SetEq.mem_eraseDups
  by_cases hm : r ∈ t
  · have hm' : r ∈ t.eraseDups := hmem.mpr hm
    have hc1 : t.eraseDups.count r = 1 := count_nodup_one hnd hm'
    have hcpos : 0 < t.count r := List.count_pos_iff.mpr hm
    simp [hc1, hcpos]
  · have hm' : r ∉ t.eraseDups := fun h => hm (hmem.mp h)
    have hc0 : t.eraseDups.count r = 0 := List.count_eq_zero.mpr hm'
    have hct0 : t.count r = 0 := List.count_eq_zero.mpr hm
    simp [hc0, hct0]

/-- **Batch Table Equivalence for `Snapshot.distinct`**:
Materializing `s.distinct` is bag-equivalent to `s.toTable.eraseDups` (`setRows false`). -/
theorem toTable_distinct_perm {s : Snapshot} (hs : s.Valid) :
    s.distinct.toTable.Perm s.toTable.eraseDups := by
  rw [perm_iff_count_row]
  intro r
  have h1 := count_toTable (valid_distinct s) r
  rw [weight_distinct] at h1
  have h2 := count_eraseDups_eq s.toTable r
  have h3 := count_toTable hs r
  have heq : (s.distinct.toTable.count r : Int) = (s.toTable.eraseDups.count r : Int) := by
    rw [h1, h2]
    unfold Delta.thresholdWeight
    rw [← h3]
    by_cases hpos : 0 < s.toTable.count r
    · have hpos' : (0 : Int) < (s.toTable.count r : Int) := by omega
      simp [hpos, hpos']
    · have hpos' : ¬ ((0 : Int) < (s.toTable.count r : Int)) := by omega
      simp [hpos, hpos']
  exact Int.ofNat_inj.mp heq

/-- Exact incremental delta for `distinct` when snapshot `s` receives delta `d`:
only rows touched by `compact d` can change their threshold indicator. -/
def distinctDelta (s : Snapshot) (d : Delta) : Delta :=
  (Delta.compact d).filterMap fun c =>
    let oldW := s.weight c.row
    let newW := oldW + c.weight
    let diff := Delta.thresholdWeight newW - Delta.thresholdWeight oldW
    if diff == 0 then none else some ⟨c.row, diff⟩

private theorem weight_distinctDelta_aux (s : Snapshot) {d : Delta} (hd : Delta.Canonical d) (r : Row) :
    Delta.weight (d.filterMap fun c =>
      let oldW := s.weight c.row
      let newW := oldW + c.weight
      let diff := Delta.thresholdWeight newW - Delta.thresholdWeight oldW
      if diff == 0 then none else some ⟨c.row, diff⟩) r =
      Delta.thresholdWeight (s.weight r + Delta.weight d r) - Delta.thresholdWeight (s.weight r) := by
  rcases hd with ⟨hnodup, hnz⟩
  induction d with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hcs := ih hnodup.2 (fun e he => hnz e (List.mem_cons_of_mem c he))
    simp only [List.filterMap_cons, Delta.weight_cons]
    by_cases hcr : c.row = r
    · subst hcr
      have hzero : Delta.weight cs c.row = 0 := Delta.weight_eq_zero_of_not_mem hnodup.1
      rw [hzero, Int.add_zero]
      have htail : Delta.weight (cs.filterMap fun c =>
          let oldW := s.weight c.row
          let newW := oldW + c.weight
          let diff := Delta.thresholdWeight newW - Delta.thresholdWeight oldW
          if diff == 0 then none else some ⟨c.row, diff⟩) c.row = 0 := by
        rw [hcs, hzero, Int.add_zero]
        omega
      by_cases hdiff : Delta.thresholdWeight (s.weight c.row + c.weight) -
          Delta.thresholdWeight (s.weight c.row) = 0
      · have hbeq : ((Delta.thresholdWeight (s.weight c.row + c.weight) -
            Delta.thresholdWeight (s.weight c.row)) == 0) = true := beq_iff_eq.mpr hdiff
        simp only [hbeq, ↓reduceIte]
        rw [htail, hdiff]
      · have hbeq : ((Delta.thresholdWeight (s.weight c.row + c.weight) -
            Delta.thresholdWeight (s.weight c.row)) == 0) = false := beq_false_of_ne hdiff
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Delta.weight_cons, htail, Int.add_zero]
    · by_cases hdiff : Delta.thresholdWeight (s.weight c.row + c.weight) -
          Delta.thresholdWeight (s.weight c.row) = 0
      · have hbeq : ((Delta.thresholdWeight (s.weight c.row + c.weight) -
            Delta.thresholdWeight (s.weight c.row)) == 0) = true := beq_iff_eq.mpr hdiff
        simp only [hbeq, ↓reduceIte, hcr, Int.zero_add, hcs]
      · have hbeq : ((Delta.thresholdWeight (s.weight c.row + c.weight) -
            Delta.thresholdWeight (s.weight c.row)) == 0) = false := beq_false_of_ne hdiff
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Delta.weight_cons, hcr, Int.zero_add, hcs]

/-- Pointwise weight law for `distinctDelta`: exact difference of threshold indicators. -/
theorem weight_distinctDelta (s : Snapshot) (d : Delta) (r : Row) :
    Delta.weight (distinctDelta s d) r =
      Delta.thresholdWeight (s.weight r + Delta.weight d r) - Delta.thresholdWeight (s.weight r) := by
  unfold distinctDelta
  rw [weight_distinctDelta_aux s (Delta.canonical_compact d) r, Delta.weight_compact]

/-- **Incremental Distinct Equivalence Law**:
`(s + d).distinct ≡ s.distinct + distinctDelta s d`. -/
theorem distinct_apply_equiv (s : Snapshot) (d : Delta) :
    (s.apply d).distinct.Equiv (s.distinct.apply (distinctDelta s d)) := by
  intro r
  rw [weight_distinct, weight_apply, weight_apply, weight_distinct, weight_distinctDelta]
  omega

/-- `distinctDelta s d` is always applicable to `s.distinct`. -/
theorem applicable_distinctDelta (s : Snapshot) (d : Delta) :
    (distinctDelta s d).Applicable s.distinct := by
  intro r
  have hEq := (distinct_apply_equiv s d r).symm
  rw [weight_apply] at hEq
  rw [hEq]
  exact (valid_distinct (s.apply d)).2 r

/-- **Incremental Distinct Soundness (Bag Equivalence)**:
Applying `distinctDelta s d` to `s.distinct` matches `(s.apply d).toTable.eraseDups`. -/
theorem distinct_incremental_perm {s : Snapshot} {d : Delta} (hd : d.Applicable s) :
    (s.distinct.apply (distinctDelta s d)).toTable.Perm (s.apply d).toTable.eraseDups := by
  have hv1 : (s.distinct.apply (distinctDelta s d)).Valid :=
    apply_valid (applicable_distinctDelta s d)
  have hv2 : (s.apply d).distinct.Valid := valid_distinct (s.apply d)
  have hperm1 : (s.distinct.apply (distinctDelta s d)).toTable.Perm (s.apply d).distinct.toTable :=
    (toTable_perm_iff_equiv hv1 hv2).mpr (fun r => (distinct_apply_equiv s d r).symm)
  exact hperm1.trans (toTable_distinct_perm (apply_valid hd))

end Snapshot

/-! ## Stateful Incremental Distinct View -/

/-- Executable incremental `DISTINCT` operator maintaining input multiplicities and
emitting exact `+1` / `-1` threshold transitions. -/
structure DistinctView where
  input : Snapshot
  output : Snapshot
  deriving Repr, DecidableEq, Hashable

namespace DistinctView

def init (s : Snapshot) : DistinctView :=
  ⟨s, s.distinct⟩

def step (v : DistinctView) (d : Delta) : DistinctView × Delta :=
  let outDelta := Snapshot.distinctDelta v.input d
  (⟨v.input.apply d, v.output.apply outDelta⟩, outDelta)

def stepList (v : DistinctView) : List Delta → DistinctView × Delta
  | [] => (v, [])
  | d :: ds =>
    let (v₁, out₁) := v.step d
    let (v₂, out₂) := v₁.stepList ds
    (v₂, out₁ ++ out₂)

def Invariant (s : Snapshot) (v : DistinctView) : Prop :=
  v.input.Valid ∧ v.output.Valid ∧ v.input.Equiv s ∧ v.output.Equiv s.distinct

theorem init_invariant {s : Snapshot} (hs : s.Valid) : (init s).Invariant s :=
  ⟨hs, Snapshot.valid_distinct s, fun _ => rfl, fun _ => rfl⟩

theorem step_invariant {s : Snapshot} {v : DistinctView} {d : Delta}
    (hd : d.Applicable s) (hinv : v.Invariant s) :
    (v.step d).1.Invariant (s.apply d) := by
  rcases hinv with ⟨hvIn, hvOut, heqIn, heqOut⟩
  have hAppIn : d.Applicable v.input := fun r => by rw [heqIn r]; exact hd r
  have hDeltaEq : Delta.Equiv (Snapshot.distinctDelta v.input d) (Snapshot.distinctDelta s d) := by
    intro r
    rw [Snapshot.weight_distinctDelta, Snapshot.weight_distinctDelta, heqIn r]
  have hAppOut : (Snapshot.distinctDelta v.input d).Applicable v.output := by
    intro r
    rw [heqOut r, hDeltaEq r]
    exact Snapshot.applicable_distinctDelta s d r
  refine ⟨Snapshot.apply_valid hAppIn, Snapshot.apply_valid hAppOut, ?_, ?_⟩
  · intro r; simp [step, heqIn r]
  · intro r
    simp only [step, Snapshot.weight_apply, heqOut r, hDeltaEq r]
    have hEq := (Snapshot.distinct_apply_equiv s d r).symm
    rwa [Snapshot.weight_apply] at hEq

/-- `DistinctView.step` preserves exact bag equivalence with `(s.apply d).toTable.eraseDups`. -/
theorem step_sound {s : Snapshot} {v : DistinctView} {d : Delta}
    (hd : d.Applicable s) (hinv : v.Invariant s) :
    (v.step d).1.output.toTable.Perm (s.apply d).toTable.eraseDups := by
  have hnext := step_invariant hd hinv
  have hval := Snapshot.apply_valid hd
  have hperm := (Snapshot.toTable_perm_iff_equiv hnext.2.1 (Snapshot.valid_distinct (s.apply d))).mpr
    hnext.2.2.2
  exact hperm.trans (Snapshot.toTable_distinct_perm hval)

/-- Inserting a duplicate of an already-present row emits zero net distinct delta. -/
theorem step_insert_duplicate_zero {s : Snapshot} {v : DistinctView} {r : Row}
    (hinv : v.Invariant s) (hpos : 0 < s.weight r) :
    Delta.Equiv (v.step (Delta.insert r)).2 [] := by
  intro x
  simp only [step, Snapshot.weight_distinctDelta, Delta.weight_insert, Delta.weight_nil]
  rw [hinv.2.2.1 x]
  by_cases hrx : r = x
  · subst hrx
    have h1 : 0 < s.weight r + 1 := by omega
    simp [hpos, h1]
  · simp [hrx]

/-- Deleting one copy of a row with multiplicity `≥ 2` emits zero net distinct delta. -/
theorem step_delete_duplicate_zero {s : Snapshot} {v : DistinctView} {r : Row}
    (hinv : v.Invariant s) (hge : 2 ≤ s.weight r) :
    Delta.Equiv (v.step (Delta.delete r)).2 [] := by
  intro x
  simp only [step, Snapshot.weight_distinctDelta, Delta.weight_delete, Delta.weight_nil]
  rw [hinv.2.2.1 x]
  by_cases hrx : r = x
  · subst hrx
    have h0 : 0 < s.weight r := by omega
    have h1 : 0 < s.weight r + -1 := by omega
    simp [h0, h1]
  · simp [hrx]

/-- Empty batch emits no changes. -/
theorem step_zero (v : DistinctView) :
    (v.step []).2 = [] ∧ (v.step []).1.output.Equiv v.output := by
  refine ⟨rfl, ?_⟩
  intro r
  simp [step, Snapshot.distinctDelta, Delta.compact]

end DistinctView

/-! ## Append-Only Keep-First Deduplication (`stream.dedup-append-fast`)

For append-only streams (no retractions), keep-first deduplication emits each distinct row
exactly once on first arrival and never emits retractions (prefix-stable).
-/

/-- Append-only keep-first deduplication step: returns `(updatedSeen, newlyEmitted)`. -/
def dedupKeepFirst (seen batch : Table) : Table × Table :=
  batch.foldl (fun (acc : Table × Table) r =>
    if acc.1.contains r then acc else (acc.1 ++ [r], acc.2 ++ [r])) (seen, [])

private theorem dedupKeepFirst_foldl_prefix (accSeen accEmit batch : Table) :
    ∃ ext, (batch.foldl (fun (acc : Table × Table) r =>
        if acc.1.contains r then acc else (acc.1 ++ [r], acc.2 ++ [r])) (accSeen, accEmit)) =
      (accSeen ++ ext, accEmit ++ ext) := by
  induction batch generalizing accSeen accEmit with
  | nil => exact ⟨[], by simp⟩
  | cons r rs ih =>
    simp only [List.foldl_cons]
    by_cases hc : accSeen.contains r
    · simp only [hc, ↓reduceIte]
      exact ih accSeen accEmit
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases ih (accSeen ++ [r]) (accEmit ++ [r]) with ⟨ext, heq⟩
      exact ⟨[r] ++ ext, by simpa [List.append_assoc] using heq⟩

/-- **Prefix stability**: `dedupKeepFirst` only appends new rows to `seen` and never retracts
previously emitted rows. -/
theorem dedupKeepFirst_prefix_stable (seen batch : Table) :
    (dedupKeepFirst seen batch).1 = seen ++ (dedupKeepFirst seen batch).2 := by
  unfold dedupKeepFirst
  rcases dedupKeepFirst_foldl_prefix seen [] batch with ⟨ext, heq⟩
  rw [heq]
  simp

private theorem dedupKeepFirst_foldl_nodup (accSeen accEmit batch : Table) (hnd : accSeen.Nodup) :
    (batch.foldl (fun (acc : Table × Table) r =>
      if acc.1.contains r then acc else (acc.1 ++ [r], acc.2 ++ [r])) (accSeen, accEmit)).1.Nodup := by
  induction batch generalizing accSeen accEmit with
  | nil => exact hnd
  | cons r rs ih =>
    simp only [List.foldl_cons]
    by_cases hc : accSeen.contains r
    · simp only [hc, ↓reduceIte]
      exact ih accSeen accEmit hnd
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hnot : r ∉ accSeen := by
        intro hm
        exact hc (List.contains_iff_mem.mpr hm)
      have hnd' : (accSeen ++ [r]).Nodup := by
        have hperm : (r :: accSeen).Perm (accSeen ++ [r]) :=
          List.perm_append_singleton r accSeen |>.symm
        exact hperm.nodup_iff.mp (List.nodup_cons.mpr ⟨hnot, hnd⟩)
      exact ih (accSeen ++ [r]) (accEmit ++ [r]) hnd'

private theorem dedupKeepFirst_foldl_mem (accSeen accEmit batch : Table) (x : Row) :
    x ∈ (batch.foldl (fun (acc : Table × Table) r =>
      if acc.1.contains r then acc else (acc.1 ++ [r], acc.2 ++ [r])) (accSeen, accEmit)).1 ↔
    x ∈ accSeen ∨ x ∈ batch := by
  induction batch generalizing accSeen accEmit with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons]
    by_cases hc : accSeen.contains r
    · simp only [hc, ↓reduceIte, ih]
      have hr : r ∈ accSeen := List.contains_iff_mem.mp hc
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem r h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl hr
          · exact Or.inr h'
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem r h)
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr h'

/-- **Bag equivalence for append-only keep-first deduplication** (`stream.dedup-append-fast`,
`stream.union-distinct-dedup`): when `seen` has no duplicates, the updated state
`(dedupKeepFirst seen batch).1` is a permutation of `(seen ++ batch).eraseDups`. -/
theorem dedupKeepFirst_perm_eraseDups {seen : Table} (hnd : seen.Nodup) (batch : Table) :
    (dedupKeepFirst seen batch).1.Perm (seen ++ batch).eraseDups := by
  have hnd1 : (dedupKeepFirst seen batch).1.Nodup :=
    dedupKeepFirst_foldl_nodup seen [] batch hnd
  have hnd2 : (seen ++ batch).eraseDups.Nodup := SetEq.nodup_eraseDups _
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro x
  unfold dedupKeepFirst
  rw [dedupKeepFirst_foldl_mem, SetEq.mem_eraseDups, List.mem_append]

end SummonDB.Stream
