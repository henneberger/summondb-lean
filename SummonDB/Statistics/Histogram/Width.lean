import SummonDB.Statistics.Histogram.Bounds

namespace SummonDB.Statistics

/-!
## Equi-Width Histogram Construction and Representation Proof
-/

def bucketEdge (lo hi : ℚ) (k i : Nat) : ℚ :=
  if k ≤ i then hi else lo + (i : ℚ) * ((hi - lo) / (k : ℚ))

def equiWidthInBucket (lo hi : ℚ) (k idx : Nat) (q : ℚ) : Bool :=
  decide (bucketEdge lo hi k idx ≤ q ∧
    if idx + 1 < k then q < bucketEdge lo hi k (idx + 1) else q ≤ hi)

def buildEquiWidth (xs : List ℚ) (numBuckets : Nat) : Histogram :=
  match xs.min?, xs.max? with
  | some lo, some hi =>
    if numBuckets == 0 then
      { kind := .equiWidth, buckets := [], totalNonNull := xs.length }
    else if lo == hi || numBuckets == 1 then
      { kind := .equiWidth
        buckets := [{ lower := lo, upper := hi, count := xs.length, distinct := xs.dedup.length }]
        totalNonNull := xs.length }
    else
      let buckets := (List.range numBuckets).map fun idx =>
        let ch := xs.filter (equiWidthInBucket lo hi numBuckets idx)
        { lower := bucketEdge lo hi numBuckets idx
          upper := bucketEdge lo hi numBuckets (idx + 1)
          count := ch.length
          distinct := ch.dedup.length }
      { kind := .equiWidth, buckets := buckets, totalNonNull := xs.length }
  | _, _ =>
    { kind := .equiWidth, buckets := [], totalNonNull := xs.length }

private theorem bucketEdge_zero {lo hi : ℚ} {k : Nat} (hk : 0 < k) :
    bucketEdge lo hi k 0 = lo := by
  unfold bucketEdge
  have h : ¬ k ≤ 0 := by omega
  simp [h]

private theorem bucketEdge_self (lo hi : ℚ) (k : Nat) :
    bucketEdge lo hi k k = hi := by
  simp [bucketEdge]

private theorem bucketEdge_strictMono {lo hi : ℚ} {k i : Nat}
    (hlt : lo < hi) (hi_lt : i < k) :
    bucketEdge lo hi k i < bucketEdge lo hi k (i + 1) := by
  unfold bucketEdge
  have h1 : ¬ k ≤ i := by omega
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le i) hi_lt)
  have hwpos : (0 : ℚ) < (hi - lo) / (k : ℚ) := div_pos (sub_pos.mpr hlt) hkpos
  by_cases h2 : k ≤ i + 1
  · simp only [h1, h2, ↓reduceIte]
    have heq : i + 1 = k := by omega
    have hcast : ((i : ℚ) + 1) = (k : ℚ) := by exact_mod_cast heq
    have hsum : lo + ((i : ℚ) + 1) * ((hi - lo) / (k : ℚ)) = hi := by
      rw [hcast, mul_div_cancel₀ _ (ne_of_gt hkpos), add_sub_cancel]
    have hexpand : ((i : ℚ) + 1) * ((hi - lo) / (k : ℚ)) =
        (i : ℚ) * ((hi - lo) / (k : ℚ)) + (hi - lo) / (k : ℚ) := by
      rw [add_mul, one_mul]
    calc
      lo + (i : ℚ) * ((hi - lo) / (k : ℚ))
        < lo + (i : ℚ) * ((hi - lo) / (k : ℚ)) + (hi - lo) / (k : ℚ) :=
          lt_add_of_pos_right _ hwpos
      _ = lo + ((i : ℚ) + 1) * ((hi - lo) / (k : ℚ)) := by rw [hexpand, add_assoc]
      _ = hi := hsum
  · simp only [h1, h2, ↓reduceIte]
    have hcast : ((i + 1 : Nat) : ℚ) = (i : ℚ) + 1 := by push_cast; rfl
    rw [hcast, add_mul, one_mul, ← add_assoc]
    exact lt_add_of_pos_right _ hwpos

private theorem bucketEdge_mono_le {lo hi : ℚ} {k i j : Nat}
    (hlt : lo < hi) (hij : i ≤ j) (hj : j ≤ k) :
    bucketEdge lo hi k i ≤ bucketEdge lo hi k j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; exact le_rfl
    · have hij' : i ≤ j := by omega
      exact le_trans (ih hij' (by omega)) (le_of_lt (bucketEdge_strictMono hlt (by omega)))

private theorem partition_exists_unique {lo hi : ℚ} {k : Nat} (hlt : lo < hi) (hk : 0 < k)
    {q : ℚ} (hlo : lo ≤ q) (hhi : q ≤ hi) :
    ∃ i, i < k ∧ equiWidthInBucket lo hi k i q = true ∧
      ∀ j, j < k → equiWidthInBucket lo hi k j q = true → j = i := by
  have hex : ∀ m, m < k → bucketEdge lo hi k m ≤ q →
      ∃ i, m ≤ i ∧ i < k ∧ bucketEdge lo hi k i ≤ q ∧
        (if i + 1 < k then q < bucketEdge lo hi k (i + 1) else q ≤ hi) := by
    intro m hm hmq
    induction hdiff : k - 1 - m generalizing m with
    | zero =>
      have hmk : m + 1 = k := by omega
      refine ⟨m, le_rfl, hm, hmq, ?_⟩
      have hnot : ¬ m + 1 < k := by omega
      simp [hnot, hhi]
    | succ d ih =>
      have hm1 : m + 1 < k := by omega
      by_cases hlt' : q < bucketEdge lo hi k (m + 1)
      · exact ⟨m, le_rfl, hm, hmq, by simp [hm1, hlt']⟩
      · have hge : bucketEdge lo hi k (m + 1) ≤ q := not_lt.mp hlt'
        rcases ih (m + 1) hm1 hge (by omega) with ⟨i, hi1, hik, hie, hit⟩
        exact ⟨i, by omega, hik, hie, hit⟩
  rcases hex 0 hk (by rw [bucketEdge_zero hk]; exact hlo) with ⟨i, _, hik, hie, hit⟩
  refine ⟨i, hik, by simp [equiWidthInBucket, hie, hit], ?_⟩
  intro j hjk hj
  simp only [equiWidthInBucket, decide_eq_true_eq] at hj
  by_cases hjeq : j = i
  · exact hjeq
  · exfalso
    rcases lt_or_gt_of_ne hjeq with hji | hij
    · have hj1 : j + 1 < k := by omega
      have hlt_j : q < bucketEdge lo hi k (j + 1) := by simpa [hj1] using hj.2
      have hle_ji : bucketEdge lo hi k (j + 1) ≤ bucketEdge lo hi k i :=
        bucketEdge_mono_le hlt (by omega) (by omega)
      exact not_lt_of_ge (le_trans hle_ji hie) hlt_j
    · have hi1 : i + 1 < k := by omega
      have hlt_i : q < bucketEdge lo hi k (i + 1) := by simpa [hi1] using hit
      have hle_ij : bucketEdge lo hi k (i + 1) ≤ bucketEdge lo hi k j :=
        bucketEdge_mono_le hlt (by omega) (by omega)
      exact not_lt_of_ge (le_trans hle_ij hj.1) hlt_i

private theorem flatten_partition_perm_step {α : Type} (a : α) (rest : List α)
    (p : Nat → α → Bool) (idxs : List Nat)
    (huniq : ∃ i ∈ idxs, p i a = true ∧ ∀ j ∈ idxs, p j a = true → j = i)
    (hnodup : idxs.Nodup) :
    (idxs.map fun i => (a :: rest).filter (p i)).flatten.Perm
      (a :: (idxs.map fun i => rest.filter (p i)).flatten) := by
  induction idxs with
  | nil =>
    rcases huniq with ⟨i, hi, _⟩
    cases hi
  | cons idx tail ih =>
    simp only [List.nodup_cons] at hnodup
    rcases huniq with ⟨i, hi, hpa, honly⟩
    rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons, List.filter_cons]
    by_cases hhead : idx = i
    · subst hhead
      simp only [hpa, ↓reduceIte, List.cons_append]
      apply List.Perm.cons
      have htail_false : ∀ j ∈ tail, p j a = false := by
        intro j hj
        cases hpj : p j a with
        | false => rfl
        | true =>
          have heq : j = idx := honly j (List.mem_cons_of_mem _ hj) hpj
          subst heq
          exact absurd hj hnodup.1
      have hmap_eq : tail.map (fun j => (a :: rest).filter (p j)) =
          tail.map (fun j => rest.filter (p j)) := by
        apply List.map_congr_left
        intro j hj
        simp [List.filter_cons, htail_false j hj]
      rw [hmap_eq]
    · have hi_tail : i ∈ tail := by
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact absurd rfl hhead
        · exact hmem
      have hidx_false : p idx a = false := by
        cases hpi : p idx a with
        | false => rfl
        | true =>
          exact absurd (honly idx (List.mem_cons_self ..) hpi) hhead
      simp only [hidx_false, Bool.false_eq_true, ↓reduceIte]
      have huniq_tail : ∃ i' ∈ tail, p i' a = true ∧ ∀ j ∈ tail, p j a = true → j = i' :=
        ⟨i, hi_tail, hpa, fun j hj hpj => honly j (List.mem_cons_of_mem _ hj) hpj⟩
      have hperm_tail := ih huniq_tail hnodup.2
      exact (List.Perm.append_left _ hperm_tail).trans List.perm_middle

private theorem flatten_partition_perm {α : Type} (xs : List α) (k : Nat) (p : Nat → α → Bool)
    (hpart : ∀ x ∈ xs, ∃ i, i < k ∧ p i x = true ∧ ∀ j, j < k → p j x = true → j = i) :
    ((List.range k).map fun i => xs.filter (p i)).flatten.Perm xs := by
  induction xs with
  | nil =>
    have hnil : ((List.range k).map fun _ => ([] : List α)).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      rfl
    simp [hnil]
  | cons a rest ih =>
    have ha := hpart a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hpart x (List.mem_cons_of_mem _ hx))
    rcases ha with ⟨i, hik, hpa, honly⟩
    have huniq : ∃ i ∈ List.range k, p i a = true ∧ ∀ j ∈ List.range k, p j a = true → j = i :=
      ⟨i, List.mem_range.mpr hik, hpa, fun j hj hpj => honly j (List.mem_range.mp hj) hpj⟩
    have hstep := flatten_partition_perm_step a rest p (List.range k) huniq List.nodup_range
    exact hstep.trans (List.Perm.cons a hrest)

/-- Equi-width histogram construction satisfies `Histogram.Represents` for any positive bucket count. -/
theorem buildEquiWidth_represents (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    (buildEquiWidth xs k).Represents xs := by
  unfold buildEquiWidth
  cases hmin : xs.min? with
  | none =>
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a rest => simp [List.min?] at hmin
    subst hnil
    exact ⟨rfl, [], List.Perm.refl _, List.Forall₂.nil⟩
  | some lo =>
    cases hmax : xs.max? with
    | none =>
      have hnil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a rest => simp [List.max?] at hmax
      subst hnil
      simp [List.min?] at hmin
    | some hi =>
      have hk0 : (k == 0) = false := by
        simp [Nat.ne_of_gt hk]
      simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      have hlo_le : ∀ q ∈ xs, lo ≤ q := rat_min?_le hmin
      have hhi_ge : ∀ q ∈ xs, q ≤ hi := rat_max?_ge hmax
      have hlo_hi : lo ≤ hi := hlo_le hi (rat_max?_mem hmax)
      by_cases hdeg : (lo == hi || k == 1) = true
      · simp only [hdeg, ↓reduceIte]
        refine ⟨rfl, [xs], by simp, List.Forall₂.cons ?_ List.Forall₂.nil⟩
        exact ⟨hlo_hi, rfl, rfl, fun q hq => ⟨hlo_le q hq, hhi_ge q hq⟩⟩
      · simp only [hdeg, Bool.false_eq_true, ↓reduceIte]
        have hne : lo ≠ hi := by
          intro heq
          have : (lo == hi || k == 1) = true := by simp [heq]
          exact hdeg this
        have hlt : lo < hi := lt_of_le_of_ne hlo_hi hne
        refine ⟨rfl, (List.range k).map (fun idx => xs.filter (equiWidthInBucket lo hi k idx)), ?_, ?_⟩
        · apply flatten_partition_perm xs k (equiWidthInBucket lo hi k)
          intro q hq
          exact partition_exists_unique hlt hk (hlo_le q hq) (hhi_ge q hq)
        · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          rw [List.forall₂_same]
          intro idx hidx
          have hidx_lt : idx < k := List.mem_range.mp hidx
          refine ⟨le_of_lt (bucketEdge_strictMono hlt hidx_lt), rfl, rfl, ?_⟩
          intro q hq
          have hcond := (List.mem_filter.mp hq).2
          simp only [equiWidthInBucket, decide_eq_true_eq] at hcond
          refine ⟨hcond.1, ?_⟩
          by_cases h1 : idx + 1 < k
          · simp only [h1, ↓reduceIte] at hcond
            exact le_of_lt hcond.2
          · simp only [h1, ↓reduceIte] at hcond
            have heq : bucketEdge lo hi k (idx + 1) = hi := by
              unfold bucketEdge
              have hge : k ≤ idx + 1 := by omega
              simp [hge]
            rw [heq]
            exact hcond.2

/-- Frequency conservation for equi-width histograms: bucket counts sum to `xs.length`. -/
theorem buildEquiWidth_sum_counts (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    ((buildEquiWidth xs k).buckets.map (·.count)).sum = xs.length :=
  (buildEquiWidth_represents xs k hk).sum_counts

/-- Tied-bucket exactness for equi-width histograms: when all values equal `c`, both
`eqLower c` and `eqUpper c` equal `xs.length`. -/
theorem buildEquiWidth_tied_exact {xs : List ℚ} {c : ℚ} {k : Nat} (hk : 0 < k)
    (hall : ∀ q ∈ xs, q = c) :
    (buildEquiWidth xs k).eqLower c = xs.length ∧
    (buildEquiWidth xs k).eqUpper c = xs.length := by
  have hr := buildEquiWidth_represents xs k hk
  have hcnt : xs.count c = xs.length := by
    rw [List.count_eq_length]
    intro q hq
    simp [hall q hq]
  have hup_le : (buildEquiWidth xs k).eqUpper c ≤ xs.length := by
    rw [← hr.sum_counts]
    unfold Histogram.eqUpper
    clear hr hcnt hall
    induction (buildEquiWidth xs k).buckets with
    | nil => simp
    | cons b rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split
      · simp only [List.map_cons, List.sum_cons]; omega
      · omega
  have hup : (buildEquiWidth xs k).eqUpper c = xs.length :=
    le_antisymm hup_le (hcnt ▸ hr.eq_le_upper c)
  refine ⟨?_, hup⟩
  unfold buildEquiWidth
  cases hmin : xs.min? with
  | none =>
    have hnil : xs = [] := by cases xs <;> simp [List.min?] at hmin ⊢
    subst hnil; simp [Histogram.eqLower]
  | some lo =>
    cases hmax : xs.max? with
    | none =>
      have hnil : xs = [] := by cases xs <;> simp [List.max?] at hmax ⊢
      subst hnil; simp [List.min?] at hmin
    | some hi =>
      have hlo : lo = c := hall lo (rat_min?_mem hmin)
      have hhi : hi = c := hall hi (rat_max?_mem hmax)
      subst hlo hhi
      have hk0 : (k == 0) = false := by simp [Nat.ne_of_gt hk]
      simp [hk0, Histogram.eqLower]

end SummonDB.Statistics
