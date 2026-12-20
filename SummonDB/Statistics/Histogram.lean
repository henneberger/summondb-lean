import SummonDB.Statistics.Histogram.Width
import SummonDB.Statistics.Histogram.Estimation

namespace SummonDB.Statistics

/-!
## Equi-Depth Histogram Construction, Balanced Depth, and Representation Proof
-/

def sortRat (xs : List ℚ) : List ℚ :=
  xs.mergeSort fun a b => decide (a ≤ b)

def splitBalanced {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => []
  | 1 => if xs.isEmpty then [] else [xs]
  | k + 1 =>
    if xs.isEmpty then []
    else
      let sz := (xs.length + k) / (k + 1)
      xs.take sz :: splitBalanced (xs.drop sz) k

def buildEquiDepth (xs : List ℚ) (numBuckets : Nat) : Histogram :=
  let sorted := sortRat xs
  let chunks := splitBalanced sorted numBuckets
  let buckets := chunks.map fun ch =>
    { lower := ch.headD 0
      upper := ch.getLastD 0
      count := ch.length
      distinct := ch.dedup.length }
  { kind := .equiDepth, buckets := buckets, totalNonNull := xs.length }

theorem splitBalanced_flatten {α : Type} (xs : List α) (k : Nat) (hk : 0 < k) :
    (splitBalanced xs k).flatten = xs := by
  induction k generalizing xs with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs <;> simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
        rw [ih _ (Nat.succ_pos _), List.take_append_drop]

theorem splitBalanced_nonempty {α : Type} (xs : List α) (k : Nat) :
    ∀ ch ∈ splitBalanced xs k, ch ≠ [] := by
  induction k generalizing xs with
  | zero => simp [splitBalanced]
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest => simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        intro ch hch
        rcases hch with rfl | hmem
        · have hpos : 0 < ((a :: rest).length + (k'' + 1)) / (k'' + 1 + 1) := by
            simp only [List.length_cons]
            exact Nat.div_pos (by omega) (by omega)
          intro hnil
          have hlen := congrArg List.length hnil
          rw [List.length_take, List.length_nil] at hlen
          have hlen_pos : 0 < (a :: rest).length := by simp
          have hmin_pos : 0 < min (((a :: rest).length + (k'' + 1)) / (k'' + 1 + 1)) (a :: rest).length :=
            Nat.lt_min.mpr ⟨hpos, hlen_pos⟩
          omega
        · exact ih _ ch hmem

theorem splitBalanced_length_le {α : Type} (xs : List α) (k : Nat) :
    (splitBalanced xs k).length ≤ k := by
  induction k generalizing xs with
  | zero => simp [splitBalanced]
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs <;> simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have h := ih ((a :: rest).drop (((a :: rest).length + (k'' + 1)) / (k'' + 1 + 1)))
        exact Nat.succ_le_succ h

/-- Every bucket in an equi-depth histogram has count at most `⌈n / k⌉`. -/
theorem splitBalanced_chunk_le {α : Type} (xs : List α) (k : Nat) (hk : 0 < k) :
    ∀ ch ∈ splitBalanced xs k, ch.length ≤ (xs.length + k - 1) / k := by
  induction k generalizing xs with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest => simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        intro ch hch
        set n := (a :: rest).length
        set m := k'' + 2
        set sz := (n + (k'' + 1)) / m
        have hceil : (n + m - 1) / m = sz := by
          have : n + m - 1 = n + (k'' + 1) := by omega
          rw [this]
        rw [hceil]
        rcases hch with rfl | hmem
        · rw [List.length_take]
          exact Nat.min_le_left _ _
        · have hrec := ih ((a :: rest).drop sz) (Nat.succ_pos _) ch hmem
          have hrem : ((a :: rest).drop sz).length = n - sz := List.length_drop ..
          rw [hrem] at hrec
          have hstep : (n - sz + (k'' + 1) - 1) / (k'' + 1) ≤ sz := by
            have hm1 : 0 < k'' + 1 := Nat.succ_pos _
            have hbound : n ≤ sz * m := by
              have hdiv := Nat.lt_div_mul_add (a := n + (k'' + 1)) (b := m) (by omega)
              have hmul : (sz + 1) * m = sz * m + m := by rw [Nat.add_mul, Nat.one_mul]
              have hlt : n + (k'' + 1) < sz * m + m := hdiv
              have hm_eq : m = (k'' + 1) + 1 := rfl
              omega
            have hsub : n - sz + (k'' + 1) - 1 < (sz + 1) * (k'' + 1) := by
              have hsm : sz * m = sz * (k'' + 1) + sz := by
                change sz * (k'' + 2) = sz * (k'' + 1) + sz
                rw [Nat.mul_succ]
              have hmul2 : (sz + 1) * (k'' + 1) = sz * (k'' + 1) + (k'' + 1) := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            have hdiv_lt : (n - sz + (k'' + 1) - 1) / (k'' + 1) < sz + 1 :=
              (Nat.div_lt_iff_lt_mul hm1).mpr hsub
            omega
          exact le_trans hrec hstep

private theorem pairwise_le_bounds {ch : List ℚ} (hpair : ch.Pairwise (· ≤ ·)) (hne : ch ≠ []) :
    ch.headD 0 ≤ ch.getLastD 0 ∧ ∀ q ∈ ch, ch.headD 0 ≤ q ∧ q ≤ ch.getLastD 0 := by
  cases ch with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have hhead : (a :: rest).headD 0 = a := rfl
    rw [hhead]
    have hlast_mem : (a :: rest).getLastD 0 ∈ a :: rest := by
      have : (a :: rest).getLastD 0 = (a :: rest).getLast (List.cons_ne_nil a rest) := by
        cases rest <;> simp [List.getLastD]
      rw [this]
      exact List.getLast_mem _
    have hhead_le : ∀ q ∈ a :: rest, a ≤ q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpair).1 q hmem
    have hle_last : ∀ q ∈ a :: rest, q ≤ (a :: rest).getLastD 0 := by
      have haux : ∀ (l : List ℚ) (h : l ≠ []), l.Pairwise (· ≤ ·) → ∀ q ∈ l, q ≤ l.getLastD 0 := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          intro _ hp q hq
          cases xs with
          | nil =>
            simp only [List.mem_singleton] at hq
            subst hq; simp [List.getLastD]
          | cons y ys =>
            have hlast_eq : (x :: y :: ys).getLastD 0 = (y :: ys).getLastD 0 := by
              simp [List.getLastD]
            rw [hlast_eq]
            rcases List.mem_cons.mp hq with rfl | hmem
            · have hy_mem : (y :: ys).getLastD 0 ∈ y :: ys := by
                have : (y :: ys).getLastD 0 = (y :: ys).getLast (List.cons_ne_nil y ys) := by
                  cases ys <;> simp [List.getLastD]
                rw [this]
                exact List.getLast_mem _
              exact (List.pairwise_cons.mp hp).1 _ hy_mem
            · exact ih (List.cons_ne_nil y ys) (List.pairwise_cons.mp hp).2 q hmem
      exact haux (a :: rest) (List.cons_ne_nil a rest) hpair
    exact ⟨hhead_le _ hlast_mem, fun q hq => ⟨hhead_le q hq, hle_last q hq⟩⟩

private theorem pairwise_of_flatten {α : Type} {R : α → α → Prop} {chunks : List (List α)}
    (hp : chunks.flatten.Pairwise R) : ∀ ch ∈ chunks, ch.Pairwise R := by
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.flatten_cons, List.pairwise_append] at hp
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hp.1
    · exact ih hp.2.1 c hmem

private theorem sortRat_pairwise (xs : List ℚ) : (sortRat xs).Pairwise (· ≤ ·) := by
  unfold sortRat
  have h := List.sorted_mergeSort (le := fun (a b : ℚ) => decide (a ≤ b))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total a b)
    xs
  exact h.imp (by intro a b hab; exact of_decide_eq_true hab)

/-- Equi-depth histogram construction satisfies `Histogram.Represents` for any positive bucket count. -/
theorem buildEquiDepth_represents (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    (buildEquiDepth xs k).Represents xs := by
  unfold buildEquiDepth
  refine ⟨rfl, splitBalanced (sortRat xs) k, ?_, ?_⟩
  · rw [splitBalanced_flatten (sortRat xs) k hk]
    exact List.mergeSort_perm xs _
  · rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro ch hch
    have hpair_flat : (splitBalanced (sortRat xs) k).flatten.Pairwise (· ≤ ·) := by
      rw [splitBalanced_flatten (sortRat xs) k hk]
      exact sortRat_pairwise xs
    have hpair_ch : ch.Pairwise (· ≤ ·) := pairwise_of_flatten hpair_flat ch hch
    have hne : ch ≠ [] := splitBalanced_nonempty (sortRat xs) k ch hch
    rcases pairwise_le_bounds hpair_ch hne with ⟨hlu, hmem⟩
    exact ⟨hlu, rfl, rfl, hmem⟩

theorem buildEquiDepth_numBuckets_le (xs : List ℚ) (k : Nat) :
    (buildEquiDepth xs k).buckets.length ≤ k := by
  unfold buildEquiDepth
  simp only [List.length_map]
  exact splitBalanced_length_le (sortRat xs) k

theorem buildEquiDepth_balanced (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    ∀ b ∈ (buildEquiDepth xs k).buckets, b.count ≤ (xs.length + k - 1) / k := by
  unfold buildEquiDepth
  intro b hb
  rcases List.mem_map.mp hb with ⟨ch, hch, rfl⟩
  have hle := splitBalanced_chunk_le (sortRat xs) k hk ch hch
  have hlen : (sortRat xs).length = xs.length := (List.mergeSort_perm xs _).length_eq
  simpa [hlen] using hle

theorem buildEquiDepth_nonempty_buckets (xs : List ℚ) (k : Nat) :
    ∀ b ∈ (buildEquiDepth xs k).buckets, 0 < b.count := by
  unfold buildEquiDepth
  intro b hb
  rcases List.mem_map.mp hb with ⟨ch, hch, rfl⟩
  have hne := splitBalanced_nonempty (sortRat xs) k ch hch
  exact List.length_pos_of_ne_nil hne

/-- Frequency conservation for equi-depth histograms: bucket counts sum to `xs.length`. -/
theorem buildEquiDepth_sum_counts (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    ((buildEquiDepth xs k).buckets.map (·.count)).sum = xs.length :=
  (buildEquiDepth_represents xs k hk).sum_counts

/-- Tied-bucket exactness for equi-depth histograms: when all values equal `c`, even if
split across multiple buckets, every bucket has `lower = upper = c`, so `eqLower c = eqUpper c = xs.length`. -/
theorem buildEquiDepth_tied_exact {xs : List ℚ} {c : ℚ} {k : Nat} (hk : 0 < k)
    (hall : ∀ q ∈ xs, q = c) :
    (buildEquiDepth xs k).eqLower c = xs.length ∧
    (buildEquiDepth xs k).eqUpper c = xs.length := by
  have hr := buildEquiDepth_represents xs k hk
  have hcnt : xs.count c = xs.length := by
    rw [List.count_eq_length]
    intro q hq
    simp [hall q hq]
  have hlo_ge : (buildEquiDepth xs k).eqLower c = xs.length := by
    apply le_antisymm (hcnt ▸ hr.eq_lower_le c)
    rw [← hr.sum_counts]
    unfold Histogram.eqLower
    have hbuckets_eq : ∀ b ∈ (buildEquiDepth xs k).buckets, b.lower = c ∧ b.upper = c := by
      intro b hb
      unfold buildEquiDepth at hb
      rcases List.mem_map.mp hb with ⟨ch, hch, rfl⟩
      have hne : ch ≠ [] := splitBalanced_nonempty (sortRat xs) k ch hch
      have hsub : ∀ q ∈ ch, q = c := by
        intro q hq
        have hflat : q ∈ (splitBalanced (sortRat xs) k).flatten :=
          List.mem_flatten.mpr ⟨ch, hch, hq⟩
        rw [splitBalanced_flatten (sortRat xs) k hk] at hflat
        exact hall q ((List.mergeSort_perm xs _).mem_iff.mp hflat)
      cases ch with
      | nil => exact absurd rfl hne
      | cons a rest =>
        refine ⟨hsub a (List.mem_cons_self ..), ?_⟩
        have hlast_mem : (a :: rest).getLastD 0 ∈ a :: rest := by
          have : (a :: rest).getLastD 0 = (a :: rest).getLast (List.cons_ne_nil a rest) := by
            cases rest <;> simp [List.getLastD]
          rw [this]
          exact List.getLast_mem _
        exact hsub _ hlast_mem
    have hfilt : (buildEquiDepth xs k).buckets.filter (fun b => decide (b.lower = c ∧ b.upper = c)) =
        (buildEquiDepth xs k).buckets := by
      rw [List.filter_eq_self]
      intro b hb
      simp [hbuckets_eq b hb]
    rw [hfilt]
  have hup_le : (buildEquiDepth xs k).eqUpper c ≤ xs.length := by
    rw [← hr.sum_counts]
    unfold Histogram.eqUpper
    clear hr hcnt hall hlo_ge
    induction (buildEquiDepth xs k).buckets with
    | nil => simp
    | cons b rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split
      · simp only [List.map_cons, List.sum_cons]; omega
      · omega
  exact ⟨hlo_ge, le_antisymm hup_le (hcnt ▸ hr.eq_le_upper c)⟩

end SummonDB.Statistics
