import SummonDB.Statistics.Extended
import SummonDB.Statistics.Propagation
import SummonDB.Statistics.Relationships
import SummonDB.Statistics.Profile

namespace SummonDB.Statistics

/-!
# Domain & Correlation Statistics (#15–#22)

Implements certified domain, dependence, range-overlap, null-correlation,
expression, transform, and predicate-implication statistics on top of
`SummonDB.Statistics.{Extended,Propagation,Relationships,Profile}`:

- **#15** Conditional distinct counts (NDV after predicate restrictions)
- **#16** Functional dependency strength & exact-FD collapse
- **#17** Mutual information / L1 total-variation statistical dependence & Fréchet bounds
- **#18** Range overlap distributions & disjoint-range equijoin pruning
- **#19** Correlated null distributions (joint null patterns & Fréchet bounds)
- **#20** Expression-level distributions & `Expr.stats` compatibility
- **#21** Transform-specific distributions (`bucket`, `trunc`, `extract`, `hash`) & NDV contraction
- **#22** Predicate implication frequencies & redundant conjunct soundness
-/

/-!
## Private List / Cardinality Helpers
-/

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have herase : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    have hle := ih hnd.2 hrest
    simp only [List.length_cons]
    omega

private theorem map_dedup_len_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (xs : List α) :
    (xs.map f).dedup.length ≤ xs.dedup.length := by
  have hsub : ∀ y ∈ (xs.map f).dedup, y ∈ xs.dedup.map f := by
    intro y hy
    rw [List.mem_dedup, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact List.mem_map.mpr ⟨x, List.mem_dedup.mpr hx, rfl⟩
  calc
    (xs.map f).dedup.length ≤ (xs.dedup.map f).length :=
      nodup_subset_len_le (List.nodup_dedup _) hsub
    _ = xs.dedup.length := List.length_map ..

private theorem filter_and_eq_filter_filter (t : Table) (p q : Pred) :
    t.filter (test (.and p q)) = (t.filter (test p)).filter (test q) := by
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons, test_and]
    cases hp : test p r <;> cases hq : test q r <;> simp [ih, hq]

/-!
## #15 Conditional Distinct Counts (NDV After Restrictions)
-/

structure ConditionalNDVStats where
  col : Nat
  baseRows : Nat
  filteredRows : Nat
  baseNDV : Nat
  condNDV : Nat
  retentionBp : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect conditional NDV statistics for `col` after restricting `t` with predicate `p`. -/
def collectConditionalNDV (t : Table) (p : Pred) (col : Nat) (epoch : Nat := 0) :
    ConditionalNDVStats :=
  let baseNdv := nonNullNDV t col
  let condNdv := conditionalNDV t p col
  let filtRows := (t.filter (test p)).length
  { col := col
    baseRows := t.length
    filteredRows := filtRows
    baseNDV := baseNdv
    condNDV := condNdv
    retentionBp := if baseNdv = 0 then 0 else min 10000 ((condNdv * 10000) / baseNdv)
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Certified cardinality interval for the conditional NDV of `col` under restriction `p`. -/
def ConditionalNDVStats.interval (s : ConditionalNDVStats) : CardInterval :=
  if s.provenance.isExactFresh then
    CardInterval.exact s.condNDV
  else
    let hi := min s.filteredRows s.baseNDV
    let est := if s.baseRows = 0 then 0 else min hi ((s.baseNDV * s.filteredRows) / s.baseRows)
    CardInterval.ofBounds 0 est hi

theorem conditionalNDV_le_base (t : Table) (p : Pred) (col : Nat) :
    conditionalNDV t p col ≤ nonNullNDV t col := by
  unfold conditionalNDV
  rw [nonNullNDV_eq_dedup, nonNullNDV_eq_dedup]
  apply nodup_subset_len_le (List.nodup_dedup _)
  intro c hc
  rw [List.mem_dedup] at hc ⊢
  unfold nonNullCells columnCells at hc ⊢
  rcases List.mem_filter.mp hc with ⟨hm, hne⟩
  rcases List.mem_map.mp hm with ⟨r, hr, rfl⟩
  have hrt : r ∈ t := (List.mem_filter.mp hr).1
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hrt, rfl⟩, hne⟩

theorem conditionalNDV_le_filteredRows (t : Table) (p : Pred) (col : Nat) :
    conditionalNDV t p col ≤ (t.filter (test p)).length := by
  unfold conditionalNDV
  exact Nat.le_trans (nonNullNDV_le_nonNullCount _ _) (nonNullCount_le_length _ _)

theorem conditionalNDV_and_le_left (t : Table) (p q : Pred) (col : Nat) :
    conditionalNDV t (.and p q) col ≤ conditionalNDV t p col := by
  unfold conditionalNDV
  rw [filter_and_eq_filter_filter]
  exact conditionalNDV_le_base (t.filter (test p)) q col

theorem conditionalNDV_const_true (t : Table) (col : Nat) :
    conditionalNDV t (.const true) col = nonNullNDV t col := by
  unfold conditionalNDV
  have h : t.filter (test (.const true)) = t := by
    induction t with
    | nil => rfl
    | cons r rs ih => simp [test, Pred.eval, Truth.accept, ih]
  rw [h]

theorem conditionalNDV_const_false (t : Table) (col : Nat) :
    conditionalNDV t (.const false) col = 0 := by
  unfold conditionalNDV
  have h : t.filter (test (.const false)) = [] := by
    induction t with
    | nil => rfl
    | cons r rs ih => simp [test, Pred.eval, Truth.accept, ih]
  rw [h]
  rfl

theorem collectConditionalNDV_retentionBp_le (t : Table) (p : Pred) (col epoch : Nat) :
    (collectConditionalNDV t p col epoch).retentionBp ≤ 10000 := by
  unfold collectConditionalNDV
  dsimp only
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem collectConditionalNDV_interval_sound (t : Table) (p : Pred) (col epoch : Nat) :
    let s := collectConditionalNDV t p col epoch
    s.interval.WF ∧ s.interval.Contains (conditionalNDV t p col) := by
  dsimp only [collectConditionalNDV, ConditionalNDVStats.interval, StatProvenance.isExactFresh]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩

/-!
## #16 Functional Dependency Strength
-/

structure FDStrength where
  det : Nat
  dep : Nat
  nonNullPairs : Nat
  detNDV : Nat
  jointNDV : Nat
  degreeBp : Nat
  ndvCollapseBp : Nat
  exact : Bool
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect functional dependency strength summary for `det → dep` on `t`. -/
def collectFDStrength (t : Table) (det dep : Nat) (epoch : Nat := 0) : FDStrength :=
  let pairs := nonNullTuples t [det, dep]
  let detNdv := nonNullNDV t det
  let jointNdv := compositeNDV t [det, dep]
  let deg := fdDegreeBp t det dep
  { det := det
    dep := dep
    nonNullPairs := pairs.length
    detNDV := detNdv
    jointNDV := jointNdv
    degreeBp := deg
    ndvCollapseBp := if jointNdv = 0 then 10000 else min 10000 ((detNdv * 10000) / jointNdv)
    exact := deg == 10000
    provenance := { method := .exact, epoch := epoch, stale := false } }

private theorem sum_filter_partition {α β : Type} [DecidableEq β]
    (key : α → β) (val : α → Nat) (xs : List α) (ks : List β)
    (hnd : ks.Nodup) (hcov : ∀ x ∈ xs, key x ∈ ks) :
    (ks.map fun k => ((xs.filter fun x => decide (key x = k)).map val).sum).sum =
      (xs.map val).sum := by
  induction xs with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil]
    clear hnd hcov
    induction ks with
    | nil => rfl
    | cons k rest ih => simp [ih]
  | cons a rest ih =>
    have ha : key a ∈ ks := hcov a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, key x ∈ ks := fun x hx => hcov x (List.mem_cons_of_mem _ hx)
    have hstep :
        (ks.map fun k => (((a :: rest).filter fun x => decide (key x = k)).map val).sum).sum =
        val a + (ks.map fun k => ((rest.filter fun x => decide (key x = k)).map val).sum).sum := by
      clear ih hcov hrest
      induction ks with
      | nil => simp at ha
      | cons k ks' ihk =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hka : key a = k
        · have hnotmem : key a ∉ ks' := hka ▸ hnd.1
          have htail :
              (ks'.map fun k' => ((if decide (k = k') = true then a :: rest.filter fun x => decide (key x = k') else rest.filter fun x => decide (key x = k')).map val).sum).sum =
              (ks'.map fun k' => ((rest.filter fun x => decide (key x = k')).map val).sum).sum := by
            congr 1
            apply List.map_congr_left
            intro k' hk'
            have hne : k ≠ k' := fun h => hnd.1 (h ▸ hk')
            simp [hne]
          simp only [hka, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, htail]
          omega
        · have hamem : key a ∈ ks' := by
            rcases List.mem_cons.mp ha with h | h
            · exact absurd h hka
            · exact h
          simp only [hka, decide_false, Bool.false_eq_true, ↓reduceIte]
          have ihk' := ihk hnd.2 hamem
          simp only [List.filter_cons] at ihk'
          rw [ihk']
          omega
    rw [hstep, ih hrest]
    simp

private theorem maxFreq_le_sum_map (freqs : List (Row × Nat)) :
    maxFreq freqs ≤ (freqs.map Prod.snd).sum := by
  simpa [freqSum] using maxFreq_le_freqSum freqs

private theorem sum_map_le_sum_map {α : Type} (f g : α → Nat) (xs : List α)
    (hle : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle a (List.mem_cons_self ..))
      (ih fun x hx => hle x (List.mem_cons_of_mem _ hx))

/-- Functional dependency degree in basis points is always bounded by `10000`. -/
theorem fdDegreeBp_le_10000 (t : Table) (det dep : Nat) :
    fdDegreeBp t det dep ≤ 10000 := by
  unfold fdDegreeBp
  dsimp only
  split
  · exact le_rfl
  · rename_i hne
    have hpos : 0 < (nonNullTuples t [det, dep]).length := by
      cases hp : nonNullTuples t [det, dep] with
      | nil => simp [hp] at hne
      | cons _ _ => simp
    set freqs := buildFreqTable (nonNullTuples t [det, dep])
    set detKeys := (freqs.map fun p => Row.atCol p.1 0).dedup
    have hle1 :
        (detKeys.map fun k => maxFreq (freqs.filter fun p => decide (Row.atCol p.1 0 = k))).sum ≤
        (detKeys.map fun k => ((freqs.filter fun p => decide (Row.atCol p.1 0 = k)).map Prod.snd).sum).sum :=
      sum_map_le_sum_map _ _ detKeys fun k _ => maxFreq_le_sum_map _
    have hpart :
        (detKeys.map fun k => ((freqs.filter fun p => decide (Row.atCol p.1 0 = k)).map Prod.snd).sum).sum =
        (freqs.map Prod.snd).sum := by
      apply sum_filter_partition (fun p : Row × Nat => Row.atCol p.1 0) Prod.snd freqs detKeys
        (List.nodup_dedup _)
      intro p hp
      rw [List.mem_dedup]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hsum : (freqs.map Prod.snd).sum = (nonNullTuples t [det, dep]).length := by
      simpa [freqSum] using freqSum_buildFreqTable (nonNullTuples t [det, dep])
    have hle :
        (detKeys.map fun k => maxFreq (freqs.filter fun p => decide (Row.atCol p.1 0 = k))).sum ≤
        (nonNullTuples t [det, dep]).length := by
      omega
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right 10000 hle)

private theorem maxFreq_eq_sum_of_len_le_one (xs : List (Row × Nat)) (hlen : xs.length ≤ 1) :
    maxFreq xs = (xs.map Prod.snd).sum := by
  cases xs with
  | nil => simp [maxFreq]
  | cons a rest =>
    cases rest with
    | nil => simp [maxFreq]
    | cons _ _ => simp at hlen

private theorem filter_len_le_one_of_eq {α : Type} {xs : List α}
    (hnd : xs.Nodup) (p : α → Bool)
    (heq : ∀ a ∈ xs, p a = true → ∀ b ∈ xs, p b = true → a = b) :
    (xs.filter p).length ≤ 1 := by
  have hndf : (xs.filter p).Nodup := hnd.filter p
  cases hf : xs.filter p with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [hf] at hndf
      simp only [List.nodup_cons] at hndf
      have ha : a ∈ xs.filter p := hf ▸ List.mem_cons_self ..
      have hb : b ∈ xs.filter p := hf ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
      rcases List.mem_filter.mp ha with ⟨hax, hap⟩
      rcases List.mem_filter.mp hb with ⟨hbx, hbp⟩
      have hab : a = b := heq a hax hap b hbx hbp
      exact absurd (hab ▸ List.mem_cons_self ..) hndf.1

/-- An exact functional dependency `det → dep` achieves the maximum degree `10000` bp. -/
theorem fdDegreeBp_of_exactFD {t : Table} {det dep : Nat} (hfd : ExactFD t det dep) :
    fdDegreeBp t det dep = 10000 := by
  unfold fdDegreeBp
  dsimp only
  split
  · rfl
  · rename_i hne
    have hpos : 0 < (nonNullTuples t [det, dep]).length := by
      cases hp : nonNullTuples t [det, dep] with
      | nil => simp [hp] at hne
      | cons _ _ => simp
    set pairs := nonNullTuples t [det, dep]
    set freqs := buildFreqTable pairs
    set detKeys := (freqs.map fun p => Row.atCol p.1 0).dedup
    have hnodup_keys : (freqs.map Prod.fst).Nodup := buildFreqTable_nodup_keys pairs
    have hnodup_freqs : freqs.Nodup := List.Nodup.of_map Prod.fst hnodup_keys
    have heq_map :
        detKeys.map (fun k => maxFreq (freqs.filter fun p => decide (Row.atCol p.1 0 = k))) =
        detKeys.map (fun k => ((freqs.filter fun p => decide (Row.atCol p.1 0 = k)).map Prod.snd).sum) := by
      apply List.map_congr_left
      intro k _
      apply maxFreq_eq_sum_of_len_le_one
      apply filter_len_le_one_of_eq hnodup_freqs
      intro a ha hpa b hb hpb
      have ha_k : Row.atCol a.1 0 = k := of_decide_eq_true hpa
      have hb_k : Row.atCol b.1 0 = k := of_decide_eq_true hpb
      have ha_mem : a.1 ∈ pairs := by
        have hm : a.1 ∈ freqs.map Prod.fst := List.mem_map.mpr ⟨a, ha, rfl⟩
        exact (mem_keys_buildFreqTable pairs a.1).mp hm
      have hb_mem : b.1 ∈ pairs := by
        have hm : b.1 ∈ freqs.map Prod.fst := List.mem_map.mpr ⟨b, hb, rfl⟩
        exact (mem_keys_buildFreqTable pairs b.1).mp hm
      rcases List.mem_filter.mp ha_mem with ⟨hma, halla⟩
      rcases List.mem_map.mp hma with ⟨r1, hr1, hr1_eq⟩
      rcases List.mem_filter.mp hb_mem with ⟨hmb, hallb⟩
      rcases List.mem_map.mp hmb with ⟨r2, hr2, hr2_eq⟩
      have halla' : Row.atCol r1 det ≠ .null ∧ Row.atCol r1 dep ≠ .null := by
        have h1 : (Row.atCol r1 det != .null) = true :=
          List.all_eq_true.mp halla (Row.atCol r1 det) (by rw [← hr1_eq]; exact List.mem_cons_self ..)
        have h2 : (Row.atCol r1 dep != .null) = true :=
          List.all_eq_true.mp halla (Row.atCol r1 dep) (by rw [← hr1_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2⟩
      have hallb' : Row.atCol r2 det ≠ .null ∧ Row.atCol r2 dep ≠ .null := by
        have h1 : (Row.atCol r2 det != .null) = true :=
          List.all_eq_true.mp hallb (Row.atCol r2 det) (by rw [← hr2_eq]; exact List.mem_cons_self ..)
        have h2 : (Row.atCol r2 dep != .null) = true :=
          List.all_eq_true.mp hallb (Row.atCol r2 dep) (by rw [← hr2_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2⟩
      have hdet_eq : Row.atCol r1 det = Row.atCol r2 det := by
        have h1 : Row.atCol a.1 0 = Row.atCol r1 det := by rw [← hr1_eq]; rfl
        have h2 : Row.atCol b.1 0 = Row.atCol r2 det := by rw [← hr2_eq]; rfl
        rw [← h1, ← h2, ha_k, hb_k]
      have hdep_eq := hfd r1 hr1 r2 hr2 halla'.1 halla'.2 hallb'.1 hallb'.2 hdet_eq
      have hfst : a.1 = b.1 := by
        rw [← hr1_eq, ← hr2_eq]
        change [Row.atCol r1 det, Row.atCol r1 dep] = [Row.atCol r2 det, Row.atCol r2 dep]
        rw [hdet_eq, hdep_eq]
      have hsnd : a.2 = b.2 := by
        have h1 := freqLookup_of_mem_nodup hnodup_keys ha
        have h2 := freqLookup_of_mem_nodup hnodup_keys hb
        rw [← h1, ← h2, hfst]
      exact Prod.ext hfst hsnd
    rw [heq_map]
    have hpart :
        (detKeys.map fun k => ((freqs.filter fun p => decide (Row.atCol p.1 0 = k)).map Prod.snd).sum).sum =
        (freqs.map Prod.snd).sum := by
      apply sum_filter_partition (fun p : Row × Nat => Row.atCol p.1 0) Prod.snd freqs detKeys
        (List.nodup_dedup _)
      intro p hp
      rw [List.mem_dedup]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hpart]
    have hsum : (freqs.map Prod.snd).sum = pairs.length := by
      simpa [freqSum] using freqSum_buildFreqTable pairs
    rw [hsum, Nat.mul_div_right _ hpos]

theorem fdDegreeBp_self (t : Table) (col : Nat) :
    fdDegreeBp t col col = 10000 :=
  fdDegreeBp_of_exactFD fun _ _ _ _ _ _ _ _ h => h

theorem collectFDStrength_ndvCollapseBp_le (t : Table) (det dep epoch : Nat) :
    (collectFDStrength t det dep epoch).ndvCollapseBp ≤ 10000 := by
  unfold collectFDStrength
  dsimp only
  split
  · exact le_rfl
  · exact Nat.min_le_left _ _

theorem collectFDStrength_exact_of_exactFD {t : Table} {det dep epoch : Nat}
    (hfd : ExactFD t det dep) :
    (collectFDStrength t det dep epoch).exact = true ∧
    (collectFDStrength t det dep epoch).jointNDV ≤ (collectFDStrength t det dep epoch).detNDV := by
  unfold collectFDStrength
  dsimp only
  rw [fdDegreeBp_of_exactFD hfd]
  exact ⟨by decide, compositeNDV_le_det_of_exactFD hfd⟩

/-!
## #17 Mutual Information / Statistical Dependence Bound
-/

/-- Exact `⌈log₂ n⌉` in `Nat`, used as an integer upper bound on entropy and mutual information. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Exact integer L1 dependence numerator `∑_{x,y} |N·f(x,y) - f1(x)·f2(y)|` over the observed
domains of columns `c1` and `c2` (including NULL as a category). -/
def l1DependenceNum (t : Table) (c1 c2 : Nat) : Nat :=
  let n := t.length
  let dom1 := (columnCells t c1).dedup
  let dom2 := (columnCells t c2).dedup
  let pairs := t.map fun r => (Row.atCol r c1, Row.atCol r c2)
  (dom1.map fun x =>
    let f1 := (columnCells t c1).count x
    (dom2.map fun y =>
      let f2 := (columnCells t c2).count y
      let f12 := pairs.count (x, y)
      Int.natAbs ((n * f12 : Int) - (f1 * f2 : Int))).sum).sum

/-- Exact Total Variation (L1) statistical dependence distance in `[0, 1]`:
`TV(P_{X,Y}, P_X ⊗ P_Y) = (1 / 2N²) ∑_{x,y} |N·f(x,y) - f1(x)·f2(y)|`. -/
def tvDistance (t : Table) (c1 c2 : Nat) : ℚ :=
  if t.length = 0 then 0
  else (l1DependenceNum t c1 c2 : ℚ) / (2 * (t.length : ℚ) * (t.length : ℚ))

structure DependenceBound where
  col1 : Nat
  col2 : Nat
  rowCount : Nat
  tvDistance : ℚ
  miUpperBits : Nat
  informationBits : Option Float
  predictiveAccuracy : Option ℚ
  provenance : StatProvenance := {}

/-- Collect statistical dependence bounds combining exact L1/TV distance, `⌈log₂(min NDV)⌉`
mutual-information upper bound, and `Relationships.dependence`. -/
def collectDependenceBound (t : Table) (c1 c2 : Nat) (epoch : Nat := 0) : DependenceBound :=
  let dep := dependence t c1 c2
  let d1 := (columnCells t c1).dedup.length
  let d2 := (columnCells t c2).dedup.length
  { col1 := c1
    col2 := c2
    rowCount := t.length
    tvDistance := tvDistance t c1 c2
    miUpperBits := ceilLog2 (min d1 d2)
    informationBits := dep.informationBits
    predictiveAccuracy := dep.predictiveAccuracy
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Fréchet-Hoeffding certified interval for conjunctive equality `c1 = v1 ∧ c2 = v2` using
only single-column distributions (no joint histogram required). -/
def frechetConjEqInterval (d1 d2 : ColumnDistribution) (v1 v2 : Cell) : CardInterval :=
  if v1 = .null ∨ v2 = .null then CardInterval.exact 0
  else
    let f1 := freqLookup d1.frequencies v1
    let f2 := freqLookup d2.frequencies v2
    let lo := (f1 + f2) - d1.rowCount
    let hi := min f1 f2
    let est := independenceConjEqEstimate d1 d2 v1 v2
    CardInterval.ofBounds lo est hi

private theorem sum_count_dedup {α : Type} [DecidableEq α] (xs : List α) :
    (xs.dedup.map fun x => xs.count x).sum = xs.length := by
  have h1 := freqSum_buildFreqTable xs
  unfold freqSum at h1
  have hsub : ∀ x ∈ xs.dedup, x ∈ (buildFreqTable xs).map Prod.fst := by
    intro x hx
    rw [mem_keys_buildFreqTable]
    exact List.mem_dedup.mp hx
  have hsub' : ∀ x ∈ (buildFreqTable xs).map Prod.fst, x ∈ xs.dedup := by
    intro x hx
    rw [List.mem_dedup]
    exact (mem_keys_buildFreqTable xs x).mp hx
  have hcount : ∀ p ∈ buildFreqTable xs, p.2 = xs.count p.1 := by
    intro p hp
    have hnd := buildFreqTable_nodup_keys xs
    rw [← freqLookup_of_mem_nodup hnd hp, freqLookup_buildFreqTable]
  have hperm : xs.dedup.Perm ((buildFreqTable xs).map Prod.fst) :=
    (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (buildFreqTable_nodup_keys xs)).mpr
      fun x => ⟨fun h => hsub x h, fun h => hsub' x h⟩
  have hsum_perm :
      (xs.dedup.map fun x => xs.count x).sum =
      (((buildFreqTable xs).map Prod.fst).map fun x => xs.count x).sum :=
    (hperm.map _).sum_eq
  rw [hsum_perm, List.map_map]
  have hmap_eq :
      (buildFreqTable xs).map ((fun x => xs.count x) ∘ Prod.fst) =
      (buildFreqTable xs).map Prod.snd := by
    apply List.map_congr_left
    intro p hp
    exact (hcount p hp).symm
  rw [hmap_eq, h1]

private theorem sum_count_pairs_dedup {α β : Type} [DecidableEq α] [DecidableEq β]
    (ps : List (α × β)) :
    ((ps.map Prod.fst).dedup.map fun x =>
      ((ps.map Prod.snd).dedup.map fun y => ps.count (x, y)).sum).sum = ps.length := by
  set u1 := (ps.map Prod.fst).dedup
  set u2 := (ps.map Prod.snd).dedup
  have hrow : ∀ x : α,
      (u2.map fun y => ps.count (x, y)).sum = (ps.map Prod.fst).count x := by
    intro x
    have hgen : ∀ (ys : List β), ys.Nodup → (∀ p ∈ ps, p.1 = x → p.2 ∈ ys) →
        (ys.map fun y => ps.count (x, y)).sum = (ps.map Prod.fst).count x := by
      intro ys hnd hcov
      induction ps with
      | nil =>
        simp only [List.count_nil, List.map_nil]
        clear hnd hcov
        induction ys with
        | nil => rfl
        | cons y rest ih => simp [ih]
      | cons p rest ih =>
        simp only [List.map_cons, List.count_cons, beq_iff_eq]
        by_cases hpx : p.1 = x
        · have hpy : p.2 ∈ ys := hcov p (List.mem_cons_self ..) hpx
          have hstep :
              (ys.map fun y => rest.count (x, y) + if (p == (x, y)) then 1 else 0).sum =
              1 + (ys.map fun y => rest.count (x, y)).sum := by
            clear ih hcov
            induction ys with
            | nil => simp at hpy
            | cons y resty ihy =>
              simp only [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              by_cases hy : p.2 = y
              · have hp_eq : p = (x, y) := Prod.ext hpx hy
                have hnot : p.2 ∉ resty := hy ▸ hnd.1
                have htail :
                    (resty.map fun y' => rest.count (x, y') + if (p == (x, y')) then 1 else 0).sum =
                    (resty.map fun y' => rest.count (x, y')).sum := by
                  congr 1
                  apply List.map_congr_left
                  intro y' hy'
                  have hne : p ≠ (x, y') := fun h => hnot (by rw [h]; exact hy')
                  simp [hne]
                simp only [hp_eq, beq_self_eq_true, ↓reduceIte] at htail ⊢
                rw [htail]
                omega
              · have hp_ne : p ≠ (x, y) := fun h => hy (by rw [h])
                have hpy' : p.2 ∈ resty := by
                  rcases List.mem_cons.mp hpy with h | h
                  · exact absurd h hy
                  · exact h
                simp only [beq_iff_eq, hp_ne, ↓reduceIte, Nat.add_zero]
                have ihy' := ihy hnd.2 hpy'
                simp only [beq_iff_eq] at ihy'
                rw [ihy']
                omega
          have hstep' :
              (ys.map fun y => (p :: rest).count (x, y)).sum =
              1 + (ys.map fun y => rest.count (x, y)).sum := by
            have hconv : (ys.map fun y => (p :: rest).count (x, y)) =
                (ys.map fun y => rest.count (x, y) + if (p == (x, y)) then 1 else 0) := by
              apply List.map_congr_left
              intro y _
              simp only [List.count_cons]
            rw [hconv, hstep]
          have hmap_eq : (ys.map fun y => rest.count (x, y) + if p = (x, y) then 1 else 0) =
              (ys.map fun y => (p :: rest).count (x, y)) := by
            apply List.map_congr_left
            intro y _
            simp only [List.count_cons]
            by_cases he : p = (x, y)
            · subst he; simp
            · have he' : (x, y) ≠ p := fun h => he h.symm
              simp [he, he']
          simp only [List.count_cons, List.map_cons, hpx, ↓reduceIte]
          rw [hmap_eq, hstep', ih fun q hq => hcov q (List.mem_cons_of_mem _ hq)]
          omega
        · have hstep :
              (ys.map fun y => (p :: rest).count (x, y)).sum =
              (ys.map fun y => rest.count (x, y)).sum := by
            congr 1
            apply List.map_congr_left
            intro y _
            have hne : p ≠ (x, y) := fun h => hpx (by rw [h])
            simp [List.count_cons, beq_iff_eq, hne]
          simp only [List.count_cons, List.map_cons, hpx, ↓reduceIte]
          have hmap_eq : (ys.map fun y => rest.count (x, y) + if p = (x, y) then 1 else 0) =
              (ys.map fun y => (p :: rest).count (x, y)) := by
            apply List.map_congr_left
            intro y _
            simp only [List.count_cons]
            by_cases he : p = (x, y)
            · subst he; simp
            · have he' : (x, y) ≠ p := fun h => he h.symm
              simp [he, he']
          rw [hmap_eq, hstep, ih fun q hq => hcov q (List.mem_cons_of_mem _ hq)]
          simp
    apply hgen u2 (List.nodup_dedup _)
    intro p hp _
    rw [List.mem_dedup]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hmap : (u1.map fun x => (u2.map fun y => ps.count (x, y)).sum) =
      u1.map fun x => (ps.map Prod.fst).count x :=
    List.map_congr_left fun x _ => hrow x
  rw [hmap, sum_count_dedup, List.length_map]

private theorem sum_map_const_mul {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem natAbs_sub_le_add (a b : Nat) :
    Int.natAbs ((a : Int) - (b : Int)) ≤ a + b := by
  omega

/-- Exact upper bound: `l1DependenceNum t c1 c2 ≤ 2 * t.length * t.length`. -/
theorem l1DependenceNum_le (t : Table) (c1 c2 : Nat) :
    l1DependenceNum t c1 c2 ≤ 2 * t.length * t.length := by
  unfold l1DependenceNum
  dsimp only
  set n := t.length
  set dom1 := (columnCells t c1).dedup
  set dom2 := (columnCells t c2).dedup
  set pairs := t.map fun r => (Row.atCol r c1, Row.atCol r c2)
  have hle_inner :
      (dom1.map fun x =>
        (dom2.map fun y =>
          Int.natAbs ((n * pairs.count (x, y) : Int) -
            ((columnCells t c1).count x * (columnCells t c2).count y : Int))).sum).sum ≤
      (dom1.map fun x =>
        (dom2.map fun y =>
          n * pairs.count (x, y) +
          (columnCells t c1).count x * (columnCells t c2).count y).sum).sum := by
    apply sum_map_le_sum_map
    intro x _
    apply sum_map_le_sum_map
    intro y _
    simpa [Nat.cast_mul] using
      natAbs_sub_le_add (n * pairs.count (x, y))
        ((columnCells t c1).count x * (columnCells t c2).count y)
  have hsplit :
      (dom1.map fun x =>
        (dom2.map fun y =>
          n * pairs.count (x, y) +
          (columnCells t c1).count x * (columnCells t c2).count y).sum).sum =
      (dom1.map fun x => (dom2.map fun y => n * pairs.count (x, y)).sum).sum +
      (dom1.map fun x => (dom2.map fun y => (columnCells t c1).count x * (columnCells t c2).count y).sum).sum := by
    have h1 : ∀ x,
        (dom2.map fun y =>
          n * pairs.count (x, y) +
          (columnCells t c1).count x * (columnCells t c2).count y).sum =
        (dom2.map fun y => n * pairs.count (x, y)).sum +
        (dom2.map fun y => (columnCells t c1).count x * (columnCells t c2).count y).sum :=
      fun x => sum_map_add _ _ dom2
    simp only [h1]
    exact sum_map_add _ _ dom1
  have hp1 : pairs.map Prod.fst = columnCells t c1 := by
    unfold pairs columnCells
    rw [List.map_map]; rfl
  have hp2 : pairs.map Prod.snd = columnCells t c2 := by
    unfold pairs columnCells
    rw [List.map_map]; rfl
  have hterm1 :
      (dom1.map fun x => (dom2.map fun y => n * pairs.count (x, y)).sum).sum = n * n := by
    have hinner : ∀ x, (dom2.map fun y => n * pairs.count (x, y)).sum =
        n * (dom2.map fun y => pairs.count (x, y)).sum :=
      fun x => sum_map_const_mul n _ dom2
    simp only [hinner]
    rw [sum_map_const_mul]
    have hsum := sum_count_pairs_dedup pairs
    rw [hp1, hp2] at hsum
    have hplen : pairs.length = n := List.length_map ..
    rw [hsum, hplen]
  have hterm2 :
      (dom1.map fun x => (dom2.map fun y => (columnCells t c1).count x * (columnCells t c2).count y).sum).sum = n * n := by
    have hsum2 : (dom2.map fun y => (columnCells t c2).count y).sum = n := by
      rw [sum_count_dedup]; exact List.length_map ..
    have hsum1 : (dom1.map fun x => (columnCells t c1).count x).sum = n := by
      rw [sum_count_dedup]; exact List.length_map ..
    have hinner : ∀ x,
        (dom2.map fun y => (columnCells t c1).count x * (columnCells t c2).count y).sum =
        (columnCells t c1).count x * n := by
      intro x
      rw [sum_map_const_mul, hsum2]
    simp only [hinner]
    have hcomm :
        (dom1.map fun x => (columnCells t c1).count x * n).sum =
        (dom1.map fun x => n * (columnCells t c1).count x).sum := by
      congr 1; apply List.map_congr_left; intro x _; exact Nat.mul_comm _ _
    rw [hcomm, sum_map_const_mul, hsum1]
  have : 2 * n * n = n * n + n * n := by rw [Nat.mul_assoc, Nat.two_mul]
  omega

/-- Total variation statistical dependence distance always lies in `[0, 1]`. -/
theorem tvDistance_bounds (t : Table) (c1 c2 : Nat) :
    0 ≤ tvDistance t c1 c2 ∧ tvDistance t c1 c2 ≤ 1 := by
  unfold tvDistance
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · rename_i hne
    have hpos_nat : 0 < t.length := Nat.pos_of_ne_zero hne
    have hpos : (0 : ℚ) < (t.length : ℚ) := Nat.cast_pos.mpr hpos_nat
    have hden_pos : (0 : ℚ) < 2 * (t.length : ℚ) * (t.length : ℚ) :=
      mul_pos (mul_pos (by decide) hpos) hpos
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
    · rw [div_le_one₀ hden_pos]
      have hle : (l1DependenceNum t c1 c2 : ℚ) ≤ ((2 * t.length * t.length : Nat) : ℚ) :=
        Nat.cast_le.mpr (l1DependenceNum_le t c1 c2)
      simpa [Nat.cast_mul] using hle

/-- Independent columns have zero total-variation dependence distance. -/
theorem tvDistance_eq_zero_of_independent (t : Table) (c1 c2 : Nat)
    (hind : ∀ x y : Cell,
      t.length * (t.map fun r => (Row.atCol r c1, Row.atCol r c2)).count (x, y) =
      (columnCells t c1).count x * (columnCells t c2).count y) :
    tvDistance t c1 c2 = 0 := by
  unfold tvDistance
  split
  · rfl
  · have hzero : l1DependenceNum t c1 c2 = 0 := by
      unfold l1DependenceNum
      dsimp only
      have hinner : ∀ x,
          ((columnCells t c2).dedup.map fun y =>
            Int.natAbs ((t.length * (t.map fun r => (Row.atCol r c1, Row.atCol r c2)).count (x, y) : Int) -
              ((columnCells t c1).count x * (columnCells t c2).count y : Int))).sum = 0 := by
        intro x
        have hzero_list :
            ((columnCells t c2).dedup.map fun y =>
              Int.natAbs ((t.length * (t.map fun r => (Row.atCol r c1, Row.atCol r c2)).count (x, y) : Int) -
                ((columnCells t c1).count x * (columnCells t c2).count y : Int))) =
            ((columnCells t c2).dedup.map fun _ => 0) := by
          apply List.map_congr_left
          intro y _
          have h := hind x y
          have hint : (t.length * (t.map fun r => (Row.atCol r c1, Row.atCol r c2)).count (x, y) : Int) =
              ((columnCells t c1).count x * (columnCells t c2).count y : Int) := by
            exact_mod_cast h
          rw [hint, sub_self]; rfl
        rw [hzero_list]
        induction (columnCells t c2).dedup with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp only [hinner]
      induction (columnCells t c1).dedup with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp [hzero]

private theorem filter_conj_bounds (t : Table) (p q : Pred) :
    (t.filter (test p)).length + (t.filter (test q)).length - t.length ≤
      (t.filter (test (.and p q))).length ∧
    (t.filter (test (.and p q))).length ≤
      min (t.filter (test p)).length (t.filter (test q)).length := by
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons, test_and, List.length_cons]
    cases hp : test p r <;> cases hq : test q r <;> simp <;> omega

/-- Fréchet-Hoeffding conjunctive equality interval is always sound for exact single-column
distributions (without requiring any joint histogram or independence assumption). -/
theorem frechetConjEqInterval_sound
    (t : Table) (c1 c2 numBuckets mcvLimit epoch : Nat) (v1 v2 : Cell) :
    let d1 := collectColumnDistribution t c1 numBuckets mcvLimit epoch
    let d2 := collectColumnDistribution t c2 numBuckets mcvLimit epoch
    let iv := frechetConjEqInterval d1 d2 v1 v2
    iv.WF ∧
    iv.Contains (t.filter (test (.and (.eq (.col c1) (.lit v1)) (.eq (.col c2) (.lit v2))))).length := by
  dsimp only [collectColumnDistribution, frechetConjEqInterval]
  by_cases hnull : v1 = .null ∨ v2 = .null
  · simp only [hnull, ↓reduceIte]
    rw [filter_conjEq_length]
    simp only [hnull, ↓reduceIte]
    exact ⟨CardInterval.exact_wf 0, CardInterval.exact_contains 0⟩
  · simp only [hnull, ↓reduceIte]
    refine ⟨CardInterval.ofBounds_wf _ _ _, ?_⟩
    have hb := filter_conj_bounds t (.eq (.col c1) (.lit v1)) (.eq (.col c2) (.lit v2))
    rw [filter_eq_length, filter_eq_length] at hb
    exact CardInterval.ofBounds_contains hb.1 hb.2

/-!
## #18 Range Overlap Distributions
-/

structure NumericInterval where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def NumericInterval.WF (r : NumericInterval) : Prop :=
  r.lo ≤ r.hi

/-- Exact intersection of two numeric ranges, or `none` if disjoint. -/
def rangeOverlap (a b : NumericInterval) : Option NumericInterval :=
  let lo := max a.lo b.lo
  let hi := min a.hi b.hi
  if lo ≤ hi then some ⟨lo, hi⟩ else none

/-- Fraction of range `a` covered by its overlap with `b`, in `[0, 1]`. -/
def rangeOverlapFraction (a b : NumericInterval) : ℚ :=
  match rangeOverlap a b with
  | none => 0
  | some o =>
    if a.lo = a.hi then 1
    else (o.hi - o.lo) / (a.hi - a.lo)

structure RangeOverlapStats where
  leftRange : Option NumericInterval
  rightRange : Option NumericInterval
  overlapRange : Option NumericInterval
  leftRowsInOverlap : Nat
  rightRowsInOverlap : Nat
  leftCoverage : Option ℚ
  rightCoverage : Option ℚ
  overlapFraction : ℚ
  disjoint : Bool
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

private def tableNumericInterval? (t : Table) (col : Nat) : Option NumericInterval := do
  let lo ← lowerNum? t col
  let hi ← upperNum? t col
  pure ⟨lo, hi⟩

/-- Collect range overlap statistics between `l.i` and `r.j`, reusing `rangeCoverage`. -/
def collectRangeOverlap (l r : Table) (i j : Nat) (epoch : Nat := 0) : RangeOverlapStats :=
  let lr := tableNumericInterval? l i
  let rr := tableNumericInterval? r j
  let ov := do
    let a ← lr
    let b ← rr
    rangeOverlap a b
  let inOv (vals : List ℚ) : Nat :=
    match ov with
    | none => 0
    | some o => (vals.filter fun q => decide (o.lo ≤ q ∧ q ≤ o.hi)).length
  let frac :=
    match lr, rr with
    | some a, some b => rangeOverlapFraction a b
    | _, _ => 0
  { leftRange := lr
    rightRange := rr
    overlapRange := ov
    leftRowsInOverlap := inOv (numericValues l i)
    rightRowsInOverlap := inOv (numericValues r j)
    leftCoverage := rangeCoverage l r i j
    rightCoverage := rangeCoverage r l j i
    overlapFraction := frac
    disjoint := ov.isNone
    provenance := { method := .exact, epoch := epoch, stale := false } }

theorem rangeOverlap_wf {a b o : NumericInterval} (h : rangeOverlap a b = some o) : o.WF := by
  unfold rangeOverlap at h
  dsimp only at h
  split at h
  · cases h
    assumption
  · cases h

theorem rangeOverlap_symm (a b : NumericInterval) : rangeOverlap a b = rangeOverlap b a := by
  unfold rangeOverlap
  simp only [max_comm, min_comm]

theorem rangeOverlap_contains_iff {a b o : NumericInterval} (h : rangeOverlap a b = some o) (q : ℚ) :
    (o.lo ≤ q ∧ q ≤ o.hi) ↔ (a.lo ≤ q ∧ q ≤ a.hi) ∧ (b.lo ≤ q ∧ q ≤ b.hi) := by
  unfold rangeOverlap at h
  dsimp only at h
  split at h
  · cases h
    simp only [max_le_iff, le_min_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩,
           fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩⟩
  · cases h

theorem rangeOverlapFraction_bounds {a b : NumericInterval} (ha : a.WF) :
    0 ≤ rangeOverlapFraction a b ∧ rangeOverlapFraction a b ≤ 1 := by
  unfold rangeOverlapFraction
  cases hov : rangeOverlap a b with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some o =>
    dsimp only
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · rename_i hne
      have hlt : a.lo < a.hi := lt_of_le_of_ne ha hne
      have hden : 0 < a.hi - a.lo := sub_pos.mpr hlt
      unfold rangeOverlap at hov
      dsimp only at hov
      split at hov
      · cases hov
        have hlo_ge : a.lo ≤ max a.lo b.lo := le_max_left _ _
        have hhi_le : min a.hi b.hi ≤ a.hi := min_le_left _ _
        have hnum_nonneg : 0 ≤ min a.hi b.hi - max a.lo b.lo := sub_nonneg.mpr (by assumption)
        have hnum_le : min a.hi b.hi - max a.lo b.lo ≤ a.hi - a.lo :=
          sub_le_sub hhi_le hlo_ge
        exact ⟨div_nonneg hnum_nonneg (le_of_lt hden), (div_le_one₀ hden).mpr hnum_le⟩
      · cases hov

theorem collectRangeOverlap_leftRows_le (l r : Table) (i j epoch : Nat) :
    (collectRangeOverlap l r i j epoch).leftRowsInOverlap ≤ (numericValues l i).length := by
  unfold collectRangeOverlap
  dsimp only
  cases (do let a ← tableNumericInterval? l i; let b ← tableNumericInterval? r j; rangeOverlap a b) with
  | none => exact Nat.zero_le _
  | some _ => exact List.length_filter_le _ _

/-- If the numeric ranges of `l.i` and `r.j` are disjoint, no numeric value appears in both
columns. -/
theorem disjoint_ranges_no_common_numeric {l r : Table} {i j epoch : Nat}
    (hdisj : (collectRangeOverlap l r i j epoch).disjoint = true)
    (q : ℚ) (hl : q ∈ numericValues l i) (hr : q ∈ numericValues r j) : False := by
  have hll : lowerNum? l i ≠ none := by
    intro hnone
    unfold lowerNum? at hnone
    cases hv : numericValues l i with
    | nil => rw [hv] at hl; cases hl
    | cons _ _ => simp [hv, List.min?] at hnone
  have hlu : upperNum? l i ≠ none := by
    intro hnone
    unfold upperNum? at hnone
    cases hv : numericValues l i with
    | nil => rw [hv] at hl; cases hl
    | cons _ _ => simp [hv, List.max?] at hnone
  have hrl : lowerNum? r j ≠ none := by
    intro hnone
    unfold lowerNum? at hnone
    cases hv : numericValues r j with
    | nil => rw [hv] at hr; cases hr
    | cons _ _ => simp [hv, List.min?] at hnone
  have hru : upperNum? r j ≠ none := by
    intro hnone
    unfold upperNum? at hnone
    cases hv : numericValues r j with
    | nil => rw [hv] at hr; cases hr
    | cons _ _ => simp [hv, List.max?] at hnone
  obtain ⟨llo, hllo⟩ := Option.ne_none_iff_exists'.mp hll
  obtain ⟨lhi, hlhi⟩ := Option.ne_none_iff_exists'.mp hlu
  obtain ⟨rlo, hrlo⟩ := Option.ne_none_iff_exists'.mp hrl
  obtain ⟨rhi, hrhi⟩ := Option.ne_none_iff_exists'.mp hru
  have hq1 : llo ≤ q := lowerNum_le hllo q hl
  have hq2 : q ≤ lhi := upperNum_ge hlhi q hl
  have hq3 : rlo ≤ q := lowerNum_le hrlo q hr
  have hq4 : q ≤ rhi := upperNum_ge hrhi q hr
  have hle : max llo rlo ≤ min lhi rhi :=
    le_trans (max_le hq1 hq3) (le_min hq2 hq4)
  unfold collectRangeOverlap tableNumericInterval? rangeOverlap at hdisj
  simp [hllo, hlhi, hrlo, hrhi, hle] at hdisj
  have hlt := hdisj (le_trans hq1 hq2) (le_trans hq3 hq2) (le_trans hq1 hq4)
  exact not_lt_of_ge (le_trans hq3 hq4) hlt

/-!
## #19 Correlated Null Distributions (Joint Null Patterns)
-/

structure JointNullDistribution where
  col1 : Nat
  col2 : Nat
  rowCount : Nat
  bothNonNull : Nat
  firstNullOnly : Nat
  secondNullOnly : Nat
  bothNull : Nat
  patterns : List ((Bool × Bool) × Nat)
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect the 2×2 joint null pattern distribution for `(c1, c2)`, reusing
`(dependence t c1 c2).nullPatterns`. -/
def collectJointNullDistribution (t : Table) (c1 c2 : Nat) (epoch : Nat := 0) :
    JointNullDistribution :=
  let pats := (dependence t c1 c2).nullPatterns
  { col1 := c1
    col2 := c2
    rowCount := t.length
    bothNonNull := freqLookup pats (false, false)
    firstNullOnly := freqLookup pats (true, false)
    secondNullOnly := freqLookup pats (false, true)
    bothNull := freqLookup pats (true, true)
    patterns := pats
    provenance := { method := .exact, epoch := epoch, stale := false } }

def JointNullDistribution.bothNullInterval (j : JointNullDistribution) : CardInterval :=
  if j.provenance.isExactFresh then CardInterval.exact j.bothNull
  else CardInterval.ofBounds 0 j.bothNull j.rowCount

def JointNullDistribution.bothNonNullInterval (j : JointNullDistribution) : CardInterval :=
  if j.provenance.isExactFresh then CardInterval.exact j.bothNonNull
  else CardInterval.ofBounds 0 j.bothNonNull j.rowCount

private theorem jointNull_counts (t : Table) (c1 c2 : Nat) :
    let ps := t.map fun r => (Row.atCol r c1 == .null, Row.atCol r c2 == .null)
    @List.count _ instBEqOfDecidableEq (false, false) ps +
      @List.count _ instBEqOfDecidableEq (true, false) ps +
      @List.count _ instBEqOfDecidableEq (false, true) ps +
      @List.count _ instBEqOfDecidableEq (true, true) ps = t.length ∧
    @List.count _ instBEqOfDecidableEq (true, false) ps +
      @List.count _ instBEqOfDecidableEq (true, true) ps = nullCount t c1 ∧
    @List.count _ instBEqOfDecidableEq (false, true) ps +
      @List.count _ instBEqOfDecidableEq (true, true) ps = nullCount t c2 ∧
    @List.count _ instBEqOfDecidableEq (false, false) ps = (nonNullTuples t [c1, c2]).length ∧
    @List.count _ instBEqOfDecidableEq (true, true) ps =
      (t.filter (test (.and (.isNull (.col c1)) (.isNull (.col c2))))).length := by
  induction t with
  | nil => simp [nullCount, columnCells, nonNullTuples]
  | cons r rs ih =>
    rcases ih with ⟨hpart, hm1, hm2, hnn, hbn⟩
    simp only [List.map_cons, List.count_cons, List.length_cons, nullCount, columnCells,
      nonNullTuples, rowTuple, List.filter_cons, test_and] at hpart hm1 hm2 hnn hbn ⊢
    have his1 : test (.isNull (.col c1)) r = (Row.atCol r c1 == .null) := by
      unfold test Pred.eval Expr.eval Truth.accept
      cases Row.atCol r c1 <;> rfl
    have his2 : test (.isNull (.col c2)) r = (Row.atCol r c2 == .null) := by
      unfold test Pred.eval Expr.eval Truth.accept
      cases Row.atCol r c2 <;> rfl
    rw [his1, his2]
    by_cases h1 : Row.atCol r c1 = .null <;> by_cases h2 : Row.atCol r c2 = .null <;>
      simp [h1, h2] at hpart hm1 hm2 hnn hbn ⊢ <;> omega

theorem collectJointNullDistribution_partition (t : Table) (c1 c2 epoch : Nat) :
    let j := collectJointNullDistribution t c1 c2 epoch
    j.bothNonNull + j.firstNullOnly + j.secondNullOnly + j.bothNull = t.length := by
  dsimp only [collectJointNullDistribution, dependence]
  simp only [freqLookup_buildFreqTable]
  exact (jointNull_counts t c1 c2).1

theorem collectJointNullDistribution_marginals (t : Table) (c1 c2 epoch : Nat) :
    let j := collectJointNullDistribution t c1 c2 epoch
    j.firstNullOnly + j.bothNull = nullCount t c1 ∧
    j.secondNullOnly + j.bothNull = nullCount t c2 := by
  dsimp only [collectJointNullDistribution, dependence]
  simp only [freqLookup_buildFreqTable]
  exact ⟨(jointNull_counts t c1 c2).2.1, (jointNull_counts t c1 c2).2.2.1⟩

theorem collectJointNullDistribution_bothNonNull_eq_nonNullTuples (t : Table) (c1 c2 epoch : Nat) :
    (collectJointNullDistribution t c1 c2 epoch).bothNonNull = (nonNullTuples t [c1, c2]).length := by
  dsimp only [collectJointNullDistribution, dependence]
  simp only [freqLookup_buildFreqTable]
  exact (jointNull_counts t c1 c2).2.2.2.1

theorem collectJointNullDistribution_bothNull_sound (t : Table) (c1 c2 epoch : Nat) :
    let j := collectJointNullDistribution t c1 c2 epoch
    j.bothNullInterval.WF ∧
    j.bothNullInterval.Contains
      (t.filter (test (.and (.isNull (.col c1)) (.isNull (.col c2))))).length := by
  dsimp only [collectJointNullDistribution, JointNullDistribution.bothNullInterval,
    StatProvenance.isExactFresh, dependence]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, freqLookup_buildFreqTable]
  have hbn : (@List.count (Bool × Bool) instBEqOfDecidableEq (true, true)
      (t.map fun r => (Row.atCol r c1 == .null, Row.atCol r c2 == .null))) =
      (t.filter (test (.and (.isNull (.col c1)) (.isNull (.col c2))))).length :=
    (jointNull_counts t c1 c2).2.2.2.2
  rw [hbn]
  exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩

theorem collectJointNullDistribution_frechet_bounds (t : Table) (c1 c2 epoch : Nat) :
    let j := collectJointNullDistribution t c1 c2 epoch
    nullCount t c1 + nullCount t c2 ≤ t.length + j.bothNull ∧
    j.bothNull ≤ min (nullCount t c1) (nullCount t c2) := by
  have hpart := collectJointNullDistribution_partition t c1 c2 epoch
  have hmarg := collectJointNullDistribution_marginals t c1 c2 epoch
  dsimp only at hpart hmarg ⊢
  omega

/-!
## #20 Expression-Level Distributions
-/

structure ExpressionDistribution where
  expr : Expr
  dist : ColumnDistribution
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect an exact `ColumnDistribution` for an arbitrary scalar expression `e` over `t`,
reusing `Relationships.expressionDistribution`. -/
def collectExpressionDistribution (t : Table) (e : Expr)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10) (epoch : Nat := 0) :
    ExpressionDistribution :=
  { expr := e
    dist := collectColumnDistribution (t.map fun r => [e.eval r]) 0 numBuckets mcvLimit epoch
    provenance := { method := .exact, epoch := epoch, stale := false } }

def ExpressionDistribution.filterEqInterval (ed : ExpressionDistribution) (v : Cell) : CardInterval :=
  ed.dist.filterEqInterval v

def ExpressionDistribution.filterIsNullInterval (ed : ExpressionDistribution) : CardInterval :=
  ed.dist.filterIsNullInterval

def ExpressionDistribution.filterGtInterval (ed : ExpressionDistribution) (c : ℚ) : CardInterval :=
  ed.dist.filterGtInterval c

def ExpressionDistribution.filterLtInterval (ed : ExpressionDistribution) (c : ℚ) : CardInterval :=
  ed.dist.filterLtInterval c

theorem collectExpressionDistribution_consistent (t : Table) (e : Expr)
    (numBuckets mcvLimit epoch : Nat) :
    (collectExpressionDistribution t e numBuckets mcvLimit epoch).dist.consistent = true :=
  collectColumnDistribution_consistent (t.map fun r => [e.eval r]) 0 numBuckets mcvLimit epoch

private theorem map_singleton_filter_eq (t : Table) (e : Expr) (v : Cell) :
    ((t.map fun r => [e.eval r]).filter (test (.eq (.col 0) (.lit v)))).length =
      (t.filter (test (.eq e (.lit v)))).length := by
  rw [List.filter_map, List.length_map]
  congr 1

private theorem map_singleton_filter_isNull (t : Table) (e : Expr) :
    ((t.map fun r => [e.eval r]).filter (test (.isNull (.col 0)))).length =
      (t.filter (test (.isNull e))).length := by
  rw [List.filter_map, List.length_map]
  congr 1

private theorem map_singleton_filter_gt (t : Table) (e : Expr) (c : ℚ) :
    ((t.map fun r => [e.eval r]).filter (test (.gt (.col 0) (.lit (.num c))))).length =
      (t.filter (test (.gt e (.lit (.num c))))).length := by
  rw [List.filter_map, List.length_map]
  congr 1

theorem collectExpressionDistribution_filterEq_sound
    (t : Table) (e : Expr) (numBuckets mcvLimit epoch : Nat) (v : Cell) :
    let ed := collectExpressionDistribution t e numBuckets mcvLimit epoch
    (ed.filterEqInterval v).WF ∧
    (ed.filterEqInterval v).Contains (t.filter (test (.eq e (.lit v)))).length := by
  have h := collectColumnDistribution_filterEq_sound (t.map fun r => [e.eval r]) 0 numBuckets mcvLimit epoch v
  rw [map_singleton_filter_eq] at h
  exact h

theorem collectExpressionDistribution_filterIsNull_sound
    (t : Table) (e : Expr) (numBuckets mcvLimit epoch : Nat) :
    let ed := collectExpressionDistribution t e numBuckets mcvLimit epoch
    ed.filterIsNullInterval.WF ∧
    ed.filterIsNullInterval.Contains (t.filter (test (.isNull e))).length := by
  have h := collectColumnDistribution_filterIsNull_sound (t.map fun r => [e.eval r]) 0 numBuckets mcvLimit epoch
  rw [map_singleton_filter_isNull] at h
  exact h

theorem collectExpressionDistribution_filterGt_sound
    (t : Table) (e : Expr) (numBuckets mcvLimit epoch : Nat) (hk : 0 < numBuckets) (c : ℚ) :
    let ed := collectExpressionDistribution t e numBuckets mcvLimit epoch
    (ed.filterGtInterval c).WF ∧
    (ed.filterGtInterval c).Contains (t.filter (test (.gt e (.lit (.num c))))).length := by
  have h := collectColumnDistribution_filterGt_sound (t.map fun r => [e.eval r]) 0 numBuckets mcvLimit epoch hk c
  rw [map_singleton_filter_gt] at h
  exact h

/-- For a bare column expression `.col col`, `collectExpressionDistribution` agrees identically
with `collectColumnDistribution`. -/
theorem collectExpressionDistribution_col_eq (t : Table) (col numBuckets mcvLimit epoch : Nat) :
    (collectExpressionDistribution t (.col col) numBuckets mcvLimit epoch).dist =
      collectColumnDistribution t col numBuckets mcvLimit epoch := by
  have hcells : columnCells (t.map fun r => [Expr.eval r (.col col)]) 0 = columnCells t col := by
    unfold columnCells
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp [Expr.eval, Row.atCol]
  have hnums : numericValues (t.map fun r => [Expr.eval r (.col col)]) 0 = numericValues t col := by
    unfold numericValues numbers
    rw [List.filterMap_map]
    apply List.filterMap_congr
    intro r _
    simp [Expr.eval, Row.atCol]
  unfold collectExpressionDistribution
    collectColumnDistribution nonNullCount nonNullNDV collectFreqs nonNullCells nullCount
    lowerNum? upperNum?
  simp [hcells, hnums]

/-- Compatibility with `Propagation.Expr.stats` on literal expressions over non-empty tables:
collected NDV matches `(Expr.stats s src (.lit v)).distinct`. -/
theorem collectExpressionDistribution_lit_ndv_compat
    (s : Stats) (src : String) (t : Table) (hne : t ≠ []) (v : Cell)
    (numBuckets mcvLimit epoch : Nat) :
    some (collectExpressionDistribution t (.lit v) numBuckets mcvLimit epoch).dist.ndv =
      (Expr.stats s src (.lit v)).distinct := by
  unfold collectExpressionDistribution
    collectColumnDistribution Expr.stats
  dsimp only
  rw [nonNullNDV_eq_dedup]
  unfold nonNullCells columnCells
  cases hv : v == .null
  · have hne_null : v ≠ .null := by simpa using hv
    have hmap :
        (((t.map fun r => [Expr.eval r (.lit v)]).map fun r => Row.atCol r 0).filter (· != .null)) =
        t.map fun _ => v := by
      induction t with
      | nil => simp
      | cons r rs ih => simp [Expr.eval, Row.atCol, hne_null, ih]
    rw [hmap]
    cases t with
    | nil => exact absurd rfl hne
    | cons r rs =>
      have hdedup : ((r :: rs).map fun _ => v).dedup = [v] := by
        clear hne hmap
        induction rs with
        | nil => simp
        | cons r2 rs2 ih' =>
          have hmem : v ∈ v :: List.map (fun _ => v) rs2 := List.mem_cons_self ..
          change (v :: (v :: List.map (fun _ => v) rs2)).dedup = [v]
          rw [List.dedup_cons_of_mem hmem]
          exact ih'
      rw [hdedup]
      simp
  · have hnull : v = .null := by simpa using hv
    subst hnull
    have hmap :
        (((t.map fun r => [Expr.eval r (.lit .null)]).map fun r => Row.atCol r 0).filter (· != .null)) = [] := by
      induction t with
      | nil => simp
      | cons r rs ih => simp [Expr.eval, Row.atCol, ih]
    rw [hmap]
    simp

/-!
## #21 Transform-Specific Distributions (`bucket`, `trunc`, `extract`, `hash`)
-/

inductive ExtractPart where
  | sign
  | floorInt
  | textLen
  | atomTag
  deriving Repr, DecidableEq

inductive ColumnTransform where
  | bucket (width : Nat)
  | trunc (scale : Nat)
  | extract (part : ExtractPart)
  | hash (modulus : Nat)
  deriving Repr, DecidableEq

/-- Evaluate a `ColumnTransform` on a `Cell`, preserving SQL NULL (`apply .null = .null`). -/
def ColumnTransform.apply : ColumnTransform → Cell → Cell
  | .bucket width, .scalar (.num q) =>
    if width = 0 then .null
    else .num ((Int.ediv q.num (Int.ofNat (q.den * width)) : Int) : ℚ)
  | .bucket _, _ => .null
  | .trunc scale, .scalar (.num q) =>
    if scale = 0 then .null
    else .num ((Int.ediv q.num (Int.ofNat (q.den * scale)) * Int.ofNat scale : Int) : ℚ)
  | .trunc scale, .scalar (.date d) =>
    if scale = 0 then .null
    else .scalar (.date (Int.ediv d (Int.ofNat scale) * Int.ofNat scale))
  | .trunc scale, .scalar (.timestamp ts) =>
    if scale = 0 then .null
    else .scalar (.timestamp (Int.ediv ts (Int.ofNat scale) * Int.ofNat scale))
  | .trunc _, .scalar .null => .null
  | .trunc _, c => c
  | .extract .sign, .scalar (.num q) =>
    if q < 0 then .num (-1) else if q = 0 then .num 0 else .num 1
  | .extract .floorInt, .scalar (.num q) =>
    .num ((Int.ediv q.num (Int.ofNat q.den) : Int) : ℚ)
  | .extract .textLen, .scalar (.text s) =>
    .num (s.length : ℚ)
  | .extract .atomTag, .scalar .null => .null
  | .extract .atomTag, .scalar (.num _) => .num 1
  | .extract .atomTag, .scalar (.bool _) => .num 2
  | .extract .atomTag, .scalar (.text _) => .num 3
  | .extract .atomTag, .scalar (.binary _) => .num 4
  | .extract .atomTag, .scalar (.date _) => .num 5
  | .extract .atomTag, .scalar (.timestamp _) => .num 6
  | .extract .atomTag, .scalar (.interval _) => .num 7
  | .extract .atomTag, .array _ => .num 8
  | .extract .atomTag, .record _ => .num 9
  | .extract .atomTag, .map _ => .num 10
  | .extract _, _ => .null
  | .hash modulus, c =>
    if c = .null ∨ modulus = 0 then .null
    else .num (((Hashable.hash c).toNat % modulus : Nat) : ℚ)

theorem ColumnTransform.apply_null (tr : ColumnTransform) : tr.apply .null = .null := by
  cases tr with
  | bucket _ => rfl
  | trunc _ => rfl
  | extract p => cases p <;> rfl
  | hash m => simp [ColumnTransform.apply]

structure TransformDistribution where
  col : Nat
  transform : ColumnTransform
  dist : ColumnDistribution
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect the distribution of `tr(col)` on `t`, reusing `Relationships.transformDistribution`. -/
def collectTransformDistribution (t : Table) (col : Nat) (tr : ColumnTransform)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10) (epoch : Nat := 0) :
    TransformDistribution :=
  { col := col
    transform := tr
    dist := collectColumnDistribution (t.map fun r => [tr.apply (Row.atCol r col)]) 0 numBuckets mcvLimit epoch
    provenance := { method := .exact, epoch := epoch, stale := false } }

theorem collectTransformDistribution_consistent (t : Table) (col : Nat) (tr : ColumnTransform)
    (numBuckets mcvLimit epoch : Nat) :
    (collectTransformDistribution t col tr numBuckets mcvLimit epoch).dist.consistent = true :=
  collectColumnDistribution_consistent
    (t.map fun r => [tr.apply (Row.atCol r col)]) 0 numBuckets mcvLimit epoch

/-- General NDV contraction law: any null-preserving cell transform `f` cannot increase non-NULL
NDV. -/
theorem transform_ndv_le (t : Table) (col : Nat) (f : Cell → Cell) (hf : f .null = .null)
    (numBuckets mcvLimit epoch : Nat) :
    (collectColumnDistribution (t.map fun r => [f (Row.atCol r col)]) 0 numBuckets mcvLimit epoch).ndv ≤
      nonNullNDV t col := by
  unfold collectColumnDistribution
  dsimp only
  rw [nonNullNDV_eq_dedup, nonNullNDV_eq_dedup]
  have hsub : ∀ y ∈ (nonNullCells (t.map fun r => [f (Row.atCol r col)]) 0).dedup,
      y ∈ ((nonNullCells t col).map f).dedup := by
    intro y hy
    rw [List.mem_dedup] at hy ⊢
    unfold nonNullCells columnCells at hy ⊢
    rcases List.mem_filter.mp hy with ⟨hm, hne⟩
    rcases List.mem_map.mp hm with ⟨row, hrow, rfl⟩
    rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
    have hcell_ne : Row.atCol r col ≠ .null := by
      intro hnull
      have hf' : (f (Row.atCol r col) != .null) = false := by
        rw [hnull, hf]; rfl
      simp only [Row.atCol, List.getElem?_cons_zero, Option.getD_some] at hne
      rw [show r[col]?.getD Cell.null = Row.atCol r col from rfl, hf'] at hne
      cases hne
    refine List.mem_map.mpr ⟨Row.atCol r col, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [hcell_ne]⟩
  calc
    (nonNullCells (t.map fun r => [f (Row.atCol r col)]) 0).dedup.length
      ≤ ((nonNullCells t col).map f).dedup.length :=
        nodup_subset_len_le (List.nodup_dedup _) hsub
    _ ≤ (nonNullCells t col).dedup.length :=
        map_dedup_len_le f (nonNullCells t col)

/-- Every `ColumnTransform` contracts NDV: transformed NDV never exceeds source column NDV. -/
theorem collectTransformDistribution_ndv_le (t : Table) (col : Nat) (tr : ColumnTransform)
    (numBuckets mcvLimit epoch : Nat) :
    (collectTransformDistribution t col tr numBuckets mcvLimit epoch).dist.ndv ≤
      nonNullNDV t col :=
  transform_ndv_le t col tr.apply tr.apply_null numBuckets mcvLimit epoch

/-- Hash transform NDV is always bounded by `modulus`. -/
theorem collectTransformDistribution_hash_ndv_le (t : Table) (col modulus : Nat)
    (numBuckets mcvLimit epoch : Nat) :
    (collectTransformDistribution t col (.hash modulus) numBuckets mcvLimit epoch).dist.ndv ≤
      modulus := by
  unfold collectTransformDistribution collectColumnDistribution
  dsimp only
  rw [nonNullNDV_eq_dedup]
  set buckets := (List.range modulus).map fun k => Cell.num (k : ℚ)
  have hlen : buckets.length = modulus := by simp [buckets]
  rw [← hlen]
  apply nodup_subset_len_le (List.nodup_dedup _)
  intro y hy
  rw [List.mem_dedup] at hy
  unfold nonNullCells columnCells at hy
  rcases List.mem_filter.mp hy with ⟨hm, hne⟩
  rcases List.mem_map.mp hm with ⟨row, hrow, rfl⟩
  rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
  simp only [Row.atCol, List.getElem?_cons_zero, Option.getD_some, ColumnTransform.apply] at hne ⊢
  by_cases hcond : r[col]?.getD Cell.null = Cell.null ∨ buckets.length = 0
  · rw [if_pos hcond] at hne; exact absurd hne (by decide)
  · rw [if_neg hcond]
    have hpos : 0 < buckets.length := Nat.pos_of_ne_zero fun hz => hcond (Or.inr hz)
    refine List.mem_map.mpr ⟨((Hashable.hash (r[col]?.getD Cell.null)).toNat % buckets.length : ℚ), ?_, rfl⟩
    change ((Hashable.hash (r[col]?.getD Cell.null)).toNat % buckets.length : ℚ) ∈
      List.flatMap (fun a => [((a : Nat) : ℚ)]) (List.range modulus)
    rw [List.mem_flatMap]
    exact ⟨(Hashable.hash (r[col]?.getD Cell.null)).toNat % buckets.length,
      List.mem_range.mpr (by simpa [hlen] using Nat.mod_lt (Hashable.hash (r[col]?.getD Cell.null)).toNat hpos),
      List.mem_singleton.mpr rfl⟩

/-- Sign extraction produces at most 3 distinct non-NULL values (`-1`, `0`, `1`). -/
theorem collectTransformDistribution_sign_ndv_le (t : Table) (col : Nat)
    (numBuckets mcvLimit epoch : Nat) :
    (collectTransformDistribution t col (.extract .sign) numBuckets mcvLimit epoch).dist.ndv ≤ 3 := by
  unfold collectTransformDistribution collectColumnDistribution
  dsimp only
  rw [nonNullNDV_eq_dedup]
  set signs : List Cell := [.num (-1), .num 0, .num 1]
  change _ ≤ signs.length
  apply nodup_subset_len_le (List.nodup_dedup _)
  intro y hy
  rw [List.mem_dedup] at hy
  unfold nonNullCells columnCells at hy
  rcases List.mem_filter.mp hy with ⟨hm, hne⟩
  rcases List.mem_map.mp hm with ⟨row, hrow, rfl⟩
  rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
  simp only [Row.atCol, List.getElem?_cons_zero, Option.getD_some] at hne ⊢
  change (ColumnTransform.extract .sign).apply (Row.atCol r col) ∈ signs
  have hne' : (ColumnTransform.extract .sign).apply (Row.atCol r col) ≠ .null := by
    simpa [Row.atCol] using hne
  cases hc : Row.atCol r col with
  | scalar a =>
    cases a with
    | num q =>
      simp only [ColumnTransform.apply]
      split
      · simp [signs]
      · split <;> simp [signs]
    | _ => simp [hc, ColumnTransform.apply] at hne'
  | _ => simp [hc, ColumnTransform.apply] at hne'

/-- Null-preserving transforms never decrease the NULL count of a column. -/
theorem collectTransformDistribution_null_mono (t : Table) (col : Nat) (tr : ColumnTransform)
    (numBuckets mcvLimit epoch : Nat) :
    nullCount t col ≤
      (collectTransformDistribution t col tr numBuckets mcvLimit epoch).dist.nullCount := by
  unfold collectTransformDistribution collectColumnDistribution
    nullCount columnCells
  dsimp only
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.count_cons, Row.atCol, List.getElem?_cons_zero, Option.getD_some]
    change List.count Cell.null (List.map (fun r => Row.atCol r col) rs) ≤
        List.count Cell.null (List.map (fun r => Row.atCol r 0) (List.map (fun r => [tr.apply (Row.atCol r col)]) rs)) at ih
    by_cases h : Row.atCol r col = .null
    · have ht1 : (Row.atCol r col == .null) = true := beq_iff_eq.mpr h
      have ht2 : (tr.apply (Row.atCol r col) == .null) = true := by rw [h, tr.apply_null]; rfl
      change List.count Cell.null (List.map (fun r => Row.atCol r col) rs) +
          (if Row.atCol r col == .null then 1 else 0) ≤
        List.count Cell.null (List.map (fun r => Row.atCol r 0) (List.map (fun r => [tr.apply (Row.atCol r col)]) rs)) +
          (if tr.apply (Row.atCol r col) == .null then 1 else 0)
      rw [if_pos (by exact ht1), if_pos (by exact ht2)]
      exact Nat.add_le_add_right ih 1
    · have hfalse : (Row.atCol r col == .null) = false := beq_eq_false_iff_ne.mpr h
      change List.count Cell.null (List.map (fun r => Row.atCol r col) rs) +
          (if Row.atCol r col == .null then 1 else 0) ≤
        List.count Cell.null (List.map (fun r => Row.atCol r 0) (List.map (fun r => [tr.apply (Row.atCol r col)]) rs)) +
          (if tr.apply (Row.atCol r col) == .null then 1 else 0)
      rw [if_neg (by rw [hfalse]; decide)]
      exact Nat.le_add_right_of_le ih

/-!
## #22 Predicate Implication Frequencies
-/

structure PredicateImplication where
  antecedentRows : Nat
  jointRows : Nat
  frequency : Option ℚ
  confidenceBp : Nat
  exactImplication : Bool
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect predicate implication frequency `P(q | p)` on `t`, reusing
`Relationships.implicationFrequency`. -/
def collectPredicateImplication (t : Table) (p q : Pred) (epoch : Nat := 0) :
    PredicateImplication :=
  let a := t.filter (test p)
  let j := (a.filter (test q)).length
  { antecedentRows := a.length
    jointRows := j
    frequency := implicationFrequency t p q
    confidenceBp := if a.length = 0 then 10000 else (j * 10000) / a.length
    exactImplication := j == a.length
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Certified cardinality interval for `p ∧ q` derived from `PredicateImplication`. -/
def PredicateImplication.conjInterval (pi : PredicateImplication) : CardInterval :=
  if pi.provenance.isExactFresh then
    CardInterval.exact pi.jointRows
  else
    let est := (pi.antecedentRows * min 10000 pi.confidenceBp) / 10000
    CardInterval.ofBounds 0 est pi.antecedentRows

theorem implicationFrequency_bounds {t : Table} {p q : Pred} {r : ℚ}
    (h : implicationFrequency t p q = some r) : 0 ≤ r ∧ r ≤ 1 := by
  unfold implicationFrequency ratio? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    injection h with hr
    rw [← hr]
    have hpos : (0 : ℚ) < ((t.filter (test p)).length : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
    · rw [div_le_one₀ hpos]
      exact Nat.cast_le.mpr (List.length_filter_le _ _)

private theorem filter_length_eq_iff {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length = xs.length ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons, List.mem_cons]
    cases hfa : f a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := List.length_filter_le f rest
      constructor
      · intro heq; omega
      · intro hall
        exact absurd (hall a (Or.inl rfl)) (by simp [hfa])
    · simp only [↓reduceIte, List.length_cons, Nat.add_right_cancel_iff]
      rw [ih]
      constructor
      · intro h x hx
        rcases hx with rfl | hmem
        · exact hfa
        · exact h x hmem
      · intro h x hx
        exact h x (Or.inr hx)

/-- Implication frequency equals `1` (on a non-empty antecedent) iff every row satisfying `p`
also satisfies `q`. -/
theorem implicationFrequency_eq_one_iff (t : Table) (p q : Pred)
    (hne : 0 < (t.filter (test p)).length) :
    implicationFrequency t p q = some 1 ↔
      ∀ r ∈ t, test p r = true → test q r = true := by
  unfold implicationFrequency ratio?
  dsimp only
  have hne0 : (t.filter (test p)).length ≠ 0 := Nat.ne_of_gt hne
  simp only [hne0, ↓reduceIte, Option.some.injEq]
  have hpos : ((t.filter (test p)).length : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
  rw [div_eq_one_iff_eq hpos, Nat.cast_inj, filter_length_eq_iff]
  constructor
  · intro h r hr hp
    exact h r (List.mem_filter.mpr ⟨hr, hp⟩)
  · intro h r hr
    rcases List.mem_filter.mp hr with ⟨hrt, hp⟩
    exact h r hrt hp

theorem collectPredicateImplication_confidenceBp_le (t : Table) (p q : Pred) (epoch : Nat) :
    (collectPredicateImplication t p q epoch).confidenceBp ≤ 10000 := by
  unfold collectPredicateImplication
  dsimp only
  split
  · exact le_rfl
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right 10000 (List.length_filter_le _ _))

/-- Exact predicate implication justifies redundant conjunct elimination without changing
cardinality. -/
theorem collectPredicateImplication_exact_implies_filter_eq (t : Table) (p q : Pred) (epoch : Nat)
    (hex : (collectPredicateImplication t p q epoch).exactImplication = true) :
    (t.filter (test (.and p q))).length = (t.filter (test p)).length := by
  unfold collectPredicateImplication at hex
  dsimp only at hex
  rw [filter_and_eq_filter_filter]
  exact beq_iff_eq.mp hex

theorem collectPredicateImplication_self (t : Table) (p : Pred) (epoch : Nat) :
    (collectPredicateImplication t p p epoch).exactImplication = true ∧
    (collectPredicateImplication t p p epoch).confidenceBp = 10000 := by
  unfold collectPredicateImplication
  dsimp only
  have hself : ((t.filter (test p)).filter (test p)).length = (t.filter (test p)).length :=
    (filter_length_eq_iff _ _).mpr fun r hr => (List.mem_filter.mp hr).2
  rw [hself]
  refine ⟨beq_self_eq_true _, ?_⟩
  split
  · rfl
  · rename_i hne
    exact Nat.mul_div_right _ (Nat.pos_of_ne_zero hne)

theorem collectPredicateImplication_conjInterval_sound (t : Table) (p q : Pred) (epoch : Nat) :
    let pi := collectPredicateImplication t p q epoch
    pi.conjInterval.WF ∧
    pi.conjInterval.Contains (t.filter (test (.and p q))).length := by
  dsimp only [collectPredicateImplication, PredicateImplication.conjInterval,
    StatProvenance.isExactFresh]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [filter_and_eq_filter_filter]
  exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩

end SummonDB.Statistics
