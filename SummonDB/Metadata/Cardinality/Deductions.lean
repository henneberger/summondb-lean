import SummonDB.Semantics.Observation
import SummonDB.Semantics.Refinement.Sets
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Predicates
import SummonDB.Metadata.Cardinality.Bounds
import SummonDB.Metadata.Cardinality.Lemmas

namespace SummonDB

/-!
# Cardinality Deductions: Counts Plus Containment

Core reusable lemmas turning bag/list containment plus equal row counts into exact
bag (`BagEq`) or list (`=`) identities over list-backed tables:

- `bagEq_of_count_le_and_length_eq`: pointwise multiplicity containment + equal lengths ⇒ `BagEq`.
- Exact list identities for `filter`, strengthened `filter`, `semi`/`anti` joins, and `eraseDups`.
- Containment and disjointness deductions for `INTERSECT ALL` (`matchBag true`) and
  `EXCEPT ALL` (`matchBag false`).
- Materialized-view and fragment-sum reuse deductions (`cachedView_bagEq_of_contained_and_length_eq`,
  `fragmentSum_bagEq_of_contained_and_length_eq`).
-/

private theorem count_erase_row_eq (t : Table) (a x : Row) :
    (t.erase a).count x = if x = a then t.count x - 1 else t.count x := by
  induction t with
  | nil =>
    by_cases h : x = a <;> simp [h]
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hya : y = a
    · subst hya
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        simp [List.count_cons]
      · simp [hxy, List.count_cons, beq_false_of_ne (Ne.symm hxy)]
    · have hbeq : (y == a) = false := beq_false_of_ne hya
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.count_cons, ih]
      by_cases hxy : x = y
      · subst hxy
        simp [hya]
      · have hbeq2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
        simp [hbeq2]

private theorem bagEq_cons_erase {t : Table} {a : Row} (ha : a ∈ t) :
    BagEq (a :: t.erase a) t := by
  rw [BagEq.iff_count]
  intro x
  rw [List.count_cons, count_erase_row_eq]
  by_cases hxa : x = a
  · subst hxa
    have hpos : 0 < t.count x := List.count_pos_iff.mpr ha
    simp only [beq_self_eq_true, ↓reduceIte]
    omega
  · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
    simp [hxa, hbeq]

private theorem count_le_erase_of_cons_le {a : Row} {as B : Table}
    (hle : ∀ r, (a :: as).count r ≤ B.count r) :
    ∀ r, as.count r ≤ (B.erase a).count r := by
  intro r
  have hr := hle r
  rw [count_erase_row_eq]
  by_cases hra : r = a
  · subst hra
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hr ⊢
    omega
  · have hbeq : (a == r) = false := beq_false_of_ne (Ne.symm hra)
    simp only [List.count_cons, hbeq, ↓reduceIte, hra] at hr ⊢
    omega

/-- Pointwise bag containment implies total row-count inequality (`|A| ≤ |B|`). -/
theorem length_le_of_count_le {A B : Table} (hle : ∀ r, A.count r ≤ B.count r) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ha_pos : 0 < B.count a := by
      have := hle a
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at this
      omega
    have ha_mem : a ∈ B := List.count_pos_iff.mp ha_pos
    have hB_pos : 0 < B.length := List.length_pos_of_mem ha_mem
    have hlen_er : (B.erase a).length = B.length - 1 := List.length_erase_of_mem ha_mem
    have ih' := ih (count_le_erase_of_cons_le hle)
    simp only [List.length_cons]
    omega

/-- Core counts-plus-containment theorem: if every row occurs in `A` at most as often as in `B`
    and `A` and `B` have the same total row count, then `A` and `B` are bag-equivalent (`BagEq`). -/
theorem bagEq_of_count_le_and_length_eq {A B : Table}
    (hle : ∀ r, A.count r ≤ B.count r) (hlen : A.length = B.length) : BagEq A B := by
  induction A generalizing B with
  | nil =>
    have hnil : B = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil
    exact BagEq.refl []
  | cons a as ih =>
    have ha_pos : 0 < B.count a := by
      have := hle a
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at this
      omega
    have ha_mem : a ∈ B := List.count_pos_iff.mp ha_pos
    have hB_pos : 0 < B.length := List.length_pos_of_mem ha_mem
    have hlen_er : (B.erase a).length = B.length - 1 := List.length_erase_of_mem ha_mem
    have has_len : as.length = (B.erase a).length := by
      simp only [List.length_cons] at hlen
      omega
    have hperm_tail : BagEq as (B.erase a) := ih (count_le_erase_of_cons_le hle) has_len
    exact BagEq.trans (List.Perm.cons a hperm_tail) (bagEq_cons_erase ha_mem)

/-- Certified-bound corollary: containment plus a lower bound on `A` meeting an upper bound on `B`
    certifies `BagEq A B`. -/
theorem bagEq_of_count_le_and_bounds {A B : Table} {bA bB : CardBound} {u : Nat}
    (hsub : ∀ r, A.count r ≤ B.count r)
    (hA : bA.holds A) (hB : bB.holds B)
    (hbu : bB.upper = some u) (hge : u ≤ bA.lower) : BagEq A B := by
  have hle : A.length ≤ B.length := length_le_of_count_le hsub
  have hAlo : u ≤ A.length := Nat.le_trans hge hA.1
  have hBhi : B.length ≤ u := hB.2 u hbu
  exact bagEq_of_count_le_and_length_eq hsub (by omega)

/-- Equal counts alone without containment do not imply `BagEq`. -/
theorem equal_length_not_implies_bagEq :
    ∃ A B : Table, A.length = B.length ∧ ¬ BagEq A B := by
  refine ⟨[[.num 1]], [[.num 2]], rfl, ?_⟩
  intro h
  have hmem : [.num 1] ∈ ([[.num 2]] : Table) := (h.mem_iff [.num 1]).mp (by simp)
  revert hmem
  decide

/-! ## Exact List Identities from Containment + Equal Lengths -/

/-- If filtering `t` by `p` preserves the row count, then `t.filter p = t` (exact list identity). -/
theorem filter_eq_self_of_length_eq {t : Table} {p : Row → Bool}
    (h : (t.filter p).length = t.length) : t.filter p = t := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons] at h ⊢
    cases hpr : p r
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
      have hle := List.length_filter_le p rs
      omega
    · simp only [hpr, ↓reduceIte, List.length_cons] at h ⊢
      congr 1
      exact ih (by omega)

/-- Certified-bound corollary: a filter output lower bound meeting an input upper bound
    eliminates the filter (`t.filter p = t`). -/
theorem filter_eq_self_of_bounds {t : Table} {p : Row → Bool} {bIn bOut : CardBound} {u : Nat}
    (hIn : bIn.holds t) (hOut : bOut.holds (t.filter p))
    (hbu : bIn.upper = some u) (hge : u ≤ bOut.lower) : t.filter p = t := by
  have hle : (t.filter p).length ≤ t.length := List.length_filter_le p t
  have hlo : u ≤ (t.filter p).length := Nat.le_trans hge hOut.1
  have hhi : t.length ≤ u := hIn.2 u hbu
  exact filter_eq_self_of_length_eq (by omega)

private theorem filter_and_eq_filter_filter (t : Table) (p q : Row → Bool) :
    t.filter (fun r => p r && q r) = (t.filter p).filter q := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    cases hp : p r <;> cases hq : q r <;>
      simp only [List.filter_cons, hp, hq, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, ih]

/-- If strengthening a filter `p` with an added conjunct `q` preserves the row count,
    then the strengthened filter equals the weaker filter (`t.filter (p && q) = t.filter p`). -/
theorem filter_strengthen_eq_of_length_eq {t : Table} {p q : Row → Bool}
    (h : (t.filter fun r => p r && q r).length = (t.filter p).length) :
    t.filter (fun r => p r && q r) = t.filter p := by
  rw [filter_and_eq_filter_filter] at h ⊢
  exact filter_eq_self_of_length_eq h

/-- Predicate-level specialization of `filter_strengthen_eq_of_length_eq`. -/
theorem filter_and_pred_eq_of_length_eq {t : Table} {p q : Pred}
    (h : (t.filter (test (.and p q))).length = (t.filter (test p)).length) :
    t.filter (test (.and p q)) = t.filter (test p) := by
  have hfun : (fun r => test (.and p q) r) = (fun r => test p r && test q r) := by
    funext r; exact test_and p q r
  rw [show test (.and p q) = fun r => test p r && test q r from hfun] at h ⊢
  exact filter_strengthen_eq_of_length_eq h

/-- If a semi-join preserves the left table's row count, it equals the left table exactly. -/
theorem semi_eq_left_of_length_eq {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = L.length) :
    joinRows .semi q L R none = L :=
  filter_eq_self_of_length_eq h

/-- If a semi-join preserves the left table's row count, the corresponding anti-join is empty. -/
theorem anti_eq_nil_of_semi_length_eq {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = L.length) :
    joinRows .anti q L R none = [] := by
  let p : Row → Bool := fun a => (limitRows none (R.filter fun b => test q (a ++ b))).isEmpty
  have hsum : (L.filter p).length + (L.filter fun a => !(p a)).length = L.length :=
    CardinalityLemmas.length_filter_add_not p L
  change (L.filter fun a => !(p a)).length = L.length at h
  change L.filter p = []
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- If an anti-join preserves the left table's row count, it equals the left table exactly. -/
theorem anti_eq_left_of_length_eq {q : Pred} {L R : Table}
    (h : (joinRows .anti q L R none).length = L.length) :
    joinRows .anti q L R none = L :=
  filter_eq_self_of_length_eq h

/-- If an anti-join preserves the left table's row count, the corresponding semi-join is empty. -/
theorem semi_eq_nil_of_anti_length_eq {q : Pred} {L R : Table}
    (h : (joinRows .anti q L R none).length = L.length) :
    joinRows .semi q L R none = [] := by
  let p : Row → Bool := fun a => (limitRows none (R.filter fun b => test q (a ++ b))).isEmpty
  have hsum : (L.filter p).length + (L.filter fun a => !(p a)).length = L.length :=
    CardinalityLemmas.length_filter_add_not p L
  change (L.filter p).length = L.length at h
  change L.filter (fun a => !(p a)) = []
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem eraseDups_loop_eq_of_length_eq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (as acc : List α),
      (List.eraseDups.loop as acc).length = as.length + acc.length →
      List.eraseDups.loop as acc = acc.reverse ++ as
  | [], acc, _ => by simp [List.eraseDups.loop]
  | a :: as, acc, h => by
    simp only [List.eraseDups.loop] at h ⊢
    cases helem : List.elem a acc
    · simp only [helem] at h ⊢
      have ih := eraseDups_loop_eq_of_length_eq as (a :: acc) (by
        simp only [List.length_cons] at h ⊢
        omega)
      rw [ih]
      simp
    · simp only [helem] at h
      have hle := CardinalityLemmas.length_eraseDups_loop_le as acc
      simp only [List.length_cons] at h
      omega

/-- If `DISTINCT` (`eraseDups`) preserves the row count, then the table is unchanged and `Nodup`. -/
theorem eraseDups_eq_self_of_length_eq {t : Table}
    (h : t.eraseDups.length = t.length) : t.eraseDups = t ∧ t.Nodup := by
  have heq : t.eraseDups = t := by
    have hloop := eraseDups_loop_eq_of_length_eq t [] (by simpa [List.eraseDups] using h)
    simpa [List.eraseDups] using hloop
  have hnd : t.Nodup := heq ▸ SetEq.nodup_eraseDups t
  exact ⟨heq, hnd⟩

/-! ## Set-Operation Deductions (`INTERSECT ALL` and `EXCEPT ALL`) -/

/-- If `INTERSECT ALL` (`matchBag true L R`) preserves `L`'s row count,
    then every row's multiplicity in `L` is at most its multiplicity in `R`. -/
theorem intersectAll_subset_of_length_eq {L R : Table}
    (h : (matchBag true L R).length = L.length) :
    ∀ r, L.count r ≤ R.count r := by
  have hle : ∀ r, (matchBag true L R).count r ≤ L.count r := by
    intro r
    rw [count_matchBag_true]
    exact Nat.min_le_left _ _
  have hbag : BagEq (matchBag true L R) L := bagEq_of_count_le_and_length_eq hle h
  intro r
  have hcnt := BagEq.iff_count.mp hbag r
  rw [count_matchBag_true] at hcnt
  omega

/-- If `INTERSECT ALL` (`matchBag true L R`) preserves `L`'s row count,
    then `matchBag true L R = L` (exact list identity). -/
theorem intersectAll_eq_left_of_length_eq {L R : Table}
    (h : (matchBag true L R).length = L.length) :
    matchBag true L R = L := by
  induction L generalizing R with
  | nil => rfl
  | cons a as ih =>
    simp only [matchBag] at h ⊢
    cases hcont : R.contains a
    · simp only [hcont, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
      have hle := CardinalityLemmas.length_matchBag_le_left true as (R.erase a)
      omega
    · simp only [hcont, beq_self_eq_true, ↓reduceIte, List.length_cons] at h ⊢
      congr 1
      exact ih (by omega)

/-- If `EXCEPT ALL` (`matchBag false L R`) preserves `L`'s row count,
    then `L` and `R` are disjoint (`∀ r ∈ L, r ∉ R`). -/
theorem exceptAll_disjoint_of_length_eq {L R : Table}
    (h : (matchBag false L R).length = L.length) :
    ∀ r ∈ L, r ∉ R := by
  have hle : ∀ r, (matchBag false L R).count r ≤ L.count r := by
    intro r
    rw [count_matchBag_false]
    exact Nat.sub_le _ _
  have hbag : BagEq (matchBag false L R) L := bagEq_of_count_le_and_length_eq hle h
  intro r hrL
  have hcnt := BagEq.iff_count.mp hbag r
  rw [count_matchBag_false] at hcnt
  have hpos : 0 < L.count r := List.count_pos_iff.mpr hrL
  have hzero : R.count r = 0 := by omega
  exact List.count_eq_zero.mp hzero

/-- If `EXCEPT ALL` (`matchBag false L R`) preserves `L`'s row count,
    then `matchBag false L R = L` (exact list identity). -/
theorem exceptAll_eq_left_of_length_eq {L R : Table}
    (h : (matchBag false L R).length = L.length) :
    matchBag false L R = L := by
  induction L generalizing R with
  | nil => rfl
  | cons a as ih =>
    simp only [matchBag] at h ⊢
    cases hcont : R.contains a
    · simp only [hcont, beq_self_eq_true, ↓reduceIte, List.length_cons] at h ⊢
      congr 1
      exact ih (by omega)
    · simp only [hcont, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, List.length_cons] at h
      have hle := CardinalityLemmas.length_matchBag_le_left false as (R.erase a)
      omega

/-! ## Materialized-View and Fragment-Sum Reuse Deductions -/

/-- Cached-view reuse: if query `Q` is bag-contained in cached view `V` and their row counts
    agree, then `Q` and `V` are bag-equivalent (`BagEq Q V`). -/
theorem cachedView_bagEq_of_contained_and_length_eq {Q V : Table}
    (hsub : ∀ r, Q.count r ≤ V.count r) (hlen : Q.length = V.length) : BagEq Q V :=
  bagEq_of_count_le_and_length_eq hsub hlen

/-- Row multiplicity in a flattened list of fragments equals the sum of fragment multiplicities. -/
theorem count_flatten_eq_sum (fragments : List Table) (r : Row) :
    fragments.flatten.count r = (fragments.map (fun f => f.count r)).sum := by
  induction fragments with
  | nil => rfl
  | cons f fs ih =>
    simp [List.flatten_cons, List.count_append, ih]

/-- Total row count of flattened fragments equals the sum of fragment lengths. -/
theorem length_flatten_eq_sum (fragments : List Table) :
    fragments.flatten.length = (fragments.map List.length).sum := by
  induction fragments with
  | nil => rfl
  | cons f fs ih =>
    simp [List.flatten_cons, List.length_append, ih]

/-- Fragment-sum reuse: if the bag sum of `fragments` is contained in `Q` (pointwise sum of
    counts `≤ Q.count r`) and the sum of fragment lengths equals `Q.length`, then
    `fragments.flatten` is bag-equivalent to `Q`. -/
theorem fragmentSum_bagEq_of_contained_and_length_eq {fragments : List Table} {Q : Table}
    (hsub : ∀ r, (fragments.map (fun f => f.count r)).sum ≤ Q.count r)
    (hlen : (fragments.map List.length).sum = Q.length) :
    BagEq fragments.flatten Q := by
  apply bagEq_of_count_le_and_length_eq
  · intro r
    rw [count_flatten_eq_sum]
    exact hsub r
  · rw [length_flatten_eq_sum]
    exact hlen

/-- Individual fragment containment plus a matching total length does NOT suffice for `BagEq`:
    overlapping fragments can double-count one row and miss another. -/
theorem individual_containment_not_sufficient_for_fragmentSum :
    ∃ (fragments : List Table) (Q : Table),
      (∀ f ∈ fragments, ∀ r, f.count r ≤ Q.count r) ∧
      (fragments.map List.length).sum = Q.length ∧
      ¬ BagEq fragments.flatten Q := by
  refine ⟨[[[.num 1]], [[.num 1]]], [[.num 1], [.num 2]], ?_, by rfl, ?_⟩
  · intro f hf r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      by_cases h1 : r = [.num 1]
    · subst h1; decide
    · have h0 : ([[.num 1]] : Table).count r = 0 := List.count_eq_zero.mpr (by simp [h1])
      omega
    · subst h1; decide
    · have h0 : ([[.num 1]] : Table).count r = 0 := List.count_eq_zero.mpr (by simp [h1])
      omega
  · intro hbag
    have hcnt := BagEq.iff_count.mp hbag [.num 1]
    revert hcnt
    decide

end SummonDB
