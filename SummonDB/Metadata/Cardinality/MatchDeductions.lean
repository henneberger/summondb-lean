import SummonDB.Metadata.Cardinality.Lemmas
import SummonDB.Metadata.Constraints.Catalog
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Statistics.Relationships

namespace SummonDB.DAG
open CardinalityLemmas

/-!
# Cardinality-Driven Match Deductions, Key Discovery, Group-Size Bounds & Density

Mathematical foundations for deriving structural query properties from exact cardinalities,
key frequencies, grouped distinct counts, and integral key ranges:
1. Per-left-row match counts `N, S, I, O` and exact cardinality identities for semi, anti,
   inner, and left outer joins, together with the 4 structural consequences (`S = N`, `S = 0`,
   `I = S`, `O = N`, `S = N ∧ I = S`) connecting directly to `UniqueKeyMatch` and `ExactOneMatch`,
   plus the explicit counterexample showing `I = N` alone does not imply uniqueness.
2. Exact equijoin frequency formulas over non-null frequency maps (`freqInnerCount`,
   `freqSemiCount`, `freqLeftCount`) and `O = N + I - S`, reusing `SummonDB.Statistics.Relationships`.
3. Key discovery (`COUNT(DISTINCT x) = N` → `StrictKey` + `NonNullOn`) and NULL-aware grouped
   distinct counts `D(X)` (`groupedDistinct`), proving `D(A ++ B) = D(A)` implies `A → B`,
   plus the explicit counterexample showing non-null composite NDV cannot substitute for `D(X)`.
4. Aggregates, constants, and order/limit simplifications (`COUNT(*)` on empty input, zero nulls,
   `COUNT(col)`, `OFFSET ≥ U`, `FETCH ≥ U`, `U ≤ 1` sort elimination).
5. Singleton groups (`G = N`), Q11 positive group-size bounds (`max ≤ N - G + 1` and
   `singletons ≥ 2 * G - N`), and the dense integral key certificate (`|S| = hi - lo + 1`).
-/

/-! ## 0. Elementary `Nodup` and `eraseDups` Helpers -/

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem eraseDups_length_lt_of_not_nodup {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] :
    ∀ {xs : List α}, ¬ xs.Nodup → xs.eraseDups.length < xs.length
  | [], hnot => absurd List.nodup_nil hnot
  | a :: as, hnot => by
    by_cases ha : a ∈ as
    · have hsub : ∀ x ∈ (a :: as).eraseDups, x ∈ as := by
        intro x hx
        rcases List.mem_cons.mp (SetEq.mem_eraseDups.mp hx) with rfl | hmem
        · exact ha
        · exact hmem
      have hle := nodup_length_le_of_subset (SetEq.nodup_eraseDups (a :: as)) hsub
      simp only [List.length_cons]
      omega
    · have hnot_as : ¬ as.Nodup := fun hnd => hnot (List.nodup_cons.mpr ⟨ha, hnd⟩)
      have ih := eraseDups_length_lt_of_not_nodup hnot_as
      have hsub : ∀ x ∈ (a :: as).eraseDups, x ∈ a :: as.eraseDups := by
        intro x hx
        rcases List.mem_cons.mp (SetEq.mem_eraseDups.mp hx) with rfl | hmem
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (SetEq.mem_eraseDups.mpr hmem)
      have hle := nodup_length_le_of_subset (SetEq.nodup_eraseDups (a :: as)) hsub
      simp only [List.length_cons] at hle ⊢
      omega

theorem nodup_of_eraseDups_length_eq {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    {xs : List α} (h : xs.eraseDups.length = xs.length) : xs.Nodup := by
  by_contra hnot
  have hlt := eraseDups_length_lt_of_not_nodup hnot
  omega

private theorem filter_eq_self_of_length_eq {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, (xs.filter p).length = xs.length → xs.filter p = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, List.length_cons] at h ⊢
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      have hle := List.length_filter_le p xs
      omega
    · simp only [hp, ↓reduceIte, List.length_cons] at h ⊢
      exact congrArg (x :: ·) (filter_eq_self_of_length_eq p (by omega))

/-! ## 1. Per-Left-Row Match Counts `N, S, I, O` -/

/-- Number of right rows matching left row `l` under join predicate `q`. -/
def matchCount (q : Pred) (R : Table) (l : Row) : Nat :=
  (R.filter (fun r => test q (l ++ r))).length

/-- Exact semijoin cardinality equals the number of left rows with positive match count. -/
theorem semi_length_eq_countP (q : Pred) (L R : Table) :
    (joinRows .semi q L R none).length = L.countP (fun l => decide (matchCount q R l > 0)) := by
  simp only [joinRows, limitRows]
  induction L with
  | nil => simp
  | cons l ls ih =>
    simp only [List.filter_cons, List.countP_cons]
    have hmc : matchCount q R l = (R.filter (fun r => test q (l ++ r))).length := rfl
    cases hf : R.filter (fun r => test q (l ++ r)) with
    | nil =>
      rw [hmc, hf]
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, Nat.lt_irrefl, decide_false, Nat.add_zero]
      exact ih
    | cons r rs =>
      rw [hmc, hf]
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons,
        Nat.zero_lt_succ, decide_true]
      rw [ih]

/-- Exact antijoin cardinality equals the number of left rows with zero matches. -/
theorem anti_length_eq_countP (q : Pred) (L R : Table) :
    (joinRows .anti q L R none).length = L.countP (fun l => decide (matchCount q R l = 0)) := by
  simp only [joinRows, limitRows]
  induction L with
  | nil => simp
  | cons l ls ih =>
    simp only [List.filter_cons, List.countP_cons]
    have hmc : matchCount q R l = (R.filter (fun r => test q (l ++ r))).length := rfl
    cases hf : R.filter (fun r => test q (l ++ r)) with
    | nil =>
      rw [hmc, hf]
      simp only [List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil, decide_true]
      rw [ih]
    | cons r rs =>
      rw [hmc, hf]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Nat.add_zero]
      exact ih

/-- Semijoin and antijoin cardinalities partition `L.length`. -/
theorem semi_add_anti_eq_left (q : Pred) (L R : Table) :
    (joinRows .semi q L R none).length + (joinRows .anti q L R none).length = L.length := by
  simp only [joinRows, limitRows]
  have h := length_filter_add_not (fun l => !(R.filter fun r => test q (l ++ r)).isEmpty) L
  simpa [Bool.not_not] using h

/-- Exact inner join cardinality equals the sum of per-left-row match counts. -/
theorem inner_length_eq_sum (q : Pred) (L R : Table) :
    (joinRows .inner q L R none).length = (L.map (matchCount q R)).sum := by
  have hinner : joinRows .inner q L R none =
      L.flatMap fun l => (R.filter fun r => test q (l ++ r)).map (l ++ ·) := by
    simp only [joinRows, List.filter_flatMap, List.filter_map]; rfl
  rw [hinner, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro l _
  simp [matchCount]

/-- Exact left outer join cardinality equals the sum of `max 1 (matchCount q R l)`. -/
theorem left_length_eq_sum (rw : Nat) (q : Pred) (L R : Table) :
    (joinRows (.left rw) q L R none).length = (L.map (fun l => max 1 (matchCount q R l))).sum := by
  simp only [joinRows, limitRows, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro l _
  exact length_extend_some l rw (R.filter fun r => test q (l ++ r))

/-! ### Helper Sum/CountP Inequalities -/

private theorem countP_eq_sum_indicator {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    cases p x
    · simp [ih]
    · simp [ih]; omega

private theorem countP_le_length {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem sum_map_le_sum_map {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hxs := sum_map_le_sum_map f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem eq_of_sum_map_eq_and_le {α : Type} (f g : α → Nat) :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum = (xs.map g).sum →
      ∀ x ∈ xs, f x = g x
  | [], _, _, _, hx => nomatch hx
  | a :: as, hle, hsum, x, hx => by
    have ha : f a ≤ g a := hle a (List.mem_cons_self ..)
    have has : ∀ y ∈ as, f y ≤ g y := fun y hy => hle y (List.mem_cons_of_mem a hy)
    have hsum_as : (as.map f).sum ≤ (as.map g).sum := sum_map_le_sum_map f g as has
    simp only [List.map_cons, List.sum_cons] at hsum
    have hfa : f a = g a := by omega
    have htail : (as.map f).sum = (as.map g).sum := by omega
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hfa
    · exact eq_of_sum_map_eq_and_le f g has htail x hmem

/-! ### The 4 Structural Consequences of Match-Count Equalities -/

/-- `S = N` implies every left row has at least one match (`matchCount ≥ 1`). -/
theorem all_match_of_semi_eq_left {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = L.length) :
    ∀ l ∈ L, matchCount q R l ≥ 1 := by
  rw [semi_length_eq_countP, countP_eq_sum_indicator] at h
  have hlen : L.length = (L.map fun _ => 1).sum := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega
  rw [hlen] at h
  have hpoint := eq_of_sum_map_eq_and_le
    (fun l => if decide (matchCount q R l > 0) then 1 else 0) (fun _ => 1)
    (fun l _ => by dsimp only; split <;> omega) h
  intro l hl
  have heq := hpoint l hl
  by_cases hpos : matchCount q R l > 0
  · omega
  · simp [hpos] at heq

/-- `S = N` simplifies `SEMI JOIN` to `L`. -/
theorem semi_eq_left_of_semi_length_eq_left {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = L.length) :
    joinRows .semi q L R none = L := by
  simp only [joinRows, limitRows] at h ⊢
  exact filter_eq_self_of_length_eq _ h

/-- `S = N` simplifies `ANTI JOIN` to `[]`. -/
theorem anti_eq_nil_of_semi_length_eq_left {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = L.length) :
    joinRows .anti q L R none = [] := by
  have hsum := semi_add_anti_eq_left q L R
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- `S = 0` implies no left row matches (`matchCount = 0`). -/
theorem none_match_of_semi_eq_zero {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = 0) :
    ∀ l ∈ L, matchCount q R l = 0 := by
  rw [semi_length_eq_countP, countP_eq_sum_indicator] at h
  have hzero : (0 : Nat) = (L.map fun _ => 0).sum := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [List.map_cons, List.sum_cons, ← ih]
  have h' : (L.map fun _ => 0).sum =
      (L.map fun l => if decide (matchCount q R l > 0) then 1 else 0).sum :=
    hzero.symm.trans h.symm
  have hpoint := eq_of_sum_map_eq_and_le
    (fun _ => 0) (fun l => if decide (matchCount q R l > 0) then 1 else 0)
    (fun _ _ => Nat.zero_le _) h'
  intro l hl
  have heq := hpoint l hl
  by_cases hpos : matchCount q R l > 0
  · simp [hpos] at heq
  · omega

/-- `S = 0` simplifies `SEMI JOIN` to `[]`. -/
theorem semi_eq_nil_of_semi_length_eq_zero {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = 0) :
    joinRows .semi q L R none = [] :=
  List.eq_nil_of_length_eq_zero h

/-- `S = 0` simplifies `ANTI JOIN` to `L`. -/
theorem anti_eq_left_of_semi_length_eq_zero {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = 0) :
    joinRows .anti q L R none = L := by
  have hsum := semi_add_anti_eq_left q L R
  have hanti : (joinRows .anti q L R none).length = L.length := by omega
  simp only [joinRows, limitRows] at hanti ⊢
  exact filter_eq_self_of_length_eq _ hanti

/-- `S ≤ I` always holds: each matching left row contributes at least `1` to the inner join. -/
theorem semi_le_inner (q : Pred) (L R : Table) :
    (joinRows .semi q L R none).length ≤ (joinRows .inner q L R none).length := by
  rw [semi_length_eq_countP, countP_eq_sum_indicator, inner_length_eq_sum]
  apply sum_map_le_sum_map
  intro l _
  by_cases hpos : matchCount q R l > 0
  · simp [hpos]; omega
  · simp [hpos]

/-- `I = S` implies every left row matches at most once (`matchCount ≤ 1`). -/
theorem atMostOne_match_of_inner_eq_semi {q : Pred} {L R : Table}
    (h : (joinRows .inner q L R none).length = (joinRows .semi q L R none).length) :
    ∀ l ∈ L, matchCount q R l ≤ 1 := by
  rw [inner_length_eq_sum, semi_length_eq_countP, countP_eq_sum_indicator] at h
  have hpoint := eq_of_sum_map_eq_and_le
    (fun l => if decide (matchCount q R l > 0) then 1 else 0) (matchCount q R)
    (fun l _ => by
      dsimp only
      by_cases hpos : matchCount q R l > 0
      · simp [hpos]; omega
      · simp [hpos]) h.symm
  intro l hl
  have heq := hpoint l hl
  by_cases hpos : matchCount q R l > 0
  · simp [hpos] at heq; omega
  · omega

/-- Direct bridge from `I = S` to `UniqueKeyMatch` (enabling `project_leftJoin_elim` and
`project_innerJoin_eq_semi_of_unique` in `SummonDB.Rules.Join.UniqueElim`). -/
theorem uniqueKeyMatch_of_inner_eq_semi {q : Pred} {L R : Table}
    (h : (joinRows .inner q L R none).length = (joinRows .semi q L R none).length) :
    UniqueKeyMatch q L R :=
  atMostOne_match_of_inner_eq_semi h

/-- `O = N` implies every left row matches at most once (`matchCount ≤ 1`). -/
theorem atMostOne_match_of_left_eq_left {rw : Nat} {q : Pred} {L R : Table}
    (h : (joinRows (.left rw) q L R none).length = L.length) :
    ∀ l ∈ L, matchCount q R l ≤ 1 := by
  rw [left_length_eq_sum] at h
  have hlen : L.length = (L.map fun _ => 1).sum := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega
  rw [hlen] at h
  have hpoint := eq_of_sum_map_eq_and_le
    (fun _ => 1) (fun l => max 1 (matchCount q R l))
    (fun _ _ => Nat.le_max_left _ _) h.symm
  intro l hl
  have heq := hpoint l hl
  dsimp only at heq
  omega

/-- Direct bridge from `O = N` to `UniqueKeyMatch` (enabling `project_leftJoin_elim`). -/
theorem uniqueKeyMatch_of_left_eq_left {rw : Nat} {q : Pred} {L R : Table}
    (h : (joinRows (.left rw) q L R none).length = L.length) :
    UniqueKeyMatch q L R :=
  atMostOne_match_of_left_eq_left h

/-- `S = N ∧ I = S` implies every left row matches exactly once (`matchCount = 1`). -/
theorem exactOne_match_of_semi_eq_left_and_inner_eq_semi {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = L.length ∧
         (joinRows .inner q L R none).length = (joinRows .semi q L R none).length) :
    ∀ l ∈ L, matchCount q R l = 1 := by
  have hall := all_match_of_semi_eq_left h.1
  have hle := atMostOne_match_of_inner_eq_semi h.2
  intro l hl
  have h1 := hall l hl
  have h2 := hle l hl
  omega

/-- Direct bridge from `S = N ∧ I = S` to `ExactOneMatch` (enabling `project_innerJoin_elim_fk`
in `SummonDB.Rules.Join.UniqueElim`). -/
theorem exactOneMatch_of_semi_eq_left_and_inner_eq_semi {q : Pred} {L R : Table}
    (h : (joinRows .semi q L R none).length = L.length ∧
         (joinRows .inner q L R none).length = (joinRows .semi q L R none).length) :
    ExactOneMatch q L R :=
  exactOne_match_of_semi_eq_left_and_inner_eq_semi h

/-- Explicit counterexample: `I = N = 2` alone admits match counts `[0, 2]` and therefore does
NOT establish `∀ l ∈ L, matchCount q R l ≤ 1` (`UniqueKeyMatch`). -/
theorem inner_eq_left_not_unique :
    ∃ (q : Pred) (L R : Table),
      L.length = 2 ∧
      (joinRows .inner q L R none).length = L.length ∧
      L.map (matchCount q R) = [0, 2] ∧
      ¬ (∀ l ∈ L, matchCount q R l ≤ 1) := by
  refine ⟨.eq (.col 0) (.col 1), [[.num 1], [.num 2]], [[.num 2], [.num 2]], ?_, ?_, ?_, ?_⟩
  · rfl
  · decide
  · decide
  · intro h
    have h2 : matchCount (.eq (.col 0) (.col 1)) [[.num 2], [.num 2]] [.num 2] ≤ 1 :=
      h [.num 2] (by simp)
    have hval : matchCount (.eq (.col 0) (.col 1)) [[.num 2], [.num 2]] [.num 2] = 2 := by decide
    omega

/-! ### Unique-Key Join Cardinality Upper Bounds (`|L ⋈ R| ≤ |L|` and `|L ⋈ R| ≤ |R|`) -/

/-- Any top-level equijoin conjunct `col kL = col (wL + kR)` (or its symmetric form) implies
matching non-null key values on the left and right rows. -/
theorem equijoin_conjunct_implies_keyEq {q : Pred} {wL kL kR : Nat} {l r : Row}
    (hl : l.length = wL) (hkL : kL < wL)
    (hconj : (.eq (.col kL) (.col (wL + kR))) ∈ splitConjuncts q ∨
             (.eq (.col (wL + kR)) (.col kL)) ∈ splitConjuncts q)
    (ht : test q (l ++ r) = true) :
    Row.atCol l kL = Row.atCol r kR ∧ Row.atCol r kR ≠ .null := by
  have hatL : Row.atCol (l ++ r) kL = Row.atCol l kL := by
    simp [Row.atCol, List.getElem?_append_left (hl ▸ hkL)]
  have hatR : Row.atCol (l ++ r) (wL + kR) = Row.atCol r kR := by
    simp [Row.atCol, ← hl, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  rcases hconj with hlr | hrl
  · have htc := test_of_mem_splitConjuncts ht hlr
    have hev : (Pred.eq (.col kL) (.col (wL + kR))).eval (l ++ r) = some true := by
      cases h : (Pred.eq (.col kL) (.col (wL + kR))).eval (l ++ r) with
      | none => simp [test, Truth.accept, h] at htc
      | some b => cases b <;> simp [test, Truth.accept, h] at htc; rfl
    have ⟨hnn, heq⟩ := (Pred.eq_spec (l ++ r) (.col kL) (.col (wL + kR))).mp hev
    simp only [Expr.eval, hatL, hatR] at hnn heq
    exact ⟨heq, heq ▸ hnn⟩
  · have htc := test_of_mem_splitConjuncts ht hrl
    have hev : (Pred.eq (.col (wL + kR)) (.col kL)).eval (l ++ r) = some true := by
      cases h : (Pred.eq (.col (wL + kR)) (.col kL)).eval (l ++ r) with
      | none => simp [test, Truth.accept, h] at htc
      | some b => cases b <;> simp [test, Truth.accept, h] at htc; rfl
    have ⟨hnn, heq⟩ := (Pred.eq_spec (l ++ r) (.col (wL + kR)) (.col kL)).mp hev
    simp only [Expr.eval, hatL, hatR] at hnn heq
    exact ⟨heq.symm, hnn⟩

/-- If column `kR` is a `StrictKey` on `R` and the join predicate `q` forces matching rows to
agree on `(kL, kR)` with non-null right key, then every left row matches at most one right row. -/
theorem matchCount_le_one_of_strictKey {q : Pred} {L R : Table} {kL kR : Nat}
    (hkR : StrictKey R [kR])
    (hq : ∀ l ∈ L, ∀ r ∈ R, test q (l ++ r) = true →
      Row.atCol l kL = Row.atCol r kR ∧ Row.atCol r kR ≠ .null) :
    ∀ l ∈ L, matchCount q R l ≤ 1 := by
  intro l hl
  unfold matchCount
  have hfilt : StrictKey (R.filter fun r => test q (l ++ r)) [kR] := hkR.filter _
  cases h : R.filter (fun r => test q (l ++ r)) with
  | nil => simp
  | cons r₁ rest =>
    cases rest with
    | nil => simp
    | cons r₂ tl =>
      exfalso
      have hm₁ : r₁ ∈ R.filter (fun r => test q (l ++ r)) := by rw [h]; exact List.mem_cons_self ..
      have hm₂ : r₂ ∈ R.filter (fun r => test q (l ++ r)) := by
        rw [h]; exact List.mem_cons_of_mem r₁ (List.mem_cons_self ..)
      rcases List.mem_filter.mp hm₁ with ⟨hr₁, ht₁⟩
      rcases List.mem_filter.mp hm₂ with ⟨hr₂, ht₂⟩
      have heq₁ := (hq l hl r₁ hr₁ ht₁).1
      have heq₂ := (hq l hl r₂ hr₂ ht₂).1
      have hkeq : Row.atCol r₁ kR = Row.atCol r₂ kR := heq₁.symm.trans heq₂
      rw [h, StrictKey, List.map_cons, List.nodup_cons] at hfilt
      exact hfilt.1 (by simp [hkeq])

/-- General unique-key upper bound (including multi-column equijoins): whenever every left row
matches at most one right row (`UniqueKeyMatch q L R`), inner join cardinality is bounded by
`L.length`. -/
theorem innerJoin_length_le_left_of_uniqueKeyMatch {q : Pred} {L R : Table}
    (huniq : UniqueKeyMatch q L R) :
    (joinRows .inner q L R none).length ≤ L.length := by
  rw [inner_length_eq_sum]
  have hlen : L.length = (L.map fun _ => 1).sum := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega
  rw [hlen]
  exact sum_map_le_sum_map (matchCount q R) (fun _ => 1) L huniq

/-- Unique right-key upper bound `|L ⋈ R| ≤ |L|` for an inner join against a `StrictKey` on `R`. -/
theorem innerJoin_length_le_left_of_strictKey {q : Pred} {L R : Table} {kL kR : Nat}
    (hkR : StrictKey R [kR])
    (hq : ∀ l ∈ L, ∀ r ∈ R, test q (l ++ r) = true →
      Row.atCol l kL = Row.atCol r kR ∧ Row.atCol r kR ≠ .null) :
    (joinRows .inner q L R none).length ≤ L.length :=
  innerJoin_length_le_left_of_uniqueKeyMatch (matchCount_le_one_of_strictKey hkR hq)

/-- Exact inner join cardinality also equals the sum of per-right-row match counts. -/
theorem inner_length_eq_sum_right (q : Pred) (L R : Table) :
    (joinRows .inner q L R none).length =
      (R.map fun r => (L.filter fun l => test q (l ++ r)).length).sum := by
  rw [inner_length_eq_sum]
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    induction R with
    | nil => rfl
    | cons _ _ ih => simp [List.map_cons, List.sum_cons, ← ih]
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsplit : ∀ xs : Table,
        (xs.filter fun r => test q (l ++ r)).length +
          (xs.map fun r => (ls.filter fun l' => test q (l' ++ r)).length).sum =
        (xs.map fun r => ((l :: ls).filter fun l' => test q (l' ++ r)).length).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.filter_cons, List.filter_cons]
        cases test q (l ++ r) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    exact hsplit R

/-- Symmetric unique left-key upper bound `|L ⋈ R| ≤ |R|` for an inner join against a
`StrictKey` on `L`. -/
theorem innerJoin_length_le_right_of_strictKey {q : Pred} {L R : Table} {kL kR : Nat}
    (hkL : StrictKey L [kL])
    (hq : ∀ l ∈ L, ∀ r ∈ R, test q (l ++ r) = true →
      Row.atCol l kL = Row.atCol r kR ∧ Row.atCol r kR ≠ .null) :
    (joinRows .inner q L R none).length ≤ R.length := by
  rw [inner_length_eq_sum_right]
  have hlen : R.length = (R.map fun _ => 1).sum := by
    induction R with
    | nil => rfl
    | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; omega
  rw [hlen]
  apply sum_map_le_sum_map
  intro r hr
  have hfilt : StrictKey (L.filter fun l => test q (l ++ r)) [kL] := hkL.filter _
  cases h : L.filter (fun l => test q (l ++ r)) with
  | nil => simp
  | cons l₁ rest =>
    cases rest with
    | nil => simp
    | cons l₂ tl =>
      exfalso
      have hm₁ : l₁ ∈ L.filter (fun l => test q (l ++ r)) := by rw [h]; exact List.mem_cons_self ..
      have hm₂ : l₂ ∈ L.filter (fun l => test q (l ++ r)) := by
        rw [h]; exact List.mem_cons_of_mem l₁ (List.mem_cons_self ..)
      rcases List.mem_filter.mp hm₁ with ⟨hl₁, ht₁⟩
      rcases List.mem_filter.mp hm₂ with ⟨hl₂, ht₂⟩
      have heq₁ := (hq l₁ hl₁ r hr ht₁).1
      have heq₂ := (hq l₂ hl₂ r hr ht₂).1
      have hkeq : Row.atCol l₁ kL = Row.atCol l₂ kL := heq₁.trans heq₂.symm
      rw [h, StrictKey, List.map_cons, List.nodup_cons] at hfilt
      exact hfilt.1 (by simp [hkeq])

/-- Multi-column unique right-key upper bound `|L ⋈ R| ≤ |L|` whenever `q` binds every column of
a right-side `StrictKey` `rks` to a left column. -/
theorem innerJoin_length_le_left_of_strictKey_multi {q : Pred} {L R : Table}
    {wL : Nat} {rks : List Nat}
    (hw : ∀ l ∈ L, l.length = wL)
    (hkR : StrictKey R rks)
    (hbind : bindsRightKey wL q rks = true) :
    (joinRows .inner q L R none).length ≤ L.length :=
  innerJoin_length_le_left_of_uniqueKeyMatch
    (fun l hl => bindsRightKey_atMostOne hkR hbind (hw l hl))

/-! ## 2. Exact Key Frequency Formulas & `O = N + I - S` -/

/-- Pointwise identity underlying `O = N + I - S`. -/
theorem max_one_eq_add_sub_pos (m : Nat) :
    max 1 m = 1 + m - (if m > 0 then 1 else 0) := by
  split <;> omega

/-- General additive identity `O + S = N + I` for any join predicate `q`. -/
theorem left_add_semi_eq_left_add_inner (rw : Nat) (q : Pred) (L R : Table) :
    (joinRows (.left rw) q L R none).length + (joinRows .semi q L R none).length =
      L.length + (joinRows .inner q L R none).length := by
  rw [left_length_eq_sum, semi_length_eq_countP, countP_eq_sum_indicator, inner_length_eq_sum]
  induction L with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases hpos : matchCount q R l > 0
    · simp only [hpos, decide_true, ↓reduceIte]
      omega
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- General exact left-outer cardinality identity `O = N + I - S` for any join predicate `q`. -/
theorem left_length_eq_sub (rw : Nat) (q : Pred) (L R : Table) :
    (joinRows (.left rw) q L R none).length =
      L.length + (joinRows .inner q L R none).length - (joinRows .semi q L R none).length := by
  have h := left_add_semi_eq_left_add_inner rw q L R
  omega

/-- Exact inner equijoin cardinality computed from frequency maps (excluding `.null` keys). -/
def freqInnerCount (fL fR : List (Cell × Nat)) : Nat :=
  Statistics.freqInnerProduct
    (fL.filter fun p => p.1 != .null)
    (fR.filter fun p => p.1 != .null)

/-- Exact semijoin equijoin cardinality computed from frequency maps (excluding `.null` keys). -/
def freqSemiCount (fL fR : List (Cell × Nat)) : Nat :=
  Statistics.freqSemiCount
    (fL.filter fun p => p.1 != .null)
    (fR.filter fun p => p.1 != .null)

/-- Exact left-outer equijoin cardinality computed from total left row count `N` and exact
frequency maps `fL, fR` (excluding `.null` keys): null left rows (`N - ∑ fL`) each contribute `1`,
and each non-null key `k` contributes `fL(k) * max 1 (fR(k))`. -/
def freqLeftCount (N : Nat) (fL fR : List (Cell × Nat)) : Nat :=
  let fL' := fL.filter fun p => p.1 != .null
  let fR' := fR.filter fun p => p.1 != .null
  (N - Statistics.freqSum fL') +
    (fL'.map fun p => p.2 * max 1 (Statistics.freqLookup fR' p.1)).sum

private theorem freq_sum_max_one_add_semi (fL fR : List (Cell × Nat)) :
    (fL.map fun p => p.2 * max 1 (Statistics.freqLookup fR p.1)).sum +
      Statistics.freqSemiCount fL fR =
      Statistics.freqSum fL + Statistics.freqInnerProduct fL fR := by
  unfold Statistics.freqSemiCount Statistics.freqSum Statistics.freqInnerProduct
  induction fL with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hpos : 0 < Statistics.freqLookup fR p.1
    · have hmax : max 1 (Statistics.freqLookup fR p.1) = Statistics.freqLookup fR p.1 := by omega
      simp only [hpos, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hmax]
      omega
    · have hzero : Statistics.freqLookup fR p.1 = 0 := by omega
      have hmax : max 1 (Statistics.freqLookup fR p.1) = 1 := by omega
      rw [hmax, hzero]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.mul_one, Nat.mul_zero]
      omega

/-- Exact frequency-map identity `O = N + I - S` whenever the non-null left frequency sum
does not exceed `N`. -/
theorem freqLeftCount_eq_add_sub (N : Nat) (fL fR : List (Cell × Nat))
    (hN : Statistics.freqSum (fL.filter fun p => p.1 != .null) ≤ N) :
    freqLeftCount N fL fR = N + freqInnerCount fL fR - freqSemiCount fL fR := by
  unfold freqLeftCount freqInnerCount freqSemiCount
  dsimp only
  have h := freq_sum_max_one_add_semi
    (fL.filter fun p => p.1 != .null) (fR.filter fun p => p.1 != .null)
  omega

private theorem collectFreqs_filter_nonNull (t : Table) (c : Nat) :
    (Statistics.collectFreqs t c).filter (fun p => p.1 != .null) = Statistics.collectFreqs t c := by
  apply List.filter_eq_self.mpr
  intro p hp
  have hne := Statistics.collectFreqs_no_null t c p hp
  simp [bne_iff_ne, hne]

/-- `freqInnerCount` on collected frequencies equals inner equijoin cardinality (reusing
`SummonDB.Statistics.joinSummary_pairs`). -/
theorem freqInnerCount_collectFreqs_eq (wl kL kR : Nat) (L R : Table)
    (hw : ∀ a ∈ L, a.length = wl) (hkL : kL < wl) :
    freqInnerCount (Statistics.collectFreqs L kL) (Statistics.collectFreqs R kR) =
      (joinRows .inner (.eq (.col kL) (.col (wl + kR))) L R none).length := by
  unfold freqInnerCount
  rw [collectFreqs_filter_nonNull, collectFreqs_filter_nonNull]
  exact Statistics.joinSummary_pairs L R wl kL kR hw hkL

/-- `freqSemiCount` on collected frequencies equals semijoin equijoin cardinality. -/
theorem freqSemiCount_collectFreqs_eq (wl kL kR : Nat) (L R : Table)
    (hw : ∀ a ∈ L, a.length = wl) (hkL : kL < wl) :
    freqSemiCount (Statistics.collectFreqs L kL) (Statistics.collectFreqs R kR) =
      (joinRows .semi (.eq (.col kL) (.col (wl + kR))) L R none).length := by
  unfold freqSemiCount
  rw [collectFreqs_filter_nonNull, collectFreqs_filter_nonNull]
  exact (Statistics.semi_equijoin_length L R wl kL kR hw hkL).symm

/-- `freqLeftCount` on collected frequencies equals left-outer equijoin cardinality. -/
theorem left_equijoin_length_eq_freqLeftCount (rw wl kL kR : Nat) (L R : Table)
    (hw : ∀ a ∈ L, a.length = wl) (hkL : kL < wl) :
    (joinRows (.left rw) (.eq (.col kL) (.col (wl + kR))) L R none).length =
      freqLeftCount L.length (Statistics.collectFreqs L kL) (Statistics.collectFreqs R kR) := by
  have hN : Statistics.freqSum ((Statistics.collectFreqs L kL).filter fun p => p.1 != .null) ≤
      L.length := by
    rw [collectFreqs_filter_nonNull, Statistics.collectFreqs_sum]
    exact Statistics.nonNullCount_le_length L kL
  rw [freqLeftCount_eq_add_sub L.length _ _ hN,
    freqInnerCount_collectFreqs_eq wl kL kR L R hw hkL,
    freqSemiCount_collectFreqs_eq wl kL kR L R hw hkL,
    left_length_eq_sub]

/-- Direct link to `SummonDB.Statistics.joinSummary`: left outer equijoin cardinality equals
`N + (joinSummary L R kL kR).pairs - S`. -/
theorem left_equijoin_length_eq_joinSummary (rw wl kL kR : Nat) (L R : Table)
    (hw : ∀ a ∈ L, a.length = wl) (hkL : kL < wl) :
    (joinRows (.left rw) (.eq (.col kL) (.col (wl + kR))) L R none).length =
      L.length + (Statistics.joinSummary L R kL kR).pairs -
        freqSemiCount (Statistics.collectFreqs L kL) (Statistics.collectFreqs R kR) := by
  rw [Statistics.joinSummary_pairs L R wl kL kR hw hkL,
    freqSemiCount_collectFreqs_eq wl kL kR L R hw hkL,
    left_length_eq_sub]

/-! ## 3. Key Discovery & NULL-Aware Grouped Distinct `D(X)` -/

/-- `COUNT(DISTINCT c) = N` certifies both that `[c]` is a `StrictKey` and that column `c` is
non-null on every row of `t`. -/
theorem strictKey_of_countDistinct_eq_length (t : Table) (c : Nat)
    (h : (((t.filter (fun r => Row.atCol r c != .null)).map
      (fun r => Row.atCol r c)).eraseDups).length = t.length) :
    StrictKey t [c] ∧ NonNullOn t c := by
  set t' := t.filter (fun r => Row.atCol r c != .null)
  have h1 : ((t'.map (fun r => Row.atCol r c)).eraseDups).length ≤
      (t'.map (fun r => Row.atCol r c)).length := length_eraseDups_le _
  have h2 : (t'.map (fun r => Row.atCol r c)).length = t'.length := List.length_map ..
  have h3 : t'.length ≤ t.length := List.length_filter_le _ _
  have ht'_len : t'.length = t.length := by omega
  have ht'_eq : t' = t := filter_eq_self_of_length_eq _ ht'_len
  have hnn : NonNullOn t c := by
    intro r hr
    have hmem : r ∈ t' := ht'_eq.symm ▸ hr
    have hp := (List.mem_filter.mp hmem).2
    simpa [bne_iff_ne] using hp
  have herase_len : ((t.map (fun r => Row.atCol r c)).eraseDups).length =
      (t.map (fun r => Row.atCol r c)).length := by
    rw [← ht'_eq, h, List.length_map, ht'_len]
  have hnd : (t.map (fun r => Row.atCol r c)).Nodup :=
    nodup_of_eraseDups_length_eq herase_len
  have hsk : StrictKey t [c] := by
    unfold StrictKey
    have hmap : (t.map fun r => [c].map (Row.atCol r)) =
        (t.map fun r => Row.atCol r c).map (fun v => [v]) := by
      simp [List.map_map]
    rw [hmap]
    exact hnd.map (fun _ _ heq => List.cons.inj heq |>.1)
  exact ⟨hsk, hnn⟩

/-- Grouped distinct tuple count `D(cols)` on `t`, **including** NULL-bearing groups (matching
SQL `GROUP BY` semantics where NULLs group together). -/
def groupedDistinct (cols : List Nat) (t : Table) : Nat :=
  (t.map (fun r => cols.map (Row.atCol r))).eraseDups.length

/-- Exact functional dependency discovery from NULL-aware grouped distinct counts:
if `D(A ++ B) = D(A)`, then `A` functionally determines `B` across all rows of `t`. -/
theorem functionalDep_of_groupedDistinct_eq (A B : List Nat) (t : Table)
    (h : groupedDistinct (A ++ B) t = groupedDistinct A t) :
    ∀ r₁ ∈ t, ∀ r₂ ∈ t,
      A.map (Row.atCol r₁) = A.map (Row.atCol r₂) →
      B.map (Row.atCol r₁) = B.map (Row.atCol r₂) := by
  intro r₁ hr₁ r₂ hr₂ hA
  by_contra hB
  set S_AB := (t.map (fun r => (A ++ B).map (Row.atCol r))).eraseDups
  set S_A := (t.map (fun r => A.map (Row.atCol r))).eraseDups
  let projA : Row → Row := List.take A.length
  have hprojA_row : ∀ r : Row, projA ((A ++ B).map (Row.atCol r)) = A.map (Row.atCol r) := by
    intro r
    simp [projA, List.map_append, List.take_append_of_le_length]
  have hu₁ : (A ++ B).map (Row.atCol r₁) ∈ S_AB :=
    SetEq.mem_eraseDups.mpr (List.mem_map.mpr ⟨r₁, hr₁, rfl⟩)
  have hu₂ : (A ++ B).map (Row.atCol r₂) ∈ S_AB :=
    SetEq.mem_eraseDups.mpr (List.mem_map.mpr ⟨r₂, hr₂, rfl⟩)
  have hune : (A ++ B).map (Row.atCol r₁) ≠ (A ++ B).map (Row.atCol r₂) := by
    intro heq
    rw [List.map_append, List.map_append, hA] at heq
    exact hB (List.append_cancel_left heq)
  have hnot_nodup : ¬ (S_AB.map projA).Nodup := by
    intro hnd
    have hpair := List.pairwise_map.mp hnd
    -- Extract the distinct pair from S_AB via Pairwise
    have hcontra : ∀ {xs : List Row}, xs.Pairwise (fun u v => projA u ≠ projA v) →
        ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → projA u ≠ projA v := by
      intro xs hp
      induction xs with
      | nil => intro _ hu; nomatch hu
      | cons x rest ih =>
        rw [List.pairwise_cons] at hp
        intro u hu v hv huv
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl huv
        · exact hp.1 v hv'
        · exact Ne.symm (hp.1 u hu')
        · exact ih hp.2 u hu' v hv' huv
    exact hcontra hpair _ hu₁ _ hu₂ hune (by rw [hprojA_row, hprojA_row, hA])
  have hlt : (S_AB.map projA).eraseDups.length < (S_AB.map projA).length :=
    eraseDups_length_lt_of_not_nodup hnot_nodup
  have hsub : ∀ a ∈ S_A, a ∈ (S_AB.map projA).eraseDups := by
    intro a ha
    rcases List.mem_map.mp (SetEq.mem_eraseDups.mp ha) with ⟨r, hr, rfl⟩
    rw [SetEq.mem_eraseDups, List.mem_map]
    refine ⟨(A ++ B).map (Row.atCol r), ?_, hprojA_row r⟩
    exact SetEq.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hle : S_A.length ≤ (S_AB.map projA).eraseDups.length :=
    nodup_length_le_of_subset (SetEq.nodup_eraseDups _) hsub
  have hlen_eq : (S_AB.map projA).length = S_A.length := by
    rw [List.length_map]
    exact h
  omega

/-- Direct bridge to `FunctionalDep.holds` in `SummonDB.Metadata.Constraints.Catalog`. -/
theorem functionalDep_holds_of_groupedDistinct_eq (A : List Nat) (b : Nat) (t : Table)
    (h : groupedDistinct (A ++ [b]) t = groupedDistinct A t) :
    (FunctionalDep.mk A b).holds t := by
  intro r₁ hr₁ r₂ hr₂ hA
  have hB := functionalDep_of_groupedDistinct_eq A [b] t h r₁ hr₁ r₂ hr₂ hA
  exact List.cons.inj hB |>.1

/-- Explicit counterexample proving why `groupedDistinct` (including NULL groups) is mandatory:
on `t = [[.num 1, .null], [.num 1, .num 7]]`, non-null composite NDV of `[0, 1]` and non-null
NDV of column `0` are both `1` (equal!), YET `FunctionalDep.mk [0] 1` is FALSE (and indeed
`groupedDistinct [0, 1] t = 2 ≠ 1 = groupedDistinct [0] t`). -/
theorem nonNullCompositeNdv_not_fd :
    let t : Table := [[.num 1, .null], [.num 1, .num 7]]
    Statistics.compositeNDV t [0, 1] = 1 ∧
    Statistics.nonNullNDV t 0 = 1 ∧
    groupedDistinct [0, 1] t = 2 ∧
    groupedDistinct [0] t = 1 ∧
    ¬ (FunctionalDep.mk [0] 1).holds t := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro hfd
  have heq := hfd [.num 1, .null] (by simp) [.num 1, .num 7] (by simp) (by decide)
  simp [Row.atCol] at heq
  cases heq

/-! ## 4. Aggregates, Constants, and Order/Limit Simplifications -/

/-- Global `COUNT(*)` (empty key list, `sets = none`) always produces one typed row
`[Cell.num t.length]`, even when `t` is empty. -/
theorem globalCount_run_eq (t : Table) :
    (Grouping.mk [] none [{ fn := .count }]).run t = [[Cell.num t.length]] := by
  have hfilt2 : t.filter (test (.const true)) = t :=
    List.filter_eq_self.mpr (by intro _ _; rfl)
  simp [Grouping.run, AggCall.run, Aggregate.eval, SummonDB.count, orderRows, hfilt2,
    SummonDB.project]

/-- Zero nulls on column `c` implies `NonNullOn t c` and simplifies `WHERE c IS NOT NULL` to
the identity. -/
theorem nonNull_and_filter_isNotNull_of_nullCount_zero {t : Table} {c : Nat}
    (h : Statistics.nullCount t c = 0) :
    NonNullOn t c ∧ t.filter (test (.neg (.isNull (.col c)))) = t := by
  have hnn : NonNullOn t c := by
    intro r hr hnull
    have hmem : Cell.null ∈ Statistics.columnCells t c :=
      List.mem_map.mpr ⟨r, hr, hnull⟩
    have hpos : 0 < Statistics.nullCount t c := List.count_pos_iff.mpr hmem
    omega
  refine ⟨hnn, List.filter_eq_self.mpr ?_⟩
  intro r hr
  have hne := hnn r hr
  simp [test, Pred.eval, Expr.eval, Truth.accept, hne]

/-- Unfiltered `COUNT(col)` equals `Cell.num (nonNullCount t col)`. -/
theorem countExpr_eq_nonNullCount (t : Table) (c : Nat) :
    (AggCall.mk (.countExpr (.col c)) false (.const true) []).run t =
      Cell.num (Statistics.nonNullCount t c) := by
  have hfilt : t.filter (test (.const true)) = t :=
    List.filter_eq_self.mpr (by intro _ _; rfl)
  simp [AggCall.run, Aggregate.eval, SummonDB.count, orderRows, hfilt,
    Statistics.nonNullCount_eq_present]

/-- Upper bound `t.length ≤ offset` certifies that `OFFSET` yields an empty table. -/
theorem limit_drop_eq_nil_of_le_offset (keys : List SortKey) (offset : Nat)
    (fetch : Option Nat) {t : Table} (h : t.length ≤ offset) :
    limitRows fetch ((orderRows keys t).drop offset) = [] := by
  have hlen : (orderRows keys t).length = t.length := (orderRows_perm keys t).length_eq
  have hdrop : (orderRows keys t).drop offset = [] :=
    List.drop_eq_nil_of_le (hlen ▸ h)
  rw [hdrop]
  cases fetch <;> simp [limitRows]

/-- Zero offset with `fetch ≥ t.length` removes the fetch while preserving the sorted output. -/
theorem limit_eq_self_of_le_fetch (keys : List SortKey) (n : Nat) {t : Table}
    (h : t.length ≤ n) :
    limitRows (some n) ((orderRows keys t).drop 0) = orderRows keys t := by
  have hlen : (orderRows keys t).length = t.length := (orderRows_perm keys t).length_eq
  simp only [List.drop_zero, limitRows]
  exact List.take_of_length_le (hlen ▸ h)

/-- Upper bound `t.length ≤ 1` certifies that sorting is a no-op (`orderRows keys t = t`). -/
theorem orderRows_eq_self_of_length_le_one (keys : List SortKey) {t : Table}
    (h : t.length ≤ 1) : orderRows keys t = t := by
  have hperm := orderRows_perm keys t
  cases t with
  | nil => exact hperm.eq_nil
  | cons r rest =>
    cases rest with
    | nil => exact hperm.eq_singleton
    | cons _ _ => simp at h

/-! ## 5. Singleton Groups (`G = N`), Q11 Group-Size Bounds & Dense Integral Keys -/

/-- When `groupedDistinct keys t = t.length`, `keys` is a `StrictKey` of `t`. -/
theorem strictKey_of_groupedDistinct_eq_length (keys : List Nat) (t : Table)
    (h : groupedDistinct keys t = t.length) : StrictKey t keys := by
  unfold groupedDistinct at h
  have hlen : (t.map (fun r => keys.map (Row.atCol r))).eraseDups.length =
      (t.map (fun r => keys.map (Row.atCol r))).length := by
    rw [List.length_map]; exact h
  exact nodup_of_eraseDups_length_eq hlen

private theorem filter_key_length_of_nodup {α β : Type} [BEq β] [LawfulBEq β]
    (key : α → β) :
    ∀ {xs : List α}, (xs.map key).Nodup →
      (∀ k ∈ xs.map key, (xs.filter fun r => key r == k).length = 1) ∧
      (∀ k, k ∉ xs.map key → (xs.filter fun r => key r == k).length = 0)
  | [], _ => ⟨(fun _ hk => nomatch hk), (fun _ _ => rfl)⟩
  | a :: as, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ih_in, ih_out⟩ := filter_key_length_of_nodup key hnd.2
    constructor
    · intro k hk
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hk with rfl | hmem
      · simp [ih_out (key a) hnd.1]
      · have hne : key a ≠ k := fun heq => hnd.1 (heq ▸ hmem)
        simp [beq_false_of_ne hne, ih_in k hmem]
    · intro k hk
      have hne : key a ≠ k := fun heq => hk (heq ▸ List.mem_cons_self ..)
      have hnot : k ∉ as.map key := fun hm => hk (List.mem_cons_of_mem _ hm)
      simp [List.filter_cons, beq_false_of_ne hne, ih_out k hnot]

/-- `G = N` (`groupedDistinct keys t = t.length`) implies every group has size exactly `1`. -/
theorem singletonGroups_of_groupCount_eq_length (keys : List Nat) (t : Table)
    (h : groupedDistinct keys t = t.length) :
    ∀ k ∈ (t.map (fun r => keys.map (Row.atCol r))).eraseDups,
      (t.filter fun r => keys.map (Row.atCol r) == k).length = 1 := by
  have hsk := strictKey_of_groupedDistinct_eq_length keys t h
  intro k hk
  exact (filter_key_length_of_nodup (fun r => keys.map (Row.atCol r)) hsk).1
    k (SetEq.mem_eraseDups.mp hk)

private theorem length_le_sum_of_pos :
    ∀ {gs : List Nat}, (∀ g ∈ gs, g ≥ 1) → gs.length ≤ gs.sum
  | [], _ => Nat.le_refl 0
  | a :: as, hpos => by
    have ha := hpos a (List.mem_cons_self ..)
    have ih := length_le_sum_of_pos (fun g hg => hpos g (List.mem_cons_of_mem a hg))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem mem_add_length_le_sum_add_one :
    ∀ {gs : List Nat}, (∀ g ∈ gs, g ≥ 1) → ∀ g ∈ gs, g + gs.length ≤ gs.sum + 1
  | [], _, _, hg => nomatch hg
  | a :: as, hpos, g, hg => by
    have ha := hpos a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x ≥ 1 := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · have hle := length_le_sum_of_pos has
      omega
    · have ih := mem_add_length_le_sum_add_one has g hg'
      omega

private theorem two_mul_length_le_sum_add_singletons :
    ∀ {gs : List Nat}, (∀ g ∈ gs, g ≥ 1) → 2 * gs.length ≤ gs.sum + gs.countP (· == 1)
  | [], _ => by simp
  | a :: as, hpos => by
    have ha := hpos a (List.mem_cons_self ..)
    have ih := two_mul_length_le_sum_add_singletons
      (fun g hg => hpos g (List.mem_cons_of_mem a hg))
    simp only [List.length_cons, List.sum_cons, List.countP_cons]
    by_cases h1 : a = 1
    · subst h1; simp; omega
    · have hbeq : (a == 1) = false := beq_false_of_ne h1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

/-- Q11 group-size bounds: `G` nonempty groups summing to `N` rows satisfy
1. every group has size at most `N - G + 1`, and
2. at least `2 * G - N` groups are singletons (truncated at `0` in `Nat`). -/
theorem groupSize_bounds {gs : List Nat} {G N : Nat}
    (hpos : ∀ g ∈ gs, g ≥ 1) (hlen : gs.length = G) (hsum : gs.sum = N) :
    (∀ g ∈ gs, g ≤ N - G + 1) ∧ 2 * G - N ≤ gs.countP (· == 1) := by
  have hle : G ≤ N := by
    rw [← hlen, ← hsum]
    exact length_le_sum_of_pos hpos
  constructor
  · intro g hg
    have h1 := mem_add_length_le_sum_add_one hpos g hg
    rw [hlen, hsum] at h1
    omega
  · have h2 := two_mul_length_le_sum_add_singletons hpos
    rw [hlen, hsum] at h2
    omega

/-- Dense integral key certificate: if `S : List Int` is duplicate-free, bounded inside `[lo, hi]`,
and has cardinality `(hi - lo + 1).toNat`, then `S` contains every integer in `[lo, hi]`
(certifying dense direct-addressed lookup). -/
theorem denseIntegralKey_of_count_eq_span {S : List Int} {lo hi : Int}
    (hnd : S.Nodup)
    (hbounds : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (hlen : S.length = (hi - lo + 1).toNat) :
    ∀ x : Int, lo ≤ x ∧ x ≤ hi → x ∈ S := by
  intro x ⟨hlo, hhi⟩
  by_contra hxnot
  set len := (hi - lo + 1).toNat
  set dom : List Int := (List.range len).map (fun (i : Nat) => lo + Int.ofNat i)
  have hmem_dom : ∀ z : Int, lo ≤ z ∧ z ≤ hi → z ∈ dom := by
    intro z ⟨hzlo, hzhi⟩
    refine List.mem_map.mpr ⟨(z - lo).toNat, ?_, ?_⟩
    · rw [List.mem_range]
      omega
    · rw [Int.ofNat_eq_coe]; omega
  have hx_dom : x ∈ dom := hmem_dom x ⟨hlo, hhi⟩
  have hsub : ∀ y ∈ S, y ∈ dom.erase x := by
    intro y hy
    have hne : y ≠ x := fun heq => hxnot (heq ▸ hy)
    exact (List.mem_erase_of_ne hne).mpr (hmem_dom y (hbounds y hy))
  have hle := nodup_length_le_of_subset hnd hsub
  have herase : (dom.erase x).length = dom.length - 1 := List.length_erase_of_mem hx_dom
  have hdom_len : dom.length = len := by simp [dom]
  have hpos : 0 < dom.length := List.length_pos_of_mem hx_dom
  omega

end SummonDB.DAG
