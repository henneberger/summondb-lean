import SummonDB.Rules.Predicate.Contradiction

namespace SummonDB

/-!
# Range, Arithmetic-Comparison, and Transitive Inequality Laws

Provides:
1. Exact `Cell.compare?` / `Cell.sqlGt` symmetry, equality, and non-strict (`≤` / `≥`) order laws.
2. Unconditional 3-valued arithmetic comparison normalization (`Pred.normalizeArithCmp`),
   safe in `Scalar.visit`, plus filter-context arithmetic reductions (`Pred.normalizeArithFilter`),
   safe in `Scalar.condition`.
3. Non-strict range contradiction detection (`Pred.rangeContradiction`), transitive strict
   inequality closure (`Pred.gtChainContradiction`), and bounded equivalence closure
   (`Pred.eqClosure`) for reuse by join and graph rules (Owners 09 and 14).
4. Extended range implication (`Pred.rangeImplies`) covering negated comparisons (`¬(a > b)`,
   `¬(a = b)`, `¬(notDistinct a b)`).
-/

/-! ## 1. Cell Order & Non-Strict Comparison Lemmas -/

private theorem ord_swap_eq {α : Type} [Ord α] [Std.OrientedOrd α] (x y : α) :
    compare y x = (compare x y).swap :=
  Std.OrientedOrd.eq_swap

private theorem uint8_cmp_swap' (a b : UInt8) : compare a b = (compare b a).swap := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬ (b < a) := Nat.not_lt.mpr (Nat.le_of_lt h1)
    have h3 : b ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ h1
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1)
        (fun h => h2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))
      simp [h1, h2, h3]

private theorem uint8_cmp_eq' (a b : UInt8) (h : compare a b = .eq) : a = b := by
  simp only [compare, compareOfLessAndEq] at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

private theorem list_lex_swap {α : Type} (cmp : α → α → Ordering)
    (hswap : ∀ a b, cmp a b = (cmp b a).swap) :
    ∀ (xs ys : List α), List.compareLex cmp ys xs = (List.compareLex cmp xs ys).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
    simp only [List.compareLex]
    have hba := hswap b a
    cases hab : cmp a b with
    | lt => rw [hab] at hba; simp [hba]
    | gt => rw [hab] at hba; simp [hba]
    | eq => rw [hab] at hba; simp [hba, list_lex_swap cmp hswap xs ys]

private theorem list_lex_eq {α : Type} (cmp : α → α → Ordering)
    (heq : ∀ a b, cmp a b = .eq → a = b) :
    ∀ {xs ys : List α}, List.compareLex cmp xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [List.compareLex] at h
  | _ :: _, [], h => by simp [List.compareLex] at h
  | a :: xs, b :: ys, h => by
    simp only [List.compareLex] at h
    cases hab : cmp a b with
    | lt => rw [hab] at h; contradiction
    | gt => rw [hab] at h; contradiction
    | eq =>
      rw [hab] at h
      rw [heq a b hab, list_lex_eq cmp heq h]

private theorem Cell.compare?_swap_local {x y : Cell} {o : Ordering} (h : x.compare? y = some o) :
    y.compare? x = some o.swap := by
  cases x with
  | array _ | record _ | map _ => simp [compare?] at h
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> simp [compare?] at h
    | scalar b =>
      cases a with
      | null => simp [compare?] at h
      | num qa =>
        cases b with
        | num qb =>
          simp only [compare?, Option.some.injEq] at h ⊢
          by_cases h1 : qa < qb
          · rw [if_pos h1] at h; subst h
            have h2 : ¬ (qb < qa) := not_lt.mpr h1.le
            have h3 : qb ≠ qa := ne_of_gt h1
            simp [h2, h3]
          · by_cases h2 : qa = qb
            · subst h2; simp at h; subst h; simp
            · rw [if_neg h1, if_neg h2] at h; subst h
              have h3 : qb < qa := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
              simp [h3]
        | _ => simp [compare?] at h
      | bool ba =>
        cases b with
        | bool bb => revert h; cases ba <;> cases bb <;> cases o <;> decide
        | _ => simp [compare?] at h
      | binary bsa =>
        cases b with
        | binary bsb =>
          simp only [compare?, Option.some.injEq] at h ⊢
          rw [← h]
          exact list_lex_swap compare uint8_cmp_swap' bsa bsb
        | _ => simp [compare?] at h
      | text _ | date _ | timestamp _ | interval _ =>
        cases b <;> first
          | (simp only [compare?, Option.some.injEq] at h ⊢; rw [← h]; exact ord_swap_eq _ _)
          | (simp [compare?] at h)

theorem Cell.compare?_eq_imp_eq {x y : Cell} (h : x.compare? y = some .eq) : x = y := by
  cases x with
  | array _ | record _ | map _ => simp [compare?] at h
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> simp [compare?] at h
    | scalar b =>
      cases a with
      | null => simp [compare?] at h
      | num qa =>
        cases b with
        | num qb =>
          simp only [compare?, Option.some.injEq] at h
          split at h
          · contradiction
          · split at h
            · next heq => subst heq; rfl
            · contradiction
        | _ => simp [compare?] at h
      | bool ba =>
        cases b with
        | bool bb => revert h; cases ba <;> cases bb <;> decide
        | _ => simp [compare?] at h
      | text sa =>
        cases b with
        | text sb =>
          simp only [compare?, Option.some.injEq] at h
          have heq : sa = sb := Std.LawfulEqOrd.eq_of_compare h
          subst heq; rfl
        | _ => simp [compare?] at h
      | binary bsa =>
        cases b with
        | binary bsb =>
          simp only [compare?, Option.some.injEq] at h
          rw [list_lex_eq compare uint8_cmp_eq' h]
        | _ => simp [compare?] at h
      | date da =>
        cases b with
        | date db =>
          simp only [compare?, Option.some.injEq] at h
          rw [Std.LawfulEqOrd.eq_of_compare h]
        | _ => simp [compare?] at h
      | timestamp da =>
        cases b with
        | timestamp db =>
          simp only [compare?, Option.some.injEq] at h
          rw [Std.LawfulEqOrd.eq_of_compare h]
        | _ => simp [compare?] at h
      | interval da =>
        cases b with
        | interval db =>
          simp only [compare?, Option.some.injEq] at h
          rw [Std.LawfulEqOrd.eq_of_compare h]
        | _ => simp [compare?] at h

theorem Cell.sqlGt_eq_some_false {x y : Cell} :
    x.sqlGt y = some false ↔ x.compare? y = some .lt ∨ x.compare? y = some .eq := by
  unfold sqlGt
  cases h : x.compare? y with
  | none => simp
  | some o => cases o <;> simp

/-- `x ≥ y` in SQL ordered scalar semantics (meaning `y.sqlGt x = some false`). -/
theorem Cell.sqlGe_iff {x y : Cell} :
    y.sqlGt x = some false ↔ x.compare? y = some .gt ∨ x.compare? y = some .eq := by
  rw [sqlGt_eq_some_false]
  constructor
  · rintro (h | h)
    · exact Or.inl (compare?_swap_local h)
    · exact Or.inr (compare?_swap_local h)
  · rintro (h | h)
    · exact Or.inl (compare?_swap_local h)
    · exact Or.inr (compare?_swap_local h)

/-- Helper: `v1 ≥ v2` check on literal cells (`v1 == v2 || v1.sqlGt v2 == some true`). -/
def Cell.geLit (v1 v2 : Cell) : Bool :=
  (v1 == v2) || (v1.sqlGt v2 == some true)

theorem Cell.geLit_spec {v1 v2 : Cell} (h : v1.geLit v2 = true) :
    v1 = v2 ∨ v1.sqlGt v2 = some true := by
  simpa [geLit, Bool.or_eq_true, beq_iff_eq] using h

theorem Cell.sqlGt_of_gt_ge {x y z : Cell}
    (h1 : x.sqlGt y = some true) (h2 : y.geLit z = true) :
    x.sqlGt z = some true := by
  rcases geLit_spec h2 with rfl | hgt
  · exact h1
  · exact sqlGt_trans h1 hgt

theorem Cell.sqlGt_of_ge_gt {x y z : Cell}
    (h1 : x.geLit y = true) (h2 : y.sqlGt z = some true) :
    x.sqlGt z = some true := by
  rcases geLit_spec h1 with rfl | hgt
  · exact h2
  · exact sqlGt_trans hgt h2

theorem Cell.sqlGe_of_gt {x y : Cell} (h : x.sqlGt y = some true) :
    y.sqlGt x = some false :=
  sqlGe_iff.mpr (Or.inl (sqlGt_eq_some_true.mp h))

theorem Cell.sqlGe_trans_gt {x y z : Cell}
    (h1 : y.sqlGt x = some false) (h2 : y.sqlGt z = some true) :
    x.sqlGt z = some true := by
  rcases sqlGe_iff.mp h1 with hgt | heq
  · exact sqlGt_trans (sqlGt_eq_some_true.mpr hgt) h2
  · rw [compare?_eq_imp_eq heq]; exact h2

theorem Cell.gt_trans_sqlGe {x y z : Cell}
    (h1 : x.sqlGt y = some true) (h2 : z.sqlGt y = some false) :
    x.sqlGt z = some true := by
  rcases sqlGe_iff.mp h2 with hgt | heq
  · exact sqlGt_trans h1 (sqlGt_eq_some_true.mpr hgt)
  · rw [← compare?_eq_imp_eq heq]; exact h1

theorem Cell.sqlGe_trans {x y z : Cell}
    (h1 : y.sqlGt x = some false) (h2 : z.sqlGt y = some false) :
    z.sqlGt x = some false := by
  rcases sqlGe_iff.mp h1 with hgt1 | heq1
  · exact sqlGe_of_gt (gt_trans_sqlGe (sqlGt_eq_some_true.mpr hgt1) h2)
  · rw [compare?_eq_imp_eq heq1]; exact h2

theorem Cell.sqlGe_antisymm {x y : Cell}
    (h1 : y.sqlGt x = some false) (h2 : x.sqlGt y = some false) :
    x = y := by
  rcases sqlGe_iff.mp h1 with hgt1 | heq1
  · rcases sqlGe_iff.mp h2 with hgt2 | heq2
    · exact False.elim (compare?_asymm_gt hgt1 hgt2)
    · exact (compare?_eq_imp_eq heq2).symm
  · exact compare?_eq_imp_eq heq1

theorem Cell.sqlGt_ne_of_gt {x y : Cell} (h : x.sqlGt y = some true) :
    x.sqlEq y = some false := by
  have ⟨hx, hy⟩ := sqlGt_isSome_nonnull h
  have hne : x ≠ y := fun heq => by subst heq; exact sqlGt_irrefl _ h
  simp [sqlEq, hx, hy, hne]

theorem Cell.sqlEq_of_ge_ge {x y : Cell}
    (h1 : y.sqlGt x = some false) (h2 : x.sqlGt y = some false) :
    x.sqlEq y = some true := by
  have heq := sqlGe_antisymm h1 h2
  have ⟨_, hx⟩ := sqlGt_isSome_nonnull h1
  subst heq
  simp [sqlEq, hx]

/-! ## 2. Arithmetic Comparison Rearrangement (3VL & Filter Context) -/

private theorem rat_div_lt_of_neg {q k c : ℚ} (hk : k < 0) :
    c / k < q ↔ q * k < c := by
  have hpos : 0 < -k := neg_pos.mpr hk
  have h1 : (-c) / (-k) = c / k := neg_div_neg_eq c k
  have h2 : (-q) * (-k) = q * k := neg_mul_neg q k
  rw [← h1, div_lt_iff₀ hpos]
  constructor
  · intro h
    have h' : -(q * k) > -c := by simpa [mul_neg] using h
    exact neg_lt_neg_iff.mp h'
  · intro h
    have h' : -c < -(q * k) := neg_lt_neg h
    simpa [mul_neg] using h'

private theorem rat_lt_div_of_neg {q k c : ℚ} (hk : k < 0) :
    q < c / k ↔ c < q * k := by
  have hpos : 0 < -k := neg_pos.mpr hk
  have h1 : (-c) / (-k) = c / k := neg_div_neg_eq c k
  rw [← h1, lt_div_iff₀ hpos]
  constructor
  · intro h
    have h' : -(q * k) < -c := by simpa [mul_neg] using h
    exact neg_lt_neg_iff.mp h'
  · intro h
    have h' : -(q * k) < -c := neg_lt_neg h
    simpa [mul_neg] using h'

private theorem num_sqlGt_add_left (x : Cell) (c₁ c₂ : ℚ) :
    (Cell.arith (· + ·) x (.num c₁)).sqlGt (.num c₂) = x.sqlGt (.num (c₂ - c₁)) := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlGt, Cell.compare?, Option.map_some,
        Option.some.injEq]
      by_cases h1 : q + c₁ < c₂
      · have h1' : q < c₂ - c₁ := lt_sub_iff_add_lt.mpr h1
        simp [h1, h1']
      · by_cases h2 : q + c₁ = c₂
        · have h2' : q = c₂ - c₁ := eq_sub_of_add_eq h2
          have h1' : ¬ (q < c₂ - c₁) := fun hl => h1 (lt_sub_iff_add_lt.mp hl)
          simp [h1, h2, h1', h2']
        · have h1' : ¬ (q < c₂ - c₁) := fun hl => h1 (lt_sub_iff_add_lt.mp hl)
          have h2' : q ≠ c₂ - c₁ := fun he => h2 (by rw [he, sub_add_cancel])
          simp [h1, h2, h1', h2']
    | _ => simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]

private theorem num_sqlGt_add_right (x : Cell) (c₁ c₂ : ℚ) :
    (Cell.num c₂).sqlGt (Cell.arith (· + ·) x (.num c₁)) = (Cell.num (c₂ - c₁)).sqlGt x := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlGt, Cell.compare?, Option.map_some,
        Option.some.injEq]
      by_cases h1 : c₂ < q + c₁
      · have h1' : c₂ - c₁ < q := sub_lt_iff_lt_add.mpr h1
        simp [h1, h1']
      · by_cases h2 : c₂ = q + c₁
        · have h2' : c₂ - c₁ = q := sub_eq_of_eq_add h2
          have h1' : ¬ (c₂ - c₁ < q) := fun hl => h1 (sub_lt_iff_lt_add.mp hl)
          simp [h1, h2, h1', h2']
        · have h1' : ¬ (c₂ - c₁ < q) := fun hl => h1 (sub_lt_iff_lt_add.mp hl)
          have h2' : c₂ - c₁ ≠ q := fun he => h2 (by rw [← he, sub_add_cancel])
          simp [h1, h2, h1', h2']
    | _ => simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]

private theorem num_sqlGt_mul_pos_left (x : Cell) {k : ℚ} (hk : 0 < k) (c₂ : ℚ) :
    (Cell.arith (· * ·) x (.num k)).sqlGt (.num c₂) = x.sqlGt (.num (c₂ / k)) := by
  have hkne : k ≠ 0 := ne_of_gt hk
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlGt, Cell.compare?, Option.map_some,
        Option.some.injEq]
      by_cases h1 : q * k < c₂
      · have h1' : q < c₂ / k := (lt_div_iff₀ hk).mpr h1
        simp [h1, h1']
      · by_cases h2 : q * k = c₂
        · have h2' : q = c₂ / k := (eq_div_iff hkne).mpr h2
          have h1' : ¬ (q < c₂ / k) := fun hl => h1 ((lt_div_iff₀ hk).mp hl)
          rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
        · have h1' : ¬ (q < c₂ / k) := fun hl => h1 ((lt_div_iff₀ hk).mp hl)
          have h2' : q ≠ c₂ / k := fun he => h2 ((eq_div_iff hkne).mp he)
          simp [h1, h2, h1', h2']
    | _ => simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]

private theorem num_sqlGt_mul_neg_left (x : Cell) {k : ℚ} (hk : k < 0) (c₂ : ℚ) :
    (Cell.arith (· * ·) x (.num k)).sqlGt (.num c₂) = (Cell.num (c₂ / k)).sqlGt x := by
  have hkne : k ≠ 0 := ne_of_lt hk
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlGt, Cell.compare?, Option.map_some,
        Option.some.injEq]
      by_cases h1 : q * k < c₂
      · have h1' : c₂ / k < q := (rat_div_lt_of_neg hk).mpr h1
        simp [h1, h1']
      · by_cases h2 : q * k = c₂
        · have h2' : c₂ / k = q := ((eq_div_iff hkne).mpr h2).symm
          have h1' : ¬ (c₂ / k < q) := fun hl => h1 ((rat_div_lt_of_neg hk).mp hl)
          simp [h1, h2, h1', h2']
        · have h1' : ¬ (c₂ / k < q) := fun hl => h1 ((rat_div_lt_of_neg hk).mp hl)
          have h2' : c₂ / k ≠ q := fun he => h2 ((eq_div_iff hkne).mp he.symm)
          simp [h1, h2, h1', h2']
    | _ => simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]

private theorem num_sqlGt_mul_pos_right (x : Cell) {k : ℚ} (hk : 0 < k) (c₂ : ℚ) :
    (Cell.num c₂).sqlGt (Cell.arith (· * ·) x (.num k)) = (Cell.num (c₂ / k)).sqlGt x := by
  have hkne : k ≠ 0 := ne_of_gt hk
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlGt, Cell.compare?, Option.map_some,
        Option.some.injEq]
      by_cases h1 : c₂ < q * k
      · have h1' : c₂ / k < q := (div_lt_iff₀ hk).mpr h1
        simp [h1, h1']
      · by_cases h2 : c₂ = q * k
        · have h2' : c₂ / k = q := ((eq_div_iff hkne).mpr h2.symm).symm
          have h1' : ¬ (c₂ / k < q) := fun hl => h1 ((div_lt_iff₀ hk).mp hl)
          rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
        · have h1' : ¬ (c₂ / k < q) := fun hl => h1 ((div_lt_iff₀ hk).mp hl)
          have h2' : c₂ / k ≠ q := fun he => h2 (((eq_div_iff hkne).mp he.symm).symm)
          simp [h1, h2, h1', h2']
    | _ => simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]

private theorem num_sqlGt_mul_neg_right (x : Cell) {k : ℚ} (hk : k < 0) (c₂ : ℚ) :
    (Cell.num c₂).sqlGt (Cell.arith (· * ·) x (.num k)) = x.sqlGt (.num (c₂ / k)) := by
  have hkne : k ≠ 0 := ne_of_lt hk
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlGt, Cell.compare?, Option.map_some,
        Option.some.injEq]
      by_cases h1 : c₂ < q * k
      · have h1' : q < c₂ / k := (rat_lt_div_of_neg hk).mpr h1
        simp [h1, h1']
      · by_cases h2 : c₂ = q * k
        · have h2' : q = c₂ / k := (eq_div_iff hkne).mpr h2.symm
          have h1' : ¬ (q < c₂ / k) := fun hl => h1 ((rat_lt_div_of_neg hk).mp hl)
          rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
        · have h1' : ¬ (q < c₂ / k) := fun hl => h1 ((rat_lt_div_of_neg hk).mp hl)
          have h2' : q ≠ c₂ / k := fun he => h2 (((eq_div_iff hkne).mp he).symm)
          simp [h1, h2, h1', h2']
    | _ => simp [Cell.arith, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null]

private def asNumLit? : Expr → Option ℚ
  | .lit (.scalar (.num q)) => some q
  | _ => none

private theorem asNumLit?_spec {e : Expr} {q : ℚ} (h : asNumLit? e = some q) :
    e = .lit (.num q) := by
  cases e with
  | lit v =>
    cases v with
    | scalar s =>
      cases s with
      | num x => cases h; rfl
      | _ => cases h
    | _ => cases h
  | _ => cases h

private def normalizeGtRightNum (lhs : Expr) (c₂ : ℚ) : Pred :=
  match lhs with
  | .add a b =>
    match asNumLit? b with
    | some c₁ => .gt a (.lit (.num (c₂ - c₁)))
    | none => match asNumLit? a with
      | some c₁ => .gt b (.lit (.num (c₂ - c₁)))
      | none => .gt (.add a b) (.lit (.num c₂))
  | .mul a b =>
    match asNumLit? b with
    | some k =>
      if 0 < k then .gt a (.lit (.num (c₂ / k)))
      else if k < 0 then .gt (.lit (.num (c₂ / k))) a
      else .gt (.mul a b) (.lit (.num c₂))
    | none => match asNumLit? a with
      | some k =>
        if 0 < k then .gt b (.lit (.num (c₂ / k)))
        else if k < 0 then .gt (.lit (.num (c₂ / k))) b
        else .gt (.mul a b) (.lit (.num c₂))
      | none => .gt (.mul a b) (.lit (.num c₂))
  | e => .gt e (.lit (.num c₂))

private def normalizeGtLeftNum (c₂ : ℚ) (rhs : Expr) : Pred :=
  match rhs with
  | .add a b =>
    match asNumLit? b with
    | some c₁ => .gt (.lit (.num (c₂ - c₁))) a
    | none => match asNumLit? a with
      | some c₁ => .gt (.lit (.num (c₂ - c₁))) b
      | none => .gt (.lit (.num c₂)) (.add a b)
  | .mul a b =>
    match asNumLit? b with
    | some k =>
      if 0 < k then .gt (.lit (.num (c₂ / k))) a
      else if k < 0 then .gt a (.lit (.num (c₂ / k)))
      else .gt (.lit (.num c₂)) (.mul a b)
    | none => match asNumLit? a with
      | some k =>
        if 0 < k then .gt (.lit (.num (c₂ / k))) b
        else if k < 0 then .gt b (.lit (.num (c₂ / k)))
        else .gt (.lit (.num c₂)) (.mul a b)
      | none => .gt (.lit (.num c₂)) (.mul a b)
  | e => .gt (.lit (.num c₂)) e

private theorem normalizeGtRightNum_eval (r : Row) (lhs : Expr) (c₂ : ℚ) :
    (normalizeGtRightNum lhs c₂).eval r = (Pred.gt lhs (.lit (.num c₂))).eval r := by
  cases lhs with
  | add a b =>
    dsimp only [normalizeGtRightNum]
    cases hb : asNumLit? b with
    | some c₁ =>
      rw [asNumLit?_spec hb]
      exact (num_sqlGt_add_left (a.eval r) c₁ c₂).symm
    | none =>
      cases ha : asNumLit? a with
      | some c₁ =>
        rw [asNumLit?_spec ha]
        change (b.eval r).sqlGt (.num (c₂ - c₁)) =
          (Cell.arith (· + ·) (.num c₁) (b.eval r)).sqlGt (.num c₂)
        rw [Cell.arith_comm (· + ·) add_comm, num_sqlGt_add_left]
      | none => rfl
  | mul a b =>
    dsimp only [normalizeGtRightNum]
    cases hb : asNumLit? b with
    | some k =>
      rw [asNumLit?_spec hb]
      dsimp only
      split
      · next hk => exact (num_sqlGt_mul_pos_left (a.eval r) hk c₂).symm
      · split
        · next hk => exact (num_sqlGt_mul_neg_left (a.eval r) hk c₂).symm
        · rfl
    | none =>
      cases ha : asNumLit? a with
      | some k =>
        rw [asNumLit?_spec ha]
        dsimp only
        split
        · next hk =>
          change (b.eval r).sqlGt (.num (c₂ / k)) =
            (Cell.arith (· * ·) (.num k) (b.eval r)).sqlGt (.num c₂)
          rw [Cell.arith_comm (· * ·) mul_comm, num_sqlGt_mul_pos_left _ hk]
        · split
          · next hk =>
            change (Cell.num (c₂ / k)).sqlGt (b.eval r) =
              (Cell.arith (· * ·) (.num k) (b.eval r)).sqlGt (.num c₂)
            rw [Cell.arith_comm (· * ·) mul_comm, num_sqlGt_mul_neg_left _ hk]
          · rfl
      | none => rfl
  | _ => rfl

private theorem normalizeGtLeftNum_eval (r : Row) (c₂ : ℚ) (rhs : Expr) :
    (normalizeGtLeftNum c₂ rhs).eval r = (Pred.gt (.lit (.num c₂)) rhs).eval r := by
  cases rhs with
  | add a b =>
    dsimp only [normalizeGtLeftNum]
    cases hb : asNumLit? b with
    | some c₁ =>
      rw [asNumLit?_spec hb]
      exact (num_sqlGt_add_right (a.eval r) c₁ c₂).symm
    | none =>
      cases ha : asNumLit? a with
      | some c₁ =>
        rw [asNumLit?_spec ha]
        change (Cell.num (c₂ - c₁)).sqlGt (b.eval r) =
          (Cell.num c₂).sqlGt (Cell.arith (· + ·) (.num c₁) (b.eval r))
        rw [Cell.arith_comm (· + ·) add_comm, num_sqlGt_add_right]
      | none => rfl
  | mul a b =>
    dsimp only [normalizeGtLeftNum]
    cases hb : asNumLit? b with
    | some k =>
      rw [asNumLit?_spec hb]
      dsimp only
      split
      · next hk => exact (num_sqlGt_mul_pos_right (a.eval r) hk c₂).symm
      · split
        · next hk => exact (num_sqlGt_mul_neg_right (a.eval r) hk c₂).symm
        · rfl
    | none =>
      cases ha : asNumLit? a with
      | some k =>
        rw [asNumLit?_spec ha]
        dsimp only
        split
        · next hk =>
          change (Cell.num (c₂ / k)).sqlGt (b.eval r) =
            (Cell.num c₂).sqlGt (Cell.arith (· * ·) (.num k) (b.eval r))
          rw [Cell.arith_comm (· * ·) mul_comm, num_sqlGt_mul_pos_right _ hk]
        · split
          · next hk =>
            change (b.eval r).sqlGt (.num (c₂ / k)) =
              (Cell.num c₂).sqlGt (Cell.arith (· * ·) (.num k) (b.eval r))
            rw [Cell.arith_comm (· * ·) mul_comm, num_sqlGt_mul_neg_right _ hk]
          · rfl
      | none => rfl
  | _ => rfl

/-- Unconditional 3-valued arithmetic rearrangement for strict inequalities (`gt`):
isolates the variable side from additive and non-zero multiplicative numeric constants.
Safe in `Scalar.visit` (exact 3-valued `Truth` preservation). -/
def Pred.normalizeArithCmp : Pred → Pred
  | .gt a b =>
    match asNumLit? b with
    | some c₂ => normalizeGtRightNum a c₂
    | none => match asNumLit? a with
      | some c₂ => normalizeGtLeftNum c₂ b
      | none => .gt a b
  | p => p

theorem Pred.normalizeArithCmp_eval (r : Row) (p : Pred) :
    p.normalizeArithCmp.eval r = p.eval r := by
  cases p with
  | gt a b =>
    dsimp only [normalizeArithCmp]
    cases hb : asNumLit? b with
    | some c₂ =>
      rw [asNumLit?_spec hb]
      exact normalizeGtRightNum_eval r a c₂
    | none =>
      cases ha : asNumLit? a with
      | some c₂ =>
        rw [asNumLit?_spec ha]
        exact normalizeGtLeftNum_eval r c₂ b
      | none => rfl
  | _ => rfl

private theorem test_eq_add_num (x : Cell) (c₁ c₂ : ℚ) :
    Truth.accept ((Cell.arith (· + ·) x (.num c₁)).sqlEq (.num c₂)) =
      Truth.accept (x.sqlEq (.num (c₂ - c₁))) := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlEq, Cell.null, reduceCtorEq,
        or_self, ↓reduceIte, Cell.scalar.injEq, Atom.num.injEq, Truth.accept]
      have hiff : q + c₁ = c₂ ↔ q = c₂ - c₁ :=
        ⟨eq_sub_of_add_eq, fun h => by rw [h, sub_add_cancel]⟩
      simp [hiff]
    | _ =>
      simp [Cell.arith, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]

private theorem test_eq_mul_num (x : Cell) {k : ℚ} (hk : k ≠ 0) (c₂ : ℚ) :
    Truth.accept ((Cell.arith (· * ·) x (.num k)).sqlEq (.num c₂)) =
      Truth.accept (x.sqlEq (.num (c₂ / k))) := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.arith, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.arith, Cell.num, Cell.number?, Cell.sqlEq, Cell.null, reduceCtorEq,
        or_self, ↓reduceIte, Cell.scalar.injEq, Atom.num.injEq, Truth.accept]
      have hiff : q * k = c₂ ↔ q = c₂ / k := (eq_div_iff hk).symm
      simp [hiff]
    | _ =>
      simp [Cell.arith, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]

private theorem test_gt_abs_nonpos (x : Cell) {c : ℚ} (hc : c ≤ 0) :
    Truth.accept ((Cell.num c).sqlGt x.absolute) = false := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.absolute, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null, Truth.accept]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.absolute, Cell.num, Cell.number?, Cell.sqlGt, Cell.compare?]
      split
      · next hq =>
        have hlt : c < -q := lt_of_le_of_lt hc (neg_pos.mpr hq)
        simp [hlt, Truth.accept]
      · next hq =>
        have hle : c ≤ q := le_trans hc (not_lt.mp hq)
        by_cases hlt : c < q
        · simp [hlt, Truth.accept]
        · have heq : c = q := le_antisymm hle (not_lt.mp hlt)
          simp [hlt, heq, Truth.accept]
    | _ =>
      simp [Cell.absolute, Cell.number?, Cell.sqlGt, Cell.compare?, Cell.num, Cell.null, Truth.accept]

private theorem test_eq_abs_neg (x : Cell) {c : ℚ} (hc : c < 0) :
    Truth.accept (x.absolute.sqlEq (.num c)) = false := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.absolute, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.absolute, Cell.num, Cell.number?]
      split
      · next hq =>
        have hne : -q ≠ c := ne_of_gt (lt_trans hc (neg_pos.mpr hq))
        simp [Cell.sqlEq, Cell.null, hne, Truth.accept]
      · next hq =>
        have hne : q ≠ c := ne_of_gt (lt_of_lt_of_le hc (not_lt.mp hq))
        simp [Cell.sqlEq, Cell.null, hne, Truth.accept]
    | _ =>
      simp [Cell.absolute, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]

private theorem test_eq_abs_zero (x : Cell) :
    Truth.accept (x.absolute.sqlEq (.num 0)) = Truth.accept (x.sqlEq (.num 0)) := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Cell.absolute, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]
  | scalar s =>
    cases s with
    | num q =>
      simp only [Cell.absolute, Cell.num, Cell.number?]
      split
      · next hq =>
        have h1 : -q ≠ 0 := ne_of_gt (neg_pos.mpr hq)
        have h2 : q ≠ 0 := ne_of_lt hq
        simp [Cell.sqlEq, Cell.null, h1, h2, Truth.accept]
      · rfl
    | _ =>
      simp [Cell.absolute, Cell.number?, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]

private theorem sqlEq_comm (x y : Cell) : x.sqlEq y = y.sqlEq x := by
  unfold Cell.sqlEq
  by_cases hx : x = .null <;> by_cases hy : y = .null <;> simp [hx, hy, eq_comm]

private def normalizeEqNum (lhs : Expr) (c₂ : ℚ) : Pred :=
  match lhs with
  | .add a b =>
    match asNumLit? b with
    | some c₁ => .eq a (.lit (.num (c₂ - c₁)))
    | none => match asNumLit? a with
      | some c₁ => .eq b (.lit (.num (c₂ - c₁)))
      | none => .eq (.add a b) (.lit (.num c₂))
  | .mul a b =>
    match asNumLit? b with
    | some k => if k ≠ 0 then .eq a (.lit (.num (c₂ / k))) else .eq (.mul a b) (.lit (.num c₂))
    | none => match asNumLit? a with
      | some k => if k ≠ 0 then .eq b (.lit (.num (c₂ / k))) else .eq (.mul a b) (.lit (.num c₂))
      | none => .eq (.mul a b) (.lit (.num c₂))
  | .abs a =>
    if c₂ < 0 then .const false
    else if c₂ = 0 then .eq a (.lit (.num 0))
    else .eq (.abs a) (.lit (.num c₂))
  | e => .eq e (.lit (.num c₂))

private theorem normalizeEqNum_test (lhs : Expr) (c₂ : ℚ) (r : Row) :
    test (normalizeEqNum lhs c₂) r = test (.eq lhs (.lit (.num c₂))) r := by
  cases lhs with
  | add a b =>
    dsimp only [normalizeEqNum]
    cases hb : asNumLit? b with
    | some c₁ =>
      rw [asNumLit?_spec hb]
      exact (test_eq_add_num (a.eval r) c₁ c₂).symm
    | none =>
      cases ha : asNumLit? a with
      | some c₁ =>
        rw [asNumLit?_spec ha]
        change Truth.accept ((b.eval r).sqlEq (.num (c₂ - c₁))) =
          Truth.accept ((Cell.arith (· + ·) (.num c₁) (b.eval r)).sqlEq (.num c₂))
        rw [Cell.arith_comm (· + ·) add_comm, test_eq_add_num]
      | none => rfl
  | mul a b =>
    dsimp only [normalizeEqNum]
    cases hb : asNumLit? b with
    | some k =>
      rw [asNumLit?_spec hb]
      dsimp only
      split
      · next hk => exact (test_eq_mul_num (a.eval r) hk c₂).symm
      · rfl
    | none =>
      cases ha : asNumLit? a with
      | some k =>
        rw [asNumLit?_spec ha]
        dsimp only
        split
        · next hk =>
          change Truth.accept ((b.eval r).sqlEq (.num (c₂ / k))) =
            Truth.accept ((Cell.arith (· * ·) (.num k) (b.eval r)).sqlEq (.num c₂))
          rw [Cell.arith_comm (· * ·) mul_comm, test_eq_mul_num _ hk]
        · rfl
      | none => rfl
  | abs a =>
    dsimp only [normalizeEqNum]
    split
    · next hc => exact (test_eq_abs_neg (a.eval r) hc).symm
    · split
      · next h0 => subst h0; exact (test_eq_abs_zero (a.eval r)).symm
      · rfl
  | _ => rfl

/-- Filter-context (`Truth.accept`) arithmetic equality & `abs` reductions.
NOTE: Unlike `normalizeArithCmp`, `eq` rearrangement is NOT 3-valued equivalent on non-numeric
cells (where `(text + 1) = 5` is `none` while `text = 4` is `some false`), so this belongs
strictly in `Scalar.condition` (`Truth.accept`), never `Scalar.visit`. -/
def Pred.normalizeArithFilter : Pred → Pred
  | .eq a b =>
    match asNumLit? b with
    | some c₂ => normalizeEqNum a c₂
    | none => match asNumLit? a with
      | some c₂ => normalizeEqNum b c₂
      | none => .eq a b
  | .gt a (.abs b) =>
    match asNumLit? a with
    | some c => if c ≤ 0 then .const false else .gt a (.abs b)
    | none => .gt a (.abs b)
  | p => p

theorem Pred.normalizeArithFilter_test (p : Pred) (r : Row) :
    test p.normalizeArithFilter r = test p r := by
  cases p with
  | eq a b =>
    dsimp only [normalizeArithFilter]
    cases hb : asNumLit? b with
    | some c₂ =>
      rw [asNumLit?_spec hb]
      exact normalizeEqNum_test a c₂ r
    | none =>
      cases ha : asNumLit? a with
      | some c₂ =>
        rw [asNumLit?_spec ha]
        rw [normalizeEqNum_test b c₂ r]
        change Truth.accept ((b.eval r).sqlEq (.num c₂)) =
          Truth.accept ((Cell.num c₂).sqlEq (b.eval r))
        rw [sqlEq_comm]
      | none => rfl
  | gt a b =>
    cases b with
    | abs x =>
      dsimp only [normalizeArithFilter]
      cases ha : asNumLit? a with
      | some c =>
        rw [asNumLit?_spec ha]
        dsimp only
        split
        · next hc => exact (test_gt_abs_nonpos (x.eval r) hc).symm
        · rfl
      | none => rfl
    | _ => rfl
  | _ => rfl

/-! ## 3. Non-Strict Range Contradictions & Range Implication -/

private def checkEqLitGt (q : Pred) (e : Expr) (v₁ : Cell) (flip : Bool) : Bool :=
  match q.eqLit? with
  | some (e', v₂) => e == e' && (if flip then v₁.sqlGt v₂ else v₂.sqlGt v₁) == some true
  | none => false

private def asCellLit? : Expr → Option Cell
  | .lit v => some v
  | _ => none

private theorem asCellLit?_spec {e : Expr} {v : Cell} (h : asCellLit? e = some v) :
    e = .lit v := by
  cases e <;> simp [asCellLit?] at h
  subst h; rfl

private def checkLeContra (e : Expr) (v₁ : Cell) (q : Pred) : Bool :=
  checkEqLitGt q e v₁ false ||
  match q with
  | .gt e' y => match asCellLit? y with
    | some v₂ => e == e' && v₂.geLit v₁
    | none => false
  | .neg (.gt x e') => match asCellLit? x with
    | some v₂ => e == e' && v₂.sqlGt v₁ == some true
    | none => false
  | _ => false

private def checkGeContra (e : Expr) (v₁ : Cell) (q : Pred) : Bool :=
  checkEqLitGt q e v₁ true ||
  match q with
  | .gt x e' => match asCellLit? x with
    | some v₂ => e == e' && v₁.geLit v₂
    | none => false
  | .neg (.gt e' y) => match asCellLit? y with
    | some v₂ => e == e' && v₁.sqlGt v₂ == some true
    | none => false
  | _ => false

/-- Pairwise contradiction check covering negated comparisons (`¬(a > b)`, `¬(a = b)`,
`¬(notDistinct a b)`) against strict bounds, non-strict bounds, and equalities. -/
def Pred.rangePairContradicts (p q : Pred) : Bool :=
  match p with
  | .neg (.gt a b) =>
    match asCellLit? b with
    | some v₁ => checkLeContra a v₁ q
    | none => match asCellLit? a with
      | some v₁ => checkGeContra b v₁ q
      | none => false
  | .neg (.eq a b) =>
    match q with
    | .eq c d => (a == c && b == d) || (a == d && b == c)
    | _ => false
  | .neg (.notDistinct a b) =>
    match q with
    | .eq c d | .notDistinct c d => (a == c && b == d) || (a == d && b == c)
    | _ => false
  | _ => false

private theorem checkLeContra_sound {e : Expr} {v₁ : Cell} {q : Pred} {r : Row}
    (hc : checkLeContra e v₁ q = true)
    (hle : (e.eval r).sqlGt v₁ = some false) (hq : test q r = true) : False := by
  have hq' := (testTrue_iff q r).mp hq
  simp only [checkLeContra, Bool.or_eq_true] at hc
  rcases hc with heql | hqm
  · unfold checkEqLitGt at heql
    cases hqe : q.eqLit? with
    | none => rw [hqe] at heql; cases heql
    | some ev =>
      rcases ev with ⟨e', v₂⟩
      rw [hqe] at heql
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at heql
      rcases heql with ⟨rfl, hgt⟩
      rw [Pred.eqLit?_sound hqe hq] at hle
      rw [hle] at hgt; cases hgt
  · cases q with
    | gt e' y =>
      cases hy : asCellLit? y with
      | none => simp [hy] at hqm
      | some v₂ =>
        rw [asCellLit?_spec hy] at hq'
        simp only [hy, Bool.and_eq_true, beq_iff_eq] at hqm
        rcases hqm with ⟨rfl, hge⟩
        have hgt : (e.eval r).sqlGt v₁ = some true := Cell.sqlGt_of_gt_ge hq' hge
        rw [hle] at hgt; cases hgt
    | neg q' =>
      cases q' with
      | gt x e' =>
        cases hx : asCellLit? x with
        | none => simp [hx] at hqm
        | some v₂ =>
          rw [asCellLit?_spec hx] at hq'
          simp only [hx, Bool.and_eq_true, beq_iff_eq] at hqm
          rcases hqm with ⟨rfl, hgt⟩
          have hqFalse : v₂.sqlGt (e.eval r) = some false := (Pred.neg_spec r _).mp hq'
          have hgt' : (e.eval r).sqlGt v₁ = some true := Cell.sqlGe_trans_gt hqFalse hgt
          rw [hle] at hgt'; cases hgt'
      | _ => cases hqm
    | _ => cases hqm

private theorem checkGeContra_sound {e : Expr} {v₁ : Cell} {q : Pred} {r : Row}
    (hc : checkGeContra e v₁ q = true)
    (hge : v₁.sqlGt (e.eval r) = some false) (hq : test q r = true) : False := by
  have hq' := (testTrue_iff q r).mp hq
  simp only [checkGeContra, Bool.or_eq_true] at hc
  rcases hc with heql | hqm
  · unfold checkEqLitGt at heql
    cases hqe : q.eqLit? with
    | none => rw [hqe] at heql; cases heql
    | some ev =>
      rcases ev with ⟨e', v₂⟩
      rw [hqe] at heql
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at heql
      rcases heql with ⟨rfl, hgt⟩
      rw [Pred.eqLit?_sound hqe hq] at hge
      rw [hge] at hgt; cases hgt
  · cases q with
    | gt x e' =>
      cases hx : asCellLit? x with
      | none => simp [hx] at hqm
      | some v₂ =>
        rw [asCellLit?_spec hx] at hq'
        simp only [hx, Bool.and_eq_true, beq_iff_eq] at hqm
        rcases hqm with ⟨rfl, hge'⟩
        have hgt : v₁.sqlGt (e.eval r) = some true := Cell.sqlGt_of_ge_gt hge' hq'
        rw [hge] at hgt; cases hgt
    | neg q' =>
      cases q' with
      | gt e' y =>
        cases hy : asCellLit? y with
        | none => simp [hy] at hqm
        | some v₂ =>
          rw [asCellLit?_spec hy] at hq'
          simp only [hy, Bool.and_eq_true, beq_iff_eq] at hqm
          rcases hqm with ⟨rfl, hgt⟩
          have hqFalse : (e.eval r).sqlGt v₂ = some false := (Pred.neg_spec r _).mp hq'
          have hgt' : v₁.sqlGt (e.eval r) = some true := Cell.gt_trans_sqlGe hgt hqFalse
          rw [hge] at hgt'; cases hgt'
      | _ => cases hqm
    | _ => cases hqm

theorem Pred.rangePairContradicts_sound (p q : Pred) (r : Row)
    (hc : p.rangePairContradicts q = true)
    (hp : test p r = true) (hq : test q r = true) : False := by
  have hp' := (testTrue_iff p r).mp hp
  have hq' := (testTrue_iff q r).mp hq
  cases p with
  | neg p' =>
    have hpFalse : p'.eval r = some false := (Pred.neg_spec r p').mp hp'
    cases p' with
    | gt a b =>
      dsimp only [rangePairContradicts] at hc
      cases hb : asCellLit? b with
      | some v₁ =>
        rw [hb] at hc
        rw [asCellLit?_spec hb] at hpFalse
        exact checkLeContra_sound hc hpFalse hq
      | none =>
        rw [hb] at hc
        cases ha : asCellLit? a with
        | none => rw [ha] at hc; cases hc
        | some v₁ =>
          rw [ha] at hc
          rw [asCellLit?_spec ha] at hpFalse
          exact checkGeContra_sound hc hpFalse hq
    | eq a b =>
      dsimp only [rangePairContradicts] at hc
      cases q with
      | eq c d =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        have ⟨hna, hab⟩ := (Pred.eq_spec r c d).mp hq'
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have heq : (a.eval r).sqlEq (b.eval r) = some true := (Pred.eq_spec r a b).mpr ⟨hna, hab⟩
          rw [Pred.eval] at hpFalse; rw [hpFalse] at heq; cases heq
        · have heq : (a.eval r).sqlEq (b.eval r) = some true :=
            (Pred.eq_spec r a b).mpr ⟨by rw [← hab]; exact hna, hab.symm⟩
          rw [Pred.eval] at hpFalse; rw [hpFalse] at heq; cases heq
      | _ => cases hc
    | notDistinct a b =>
      dsimp only [rangePairContradicts] at hc
      cases q with
      | eq c d =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        have ⟨_, hab⟩ := (Pred.eq_spec r c d).mp hq'
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [Pred.eval, hab] at hpFalse
        · simp [Pred.eval, hab.symm] at hpFalse
      | notDistinct c d =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        have hab : c.eval r = d.eval r := by simpa [Pred.eval] using hq'
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [Pred.eval, hab] at hpFalse
        · simp [Pred.eval, hab.symm] at hpFalse
      | _ => cases hc
    | _ => cases hc
  | _ => cases hc

/-- Triple contradiction: `¬(v > e) ∧ ¬(e > v) ∧ ¬(e = v)` (or `¬(notDistinct e v)`). -/
def Pred.pinchContradiction (cs : List Pred) : Bool :=
  cs.any fun c₁ => match c₁ with
    | .neg (.gt (.lit v) e) =>
      cs.any (fun c₂ => c₂ == .neg (.gt e (.lit v))) &&
      cs.any (fun c₃ =>
        c₃ == .neg (.eq e (.lit v)) || c₃ == .neg (.eq (.lit v) e) ||
        c₃ == .neg (.notDistinct e (.lit v)) || c₃ == .neg (.notDistinct (.lit v) e))
    | _ => false

theorem Pred.pinchContradiction_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true)
    (hp : Pred.pinchContradiction cs = true) : False := by
  simp only [pinchContradiction, List.any_eq_true] at hp
  rcases hp with ⟨c₁, hc₁, hmatch⟩
  cases c₁ with
  | neg p₁ =>
    cases p₁ with
    | gt x e =>
      cases x with
      | lit v =>
        simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
        rcases hmatch with ⟨⟨c₂, hc₂, rfl⟩, ⟨c₃, hc₃, hdisj⟩⟩
        have h1 : v.sqlGt (e.eval r) = some false :=
          (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp (hcs _ hc₁))
        have h2 : (e.eval r).sqlGt v = some false :=
          (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp (hcs _ hc₂))
        have heq : e.eval r = v := Cell.sqlGe_antisymm h1 h2
        have hsq : (e.eval r).sqlEq v = some true := Cell.sqlEq_of_ge_ge h1 h2
        rcases hdisj with ((rfl | rfl) | rfl) | rfl
        · have h3 := (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp (hcs _ hc₃))
          rw [Pred.eval, Expr.eval, hsq] at h3; cases h3
        · have h3 := (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp (hcs _ hc₃))
          rw [Pred.eval, Expr.eval, sqlEq_comm, hsq] at h3; cases h3
        · have h3 := (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp (hcs _ hc₃))
          simp [Pred.eval, Expr.eval, heq] at h3
        · have h3 := (Pred.neg_spec r _).mp ((testTrue_iff _ r).mp (hcs _ hc₃))
          simp [Pred.eval, Expr.eval, heq] at h3
      | _ => simp at hmatch
    | _ => simp at hmatch
  | _ => simp at hmatch

/-- Combined range contradiction check on a list of conjuncts. -/
def Pred.rangeContradiction (cs : List Pred) : Bool :=
  Pred.pinchContradiction cs ||
  cs.any fun c₁ => cs.any fun c₂ => c₁.rangePairContradicts c₂

theorem Pred.rangeContradiction_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true)
    (hc : Pred.rangeContradiction cs = true) : False := by
  simp only [rangeContradiction, Bool.or_eq_true, List.any_eq_true] at hc
  rcases hc with hp | ⟨c₁, h1, c₂, h2, hpair⟩
  · exact Pred.pinchContradiction_sound cs r hcs hp
  · exact Pred.rangePairContradicts_sound c₁ c₂ r hpair (hcs c₁ h1) (hcs c₂ h2)

/-! ## 4. Transitive Strict Inequality Closure & Equivalence Closure -/

private def gtEdgesOf (cs : List Pred) : List (Expr × Expr) :=
  cs.filterMap fun
    | .gt a b => some (a, b)
    | _ => none

private def eqEdgesOf (cs : List Pred) : List (Expr × Expr) :=
  cs.flatMap fun
    | .eq a b | .notDistinct a b => [(a, b), (b, a)]
    | .isNull a => [(a, .lit .null), (.lit .null, a)]
    | _ => []

private def stepGtClosure (eqs : List (Expr × Expr)) (gts : List (Expr × Expr)) :
    List (Expr × Expr) :=
  let viaGt := gts.flatMap fun (a, b) =>
    gts.filterMap fun (c, d) =>
      if b == c && !(gts.any fun (x, y) => x == a && y == d) then some (a, d) else none
  let viaEqR := gts.flatMap fun (a, b) =>
    eqs.filterMap fun (c, d) =>
      if b == c && !(gts.any fun (x, y) => x == a && y == d) then some (a, d) else none
  let viaEqL := eqs.flatMap fun (a, b) =>
    gts.filterMap fun (c, d) =>
      if b == c && !(gts.any fun (x, y) => x == a && y == d) then some (a, d) else none
  gts ++ viaGt ++ viaEqR ++ viaEqL

private def closeGt (eqs : List (Expr × Expr)) : Nat → List (Expr × Expr) → List (Expr × Expr)
  | 0, gts => gts
  | n + 1, gts =>
    let next := stepGtClosure eqs gts
    if next.length == gts.length then gts else closeGt eqs n next

private theorem gtEdgesOf_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true) :
    ∀ p ∈ gtEdgesOf cs, (p.1.eval r).sqlGt (p.2.eval r) = some true := by
  intro p hp
  simp only [gtEdgesOf, List.mem_filterMap] at hp
  rcases hp with ⟨c, hc, hsome⟩
  cases c with
  | gt a b =>
    cases hsome
    exact (testTrue_iff _ r).mp (hcs _ hc)
  | _ => simp at hsome

private theorem eqEdgesOf_sound (cs : List Pred) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true) :
    ∀ p ∈ eqEdgesOf cs, p.1.eval r = p.2.eval r := by
  intro p hp
  simp only [eqEdgesOf, List.mem_flatMap] at hp
  rcases hp with ⟨c, hc, hmem⟩
  have ht := (testTrue_iff _ r).mp (hcs _ hc)
  cases c with
  | eq a b =>
    have hab := ((Pred.eq_spec r a b).mp ht).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> [exact hab; exact hab.symm]
  | notDistinct a b =>
    have hab : a.eval r = b.eval r := by simpa [Pred.eval] using ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> [exact hab; exact hab.symm]
  | isNull a =>
    have ha : a.eval r = .null := by simpa [Pred.eval] using ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> [exact ha; exact ha.symm]
  | _ => simp at hmem

private theorem stepGtClosure_sound (eqs gts : List (Expr × Expr)) (r : Row)
    (heqs : ∀ p ∈ eqs, p.1.eval r = p.2.eval r)
    (hgts : ∀ p ∈ gts, (p.1.eval r).sqlGt (p.2.eval r) = some true) :
    ∀ p ∈ stepGtClosure eqs gts, (p.1.eval r).sqlGt (p.2.eval r) = some true := by
  intro p hp
  simp only [stepGtClosure, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hp
  rcases hp with ((h | ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, hs⟩) | ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, hs⟩) |
      ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, hs⟩
  · exact hgts p h
  · split at hs
    · next hcond =>
      cases hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have h1 := hgts (a, b) hab
      have h2 := hgts (c, d) hcd
      rw [hcond.1] at h1
      exact Cell.sqlGt_trans h1 h2
    · cases hs
  · split at hs
    · next hcond =>
      cases hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have h1 := hgts (a, b) hab
      have h2 := heqs (c, d) hcd
      rw [hcond.1, h2] at h1
      exact h1
    · cases hs
  · split at hs
    · next hcond =>
      cases hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have h1 := heqs (a, b) hab
      have h2 := hgts (c, d) hcd
      rw [← hcond.1, ← h1] at h2
      exact h2
    · cases hs

private theorem closeGt_sound (eqs : List (Expr × Expr)) (r : Row)
    (heqs : ∀ p ∈ eqs, p.1.eval r = p.2.eval r) :
    ∀ (n : Nat) (gts : List (Expr × Expr)),
      (∀ p ∈ gts, (p.1.eval r).sqlGt (p.2.eval r) = some true) →
      ∀ p ∈ closeGt eqs n gts, (p.1.eval r).sqlGt (p.2.eval r) = some true
  | 0, _, hgts => hgts
  | n + 1, gts, hgts => by
    unfold closeGt
    dsimp only
    split
    · exact hgts
    · exact closeGt_sound eqs r heqs n _ (stepGtClosure_sound eqs gts r heqs hgts)

/-- Detect strict inequality cycles (`a > b ∧ b > c ∧ c > a`) and mixed equality/inequality
literal contradictions (`a > b ∧ b = c ∧ c > 5 ∧ 3 > a`). -/
def Pred.gtChainContradiction (cs : List Pred) (fuel : Nat := 4) : Bool :=
  let eqs := eqEdgesOf cs
  let gts := closeGt eqs fuel (gtEdgesOf cs)
  gts.any fun (a, b) =>
    (a == b) ||
    match a, b with
    | .lit v₁, .lit v₂ => v₁.sqlGt v₂ != some true
    | _, _ => false

theorem Pred.gtChainContradiction_sound (cs : List Pred) (fuel : Nat) (r : Row)
    (hcs : ∀ c ∈ cs, test c r = true)
    (hc : Pred.gtChainContradiction cs fuel = true) : False := by
  simp only [gtChainContradiction, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨a, b⟩, hmem, hab | hlit⟩
  · have hba : a = b := hab
    subst hba
    have hgt := closeGt_sound _ r (eqEdgesOf_sound cs r hcs) fuel _ (gtEdgesOf_sound cs r hcs)
      (a, a) hmem
    exact Cell.sqlGt_irrefl _ hgt
  · have hgt := closeGt_sound _ r (eqEdgesOf_sound cs r hcs) fuel _ (gtEdgesOf_sound cs r hcs)
      (a, b) hmem
    cases a <;> cases b <;> simp at hlit
    exact hlit hgt

/-- Bounded transitive equivalence closure of `p.impliedEqs` for arbitrary expressions.
Reusable by join predicate derivation (`pred.join-derive`, Owner 09) and graph rules (Owner 14). -/
private def stepEqClosure (eqs : List (Expr × Expr)) : List (Expr × Expr) :=
  let extra := eqs.flatMap fun (a, b) =>
    eqs.filterMap fun (c, d) =>
      if b == c && a != d && !(eqs.any fun (x, y) => x == a && y == d) then some (a, d) else none
  eqs ++ extra

private def closeEq : Nat → List (Expr × Expr) → List (Expr × Expr)
  | 0, eqs => eqs
  | n + 1, eqs =>
    let next := stepEqClosure eqs
    if next.length == eqs.length then eqs else closeEq n next

def Pred.eqClosure (p : Pred) (fuel : Nat := 4) : List (Expr × Expr) :=
  closeEq fuel p.impliedEqs

private theorem stepEqClosure_sound (eqs : List (Expr × Expr)) (r : Row)
    (heqs : ∀ p ∈ eqs, p.1.eval r = p.2.eval r) :
    ∀ p ∈ stepEqClosure eqs, p.1.eval r = p.2.eval r := by
  intro p hp
  simp only [stepEqClosure, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hp
  rcases hp with h | ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, hs⟩
  · exact heqs p h
  · split at hs
    · next hcond =>
      cases hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have h1 := heqs (a, b) hab
      have h2 := heqs (c, d) hcd
      rw [h1, hcond.1.1, h2]
    · cases hs

private theorem closeEq_sound (r : Row) :
    ∀ (n : Nat) (eqs : List (Expr × Expr)),
      (∀ p ∈ eqs, p.1.eval r = p.2.eval r) →
      ∀ p ∈ closeEq n eqs, p.1.eval r = p.2.eval r
  | 0, _, heqs => heqs
  | n + 1, eqs, heqs => by
    unfold closeEq
    dsimp only
    split
    · exact heqs
    · exact closeEq_sound r n _ (stepEqClosure_sound eqs r heqs)

theorem Pred.eqClosure_sound (p : Pred) (fuel : Nat) (r : Row) (a b : Expr)
    (hmem : (a, b) ∈ p.eqClosure fuel) (ht : test p r = true) :
    a.eval r = b.eval r :=
  closeEq_sound r fuel p.impliedEqs (fun q hq => Pred.impliedEqs_sound p r q.1 q.2 hq ht)
    (a, b) hmem

/-! ## 5. Extended Range Implication (Including Negated Comparisons) -/

private def eqLitImpliesGe (c : Pred) (e : Expr) (v₂ : Cell) : Bool :=
  match c.eqLit? with
  | some (x, v₁) => x == e && v₁.geLit v₂ && v₁.isOrderedScalar
  | none => false

private def eqLitImpliesLe (c : Pred) (e : Expr) (v₂ : Cell) : Bool :=
  match c.eqLit? with
  | some (x, v₁) => x == e && v₂.geLit v₁ && v₁.isOrderedScalar
  | none => false

private def eqLitImpliesNe (c : Pred) (e : Expr) (v₂ : Cell) : Bool :=
  match c.eqLit? with
  | some (x, v₁) => x == e && v₁ != .null && v₁ != v₂
  | none => false

private def impliesGtRight (c : Pred) (a : Expr) (v₂ : Cell) : Bool :=
  match c with
  | .neg (.gt x e) => match asCellLit? x with
    | some v₁ => e == a && v₁.sqlGt v₂ == some true
    | none => false
  | _ => false

private def impliesGtLeft (c : Pred) (v₂ : Cell) (b : Expr) : Bool :=
  match c with
  | .neg (.gt e y) => match asCellLit? y with
    | some v₁ => e == b && v₂.sqlGt v₁ == some true
    | none => false
  | _ => false

private def impliesNegGtLeft (c : Pred) (v₂ : Cell) (e : Expr) : Bool :=
  eqLitImpliesGe c e v₂ ||
  match c with
  | .gt x y => match asCellLit? y with
    | some v₁ => x == e && v₁.geLit v₂
    | none => false
  | .neg (.gt x y) => match asCellLit? x with
    | some v₁ => y == e && v₁.geLit v₂
    | none => false
  | _ => false

private def impliesNegGtRight (c : Pred) (e : Expr) (v₂ : Cell) : Bool :=
  eqLitImpliesLe c e v₂ ||
  match c with
  | .gt x y => match asCellLit? x with
    | some v₁ => y == e && v₂.geLit v₁
    | none => false
  | .neg (.gt x y) => match asCellLit? y with
    | some v₁ => x == e && v₂.geLit v₁
    | none => false
  | _ => false

private def impliesNegEqRight (c : Pred) (a : Expr) (v₂ : Cell) : Bool :=
  v₂ != .null &&
  (eqLitImpliesNe c a v₂ ||
   match c with
   | .gt x y =>
     match asCellLit? y with
     | some v₁ => x == a && v₁.geLit v₂
     | none => match asCellLit? x with
       | some v₁ => y == a && v₂.geLit v₁
       | none => false
   | .neg (.gt x y) =>
     match asCellLit? x with
     | some v₁ => y == a && v₁.sqlGt v₂ == some true
     | none => match asCellLit? y with
       | some v₁ => x == a && v₂.sqlGt v₁ == some true
       | none => false
   | _ => false)

/-- Extended single-conjunct implication `c ⊢ q` covering non-strict bounds and negated
comparisons (`¬(a > b)`, `¬(a = b)`). -/
def Pred.rangeImplies (c q : Pred) : Bool :=
  match q with
  | .gt a b =>
    match asCellLit? b with
    | some v₂ => impliesGtRight c a v₂
    | none => match asCellLit? a with
      | some v₂ => impliesGtLeft c v₂ b
      | none => false
  | .neg (.gt a b) =>
    match asCellLit? a with
    | some v₂ => impliesNegGtLeft c v₂ b
    | none => match asCellLit? b with
      | some v₂ => impliesNegGtRight c a v₂
      | none => match c with
        | .gt x y => x == b && y == a
        | _ => false
  | .neg (.eq a b) =>
    match asCellLit? b with
    | some v₂ => impliesNegEqRight c a v₂
    | none => false
  | _ => false

private theorem sqlGe_self_of_ordered {v : Cell} (hv : v.isOrderedScalar = true) :
    v.sqlGt v = some false := by
  cases v with
  | array _ | record _ | map _ => simp [Cell.isOrderedScalar] at hv
  | scalar a =>
    cases a with
    | null => simp [Cell.isOrderedScalar] at hv
    | num q => simp [Cell.sqlGt, Cell.compare?]
    | bool b => cases b <;> decide
    | text s =>
      simp only [Cell.sqlGt, Cell.compare?]
      have h : compare s s = .eq := Std.ReflOrd.compare_self
      simp [h]
    | date d | timestamp d | interval d =>
      simp [Cell.sqlGt, Cell.compare?, compare, compareOfLessAndEq]
    | binary bs =>
      simp only [Cell.sqlGt, Cell.compare?]
      have h : ∀ xs : List UInt8, List.compareLex compare xs xs = .eq := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          have hx : compare x x = .eq := by simp [compare, compareOfLessAndEq]
          simp [List.compareLex, hx, ih]
      simp [h]

private theorem sqlGe_of_eq_geLit {x v₁ v₂ : Cell} (hx : x = v₁)
    (hge : v₁.geLit v₂ = true) (hord : v₁.isOrderedScalar = true) :
    v₂.sqlGt x = some false := by
  subst hx
  rcases Cell.geLit_spec hge with rfl | hgt
  · exact sqlGe_self_of_ordered hord
  · exact Cell.sqlGe_of_gt hgt

private theorem sqlLe_of_eq_geLit {x v₁ v₂ : Cell} (hx : x = v₁)
    (hge : v₂.geLit v₁ = true) (hord : v₁.isOrderedScalar = true) :
    x.sqlGt v₂ = some false := by
  subst hx
  rcases Cell.geLit_spec hge with rfl | hgt
  · exact sqlGe_self_of_ordered hord
  · exact Cell.sqlGe_of_gt hgt

private theorem eqLitImpliesGe_sound {c : Pred} {e : Expr} {v₂ : Cell} {r : Row}
    (h : eqLitImpliesGe c e v₂ = true) (hc : test c r = true) :
    test (.neg (.gt (.lit v₂) e)) r = true := by
  unfold eqLitImpliesGe at h
  cases hce : c.eqLit? with
  | none => rw [hce] at h; cases h
  | some xv =>
    rcases xv with ⟨x, v₁⟩
    rw [hce] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, hge⟩, hord⟩
    exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
      (sqlGe_of_eq_geLit (Pred.eqLit?_sound hce hc) hge hord))

private theorem eqLitImpliesLe_sound {c : Pred} {e : Expr} {v₂ : Cell} {r : Row}
    (h : eqLitImpliesLe c e v₂ = true) (hc : test c r = true) :
    test (.neg (.gt e (.lit v₂))) r = true := by
  unfold eqLitImpliesLe at h
  cases hce : c.eqLit? with
  | none => rw [hce] at h; cases h
  | some xv =>
    rcases xv with ⟨x, v₁⟩
    rw [hce] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, hge⟩, hord⟩
    exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
      (sqlLe_of_eq_geLit (Pred.eqLit?_sound hce hc) hge hord))

private theorem eqLitImpliesNe_sound {c : Pred} {e : Expr} {v₂ : Cell} {r : Row}
    (hv2nn : v₂ ≠ .null) (h : eqLitImpliesNe c e v₂ = true) (hc : test c r = true) :
    test (.neg (.eq e (.lit v₂))) r = true := by
  unfold eqLitImpliesNe at h
  cases hce : c.eqLit? with
  | none => rw [hce] at h; cases h
  | some xv =>
    rcases xv with ⟨x, v₁⟩
    rw [hce] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨⟨rfl, hv1nn⟩, hne⟩
    have hx := Pred.eqLit?_sound hce hc
    exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
      (by simp [Pred.eval, Expr.eval, hx, Cell.sqlEq, hv1nn, hv2nn, hne]))

private theorem impliesGtRight_sound {c : Pred} {a : Expr} {v₂ : Cell} {r : Row}
    (hi : impliesGtRight c a v₂ = true) (hc : test c r = true) :
    test (.gt a (.lit v₂)) r = true := by
  have hc' := (testTrue_iff c r).mp hc
  cases c with
  | neg c' =>
    cases c' with
    | gt x e =>
      dsimp only [impliesGtRight] at hi
      cases hx : asCellLit? x with
      | none => rw [hx] at hi; cases hi
      | some v₁ =>
        rw [hx] at hi
        rw [asCellLit?_spec hx] at hc'
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        rcases hi with ⟨rfl, hgt⟩
        have hcFalse : v₁.sqlGt (e.eval r) = some false := (Pred.neg_spec r _).mp hc'
        exact (testTrue_iff _ r).mpr (Cell.sqlGe_trans_gt hcFalse hgt)
    | _ => cases hi
  | _ => cases hi

private theorem impliesGtLeft_sound {c : Pred} {v₂ : Cell} {b : Expr} {r : Row}
    (hi : impliesGtLeft c v₂ b = true) (hc : test c r = true) :
    test (.gt (.lit v₂) b) r = true := by
  have hc' := (testTrue_iff c r).mp hc
  cases c with
  | neg c' =>
    cases c' with
    | gt e y =>
      dsimp only [impliesGtLeft] at hi
      cases hy : asCellLit? y with
      | none => rw [hy] at hi; cases hi
      | some v₁ =>
        rw [hy] at hi
        rw [asCellLit?_spec hy] at hc'
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        rcases hi with ⟨rfl, hgt⟩
        have hcFalse : (e.eval r).sqlGt v₁ = some false := (Pred.neg_spec r _).mp hc'
        exact (testTrue_iff _ r).mpr (Cell.gt_trans_sqlGe hgt hcFalse)
    | _ => cases hi
  | _ => cases hi

private theorem impliesNegGtLeft_sound {c : Pred} {v₂ : Cell} {e : Expr} {r : Row}
    (hi : impliesNegGtLeft c v₂ e = true) (hc : test c r = true) :
    test (.neg (.gt (.lit v₂) e)) r = true := by
  have hc' := (testTrue_iff c r).mp hc
  simp only [impliesNegGtLeft, Bool.or_eq_true] at hi
  rcases hi with heql | hcm
  · exact eqLitImpliesGe_sound heql hc
  · cases c with
    | gt x y =>
      dsimp only at hcm
      cases hy : asCellLit? y with
      | none => rw [hy] at hcm; cases hcm
      | some v₁ =>
        rw [hy] at hcm
        rw [asCellLit?_spec hy] at hc'
        simp only [Bool.and_eq_true, beq_iff_eq] at hcm
        rcases hcm with ⟨rfl, hge⟩
        exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
          (Cell.sqlGe_of_gt (Cell.sqlGt_of_gt_ge hc' hge)))
    | neg c' =>
      cases c' with
      | gt x y =>
        dsimp only at hcm
        cases hx : asCellLit? x with
        | none => rw [hx] at hcm; cases hcm
        | some v₁ =>
          rw [hx] at hcm
          rw [asCellLit?_spec hx] at hc'
          simp only [Bool.and_eq_true, beq_iff_eq] at hcm
          rcases hcm with ⟨rfl, hge⟩
          have hcFalse : v₁.sqlGt (y.eval r) = some false := (Pred.neg_spec r _).mp hc'
          rcases Cell.geLit_spec hge with rfl | hgt
          · exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr hcFalse)
          · exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
              (Cell.sqlGe_of_gt (Cell.sqlGe_trans_gt hcFalse hgt)))
      | _ => cases hcm
    | _ => cases hcm

private theorem impliesNegGtRight_sound {c : Pred} {e : Expr} {v₂ : Cell} {r : Row}
    (hi : impliesNegGtRight c e v₂ = true) (hc : test c r = true) :
    test (.neg (.gt e (.lit v₂))) r = true := by
  have hc' := (testTrue_iff c r).mp hc
  simp only [impliesNegGtRight, Bool.or_eq_true] at hi
  rcases hi with heql | hcm
  · exact eqLitImpliesLe_sound heql hc
  · cases c with
    | gt x y =>
      dsimp only at hcm
      cases hx : asCellLit? x with
      | none => rw [hx] at hcm; cases hcm
      | some v₁ =>
        rw [hx] at hcm
        rw [asCellLit?_spec hx] at hc'
        simp only [Bool.and_eq_true, beq_iff_eq] at hcm
        rcases hcm with ⟨rfl, hge⟩
        exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
          (Cell.sqlGe_of_gt (Cell.sqlGt_of_ge_gt hge hc')))
    | neg c' =>
      cases c' with
      | gt x y =>
        dsimp only at hcm
        cases hy : asCellLit? y with
        | none => rw [hy] at hcm; cases hcm
        | some v₁ =>
          rw [hy] at hcm
          rw [asCellLit?_spec hy] at hc'
          simp only [Bool.and_eq_true, beq_iff_eq] at hcm
          rcases hcm with ⟨rfl, hge⟩
          have hcFalse : (x.eval r).sqlGt v₁ = some false := (Pred.neg_spec r _).mp hc'
          rcases Cell.geLit_spec hge with rfl | hgt
          · exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr hcFalse)
          · exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
              (Cell.sqlGe_of_gt (Cell.gt_trans_sqlGe hgt hcFalse)))
      | _ => cases hcm
    | _ => cases hcm

private theorem impliesNegEqRight_sound {c : Pred} {a : Expr} {v₂ : Cell} {r : Row}
    (hi : impliesNegEqRight c a v₂ = true) (hc : test c r = true) :
    test (.neg (.eq a (.lit v₂))) r = true := by
  have hc' := (testTrue_iff c r).mp hc
  simp only [impliesNegEqRight, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at hi
  rcases hi with ⟨hv2nn, heql | hm⟩
  · exact eqLitImpliesNe_sound hv2nn heql hc
  · cases c with
    | gt x y =>
      dsimp only at hm
      cases hy : asCellLit? y with
      | some v₁ =>
        rw [hy] at hm
        rw [asCellLit?_spec hy] at hc'
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, hge⟩
        exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
          (Cell.sqlGt_ne_of_gt (Cell.sqlGt_of_gt_ge hc' hge)))
      | none =>
        rw [hy] at hm
        cases hx : asCellLit? x with
        | none => rw [hx] at hm; cases hm
        | some v₁ =>
          rw [hx] at hm
          rw [asCellLit?_spec hx] at hc'
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          rcases hm with ⟨rfl, hge⟩
          have hgt : v₂.sqlGt (y.eval r) = some true := Cell.sqlGt_of_ge_gt hge hc'
          have hne := Cell.sqlGt_ne_of_gt hgt
          rw [sqlEq_comm] at hne
          exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr hne)
    | neg c' =>
      cases c' with
      | gt x y =>
        dsimp only at hm
        cases hx : asCellLit? x with
        | some v₁ =>
          rw [hx] at hm
          rw [asCellLit?_spec hx] at hc'
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          rcases hm with ⟨rfl, hgt⟩
          have hcFalse : v₁.sqlGt (y.eval r) = some false := (Pred.neg_spec r _).mp hc'
          exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr
            (Cell.sqlGt_ne_of_gt (Cell.sqlGe_trans_gt hcFalse hgt)))
        | none =>
          rw [hx] at hm
          cases hy : asCellLit? y with
          | none => rw [hy] at hm; cases hm
          | some v₁ =>
            rw [hy] at hm
            rw [asCellLit?_spec hy] at hc'
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            rcases hm with ⟨rfl, hgt⟩
            have hcFalse : (x.eval r).sqlGt v₁ = some false := (Pred.neg_spec r _).mp hc'
            have hne := Cell.sqlGt_ne_of_gt (Cell.gt_trans_sqlGe hgt hcFalse)
            rw [sqlEq_comm] at hne
            exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr hne)
      | _ => cases hm
    | _ => cases hm

theorem Pred.rangeImplies_sound (c q : Pred) (r : Row)
    (hi : c.rangeImplies q = true) (hc : test c r = true) :
    test q r = true := by
  have hc' := (testTrue_iff c r).mp hc
  cases q with
  | gt a b =>
    dsimp only [rangeImplies] at hi
    cases hb : asCellLit? b with
    | some v₂ =>
      rw [hb] at hi; rw [asCellLit?_spec hb]
      exact impliesGtRight_sound hi hc
    | none =>
      rw [hb] at hi
      cases ha : asCellLit? a with
      | none => rw [ha] at hi; cases hi
      | some v₂ =>
        rw [ha] at hi; rw [asCellLit?_spec ha]
        exact impliesGtLeft_sound hi hc
  | neg q' =>
    cases q' with
    | gt a b =>
      dsimp only [rangeImplies] at hi
      cases ha : asCellLit? a with
      | some v₂ =>
        rw [ha] at hi; rw [asCellLit?_spec ha]
        exact impliesNegGtLeft_sound hi hc
      | none =>
        rw [ha] at hi
        cases hb : asCellLit? b with
        | some v₂ =>
          rw [hb] at hi; rw [asCellLit?_spec hb]
          exact impliesNegGtRight_sound hi hc
        | none =>
          rw [hb] at hi
          cases c with
          | gt x y =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hi
            rcases hi with ⟨rfl, rfl⟩
            exact (testTrue_iff _ r).mpr ((Pred.neg_spec r _).mpr (Cell.sqlGe_of_gt hc'))
          | _ => cases hi
    | eq a b =>
      dsimp only [rangeImplies] at hi
      cases hb : asCellLit? b with
      | none => rw [hb] at hi; cases hi
      | some v₂ =>
        rw [hb] at hi; rw [asCellLit?_spec hb]
        exact impliesNegEqRight_sound hi hc
    | _ => cases hi
  | _ => cases hi

end SummonDB
