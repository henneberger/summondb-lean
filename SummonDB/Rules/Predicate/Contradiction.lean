import SummonDB.Rules.Predicate.Facts

namespace SummonDB

theorem testTrue_iff (p : Pred) (r : Row) :
    test p r = true ↔ p.eval r = some true := by
  unfold test Truth.accept
  cases p.eval r with
  | none => simp
  | some b => cases b <;> simp

/-- Extract `(e, v)` when `p` asserts `e.eval r = v` (via `eq`, `notDistinct`, or `isNull`). -/
def Pred.eqLit? : Pred → Option (Expr × Cell)
  | .eq a (.lit v) => some (a, v)
  | .eq (.lit v) a => some (a, v)
  | .notDistinct a (.lit v) => some (a, v)
  | .notDistinct (.lit v) a => some (a, v)
  | .isNull a => some (a, .null)
  | _ => none

theorem Pred.eqLit?_sound {p : Pred} {a : Expr} {v : Cell} {r : Row}
    (h : p.eqLit? = some (a, v)) (ht : test p r = true) :
    a.eval r = v := by
  have ht' := (testTrue_iff p r).mp ht
  unfold eqLit? at h
  split at h
  · cases h; exact ((Pred.eq_spec r _ _).mp ht').2
  · cases h; exact (((Pred.eq_spec r _ _).mp ht').2).symm
  · cases h; simpa [eval, Expr.eval] using ht'
  · cases h; exact (by simpa [eval, Expr.eval] using ht' : v = a.eval r).symm
  · cases h; simpa [eval, Expr.eval] using ht'
  · contradiction

private def checkEqLitContra (p q : Pred) : Bool :=
  match p.eqLit?, q.eqLit? with
  | some (a, v1), some (b, v2) => a == b && v1 != v2
  | _, _ => false

private theorem checkEqLitContra_sound {p q : Pred} {r : Row}
    (h : checkEqLitContra p q = true) (hp : test p r = true) (hq : test q r = true) : False := by
  unfold checkEqLitContra at h
  cases hp1 : p.eqLit? with
  | none => simp [hp1] at h
  | some av1 =>
    cases hq1 : q.eqLit? with
    | none => simp [hp1, hq1] at h
    | some bv2 =>
      rcases av1 with ⟨a, v1⟩
      rcases bv2 with ⟨b, v2⟩
      simp only [hp1, hq1, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h with ⟨rfl, hne⟩
      exact hne ((Pred.eqLit?_sound hp1 hp).symm.trans (Pred.eqLit?_sound hq1 hq))

private def checkEqGtContra (p q : Pred) : Bool :=
  match p.eqLit?, q with
  | some (a, v1), .gt b (.lit v2) => a == b && v1.sqlGt v2 != some true
  | some (a, v1), .gt (.lit v2) b => a == b && v2.sqlGt v1 != some true
  | _, _ => false

private theorem checkEqGtContra_sound {p q : Pred} {r : Row}
    (h : checkEqGtContra p q = true) (hp : test p r = true) (hq : test q r = true) : False := by
  unfold checkEqGtContra at h
  cases hp1 : p.eqLit? with
  | none => simp [hp1] at h
  | some av1 =>
    rcases av1 with ⟨a, v1⟩
    simp only [hp1] at h
    have ha := Pred.eqLit?_sound hp1 hp
    cases q with
    | gt x y =>
      have hq' : (x.eval r).sqlGt (y.eval r) = some true := (testTrue_iff _ r).mp hq
      cases y with
      | lit v2 =>
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
        rcases h with ⟨rfl, hne⟩
        rw [ha, Expr.eval] at hq'
        exact hne hq'
      | _ =>
        cases x with
        | lit v2 =>
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
          rcases h with ⟨rfl, hne⟩
          rw [ha, Expr.eval] at hq'
          exact hne hq'
        | _ => simp at h
    | _ => simp at h

private def checkNullContra (p q : Pred) : Bool :=
  match p with
  | .isNull a => q.rejectsNull a
  | _ => false

private theorem checkNullContra_sound {p q : Pred} {r : Row}
    (h : checkNullContra p q = true) (hp : test p r = true) (hq : test q r = true) : False := by
  cases p with
  | isNull a =>
    have hnull : a.eval r = .null := by
      have hp' := (testTrue_iff _ r).mp hp
      simpa [Pred.eval] using hp'
    exact Pred.rejectsNull_sound a q r h hq hnull
  | _ => simp [checkNullContra] at h

private def checkGtPairContra (p q : Pred) : Bool :=
  match p, q with
  | .gt a b, .gt c d =>
      (a == d && b == c) ||
      match b, c with
      | .lit v1, .lit v2 => a == d && v2.sqlGt v1 != some true
      | _, _ => false
  | .gt a b, .eq c d => (a == c && b == d) || (a == d && b == c)
  | .gt a b, .notDistinct c d => (a == c && b == d) || (a == d && b == c)
  | _, _ => false

private theorem checkGtPairContra_sound {p q : Pred} {r : Row}
    (h : checkGtPairContra p q = true) (hp : test p r = true) (hq : test q r = true) : False := by
  have hp' := (testTrue_iff p r).mp hp
  have hq' := (testTrue_iff q r).mp hq
  unfold checkGtPairContra at h
  split at h
  · next a b c d =>
    simp only [Bool.or_eq_true] at h
    rcases h with hasym | hbound
    · simp only [Bool.and_eq_true, beq_iff_eq] at hasym
      rcases hasym with ⟨rfl, rfl⟩
      exact Cell.sqlGt_asymm hp' hq'
    · cases b with
      | lit v1 =>
        cases c with
        | lit v2 =>
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbound
          rcases hbound with ⟨rfl, hne⟩
          exact hne (Cell.sqlGt_trans hq' hp')
        | _ => simp at hbound
      | _ => simp at hbound
  · next a b c d =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have heq := ((Pred.eq_spec r c d).mp hq').2
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Pred.eval, heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
    · rw [Pred.eval, ← heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
  · next a b c d =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    have heq : c.eval r = d.eval r := by simpa [Pred.eval] using hq'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Pred.eval, heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
    · rw [Pred.eval, ← heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
  · contradiction

/-- Check whether two conjuncts cannot simultaneously accept any row. -/
def Pred.pairContradicts (p q : Pred) : Bool :=
  (p == .neg q) || (q == .neg p) ||
  checkEqLitContra p q ||
  checkNullContra p q || checkNullContra q p ||
  checkEqGtContra p q || checkEqGtContra q p ||
  checkGtPairContra p q || checkGtPairContra q p

theorem Pred.pairContradicts_sound (p q : Pred) (r : Row)
    (hc : p.pairContradicts q = true)
    (hp : test p r = true) (hq : test q r = true) : False := by
  unfold pairContradicts at hc
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with (((((((rfl | rfl) | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · have hp' := (testTrue_iff _ r).mp hp
    have hq' := (testTrue_iff _ r).mp hq
    rw [Pred.neg_spec, hq'] at hp'; contradiction
  · have hp' := (testTrue_iff _ r).mp hp
    have hq' := (testTrue_iff _ r).mp hq
    rw [Pred.neg_spec, hp'] at hq'; contradiction
  · exact checkEqLitContra_sound h1 hp hq
  · exact checkNullContra_sound h2 hp hq
  · exact checkNullContra_sound h3 hq hp
  · exact checkEqGtContra_sound h4 hp hq
  · exact checkEqGtContra_sound h5 hq hp
  · exact checkGtPairContra_sound h6 hp hq
  · exact checkGtPairContra_sound h7 hq hp

private def atomUnsat : Pred → Bool
  | .const false => true
  | .unknown => true
  | .eq a b => a == .lit .null || b == .lit .null
  | .gt a b => a == .lit .null || b == .lit .null || a == b
  | .neg (.const true) => true
  | .neg (.notDistinct a b) => a == b
  | .neg (.isNull e) => e == .lit .null
  | _ => false

private theorem atomUnsat_sound : ∀ (p : Pred), atomUnsat p = true → ∀ r, test p r = false
  | .const false, _, _ => rfl
  | .unknown, _, _ => rfl
  | .eq a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
    · simp [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
  | .gt a b, h, r => by
    simp only [atomUnsat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl
    · cases b.eval r <;> simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
    · cases a.eval r with
      | scalar s => cases s <;> simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
      | array _ | record _ | map _ => simp [test, Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?, Cell.null, Truth.accept]
    · cases hv : (a.eval r).compare? (a.eval r) with
      | none => simp [test, Pred.eval, Cell.sqlGt, hv, Truth.accept]
      | some ord =>
        cases ord with
        | lt | eq => simp [test, Pred.eval, Cell.sqlGt, hv, Truth.accept]
        | gt => exact absurd hv (Cell.compare?_self_ne_gt _)
  | .neg p, h, r => by
    cases p with
    | const b =>
      cases b
      · simp [atomUnsat] at h
      · rfl
    | notDistinct a b =>
      have hab : a = b := eq_of_beq h
      subst hab
      simp [test, Pred.eval, Truth.neg, Truth.accept]
    | isNull e =>
      have he : e = .lit .null := eq_of_beq h
      subst he
      rfl
    | _ => simp [atomUnsat] at h
  | .and _ _, h, _ | .or _ _, h, _ => by simp [atomUnsat] at h
  | .const true, h, _ => by simp [atomUnsat] at h
  | .isNull _, h, _ => by simp [atomUnsat] at h
  | .notDistinct _ _, h, _ => by simp [atomUnsat] at h

/-- Certified contradiction check in filter (`Truth.accept`) context.
When `p.isContradiction = true`, `test p r = false` for every row `r`. -/
def Pred.isContradiction : Pred → Bool
  | .or a b => a.isContradiction && b.isContradiction
  | .and a b =>
    a.isContradiction || b.isContradiction ||
    let cs := (Pred.and a b).conjuncts
    cs.any fun c1 => cs.any fun c2 => c1.pairContradicts c2
  | p => atomUnsat p

theorem Pred.isContradiction_sound (p : Pred) (r : Row)
    (hc : p.isContradiction = true) : test p r = false := by
  induction p with
  | const _ | unknown | isNull _ | notDistinct _ _ | eq _ _ | neg _ | gt _ _ =>
    exact atomUnsat_sound _ hc r
  | or a b iha ihb =>
    simp only [isContradiction, Bool.and_eq_true] at hc
    by_contra hne
    have hor := (Pred.or_spec r a b).mp ((testTrue_iff _ r).mp (Bool.eq_true_of_not_eq_false hne))
    rcases hor with ha | hb
    · have := iha hc.1
      rw [← testTrue_iff] at ha
      rw [this] at ha; contradiction
    · have := ihb hc.2
      rw [← testTrue_iff] at hb
      rw [this] at hb; contradiction
  | and a b iha ihb =>
    simp only [isContradiction, Bool.or_eq_true] at hc
    rcases hc with (ha | hb) | hpair
    · simp [test_and, iha ha]
    · simp [test_and, ihb hb]
    · by_contra hne
      have ht : test (.and a b) r = true := Bool.eq_true_of_not_eq_false hne
      rw [← Pred.test_conjuncts] at ht
      simp only [List.any_eq_true] at hpair
      obtain ⟨c1, hc1m, c2, hc2m, hp12⟩ := hpair
      exact pairContradicts_sound c1 c2 r hp12
        (List.all_eq_true.mp ht c1 hc1m) (List.all_eq_true.mp ht c2 hc2m)

end SummonDB
