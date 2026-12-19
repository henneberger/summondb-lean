import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Semantics.Predicates
import SummonDB.Rules.Expression.Normalize

namespace SummonDB

/-- Whether `c` is an ordered scalar cell for which `Cell.compare?` can return `some _`. -/
def Cell.isOrderedScalar : Cell → Bool
  | .scalar (.num _) | .scalar (.text _) | .scalar (.bool _)
  | .scalar (.date _) | .scalar (.timestamp _) | .scalar (.interval _)
  | .scalar (.binary _) => true
  | _ => false

theorem Cell.compare?_none_left {x : Cell} (h : x.isOrderedScalar = false) (y : Cell) :
    x.compare? y = none := by
  cases x with
  | scalar a => cases a <;> simp [isOrderedScalar] at h <;> rfl
  | array _ | record _ | map _ => rfl

theorem Cell.compare?_none_right (x : Cell) {y : Cell} (h : y.isOrderedScalar = false) :
    x.compare? y = none := by
  cases x with
  | scalar a =>
    cases y with
    | scalar b => cases a <;> cases b <;> simp [isOrderedScalar] at h <;> rfl
    | array _ | record _ | map _ => cases a <;> rfl
  | array _ | record _ | map _ => rfl

private theorem list_uint8_compare_self (xs : List UInt8) :
    compare xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (match compare a a with | .eq => compare xs xs | o => o) = .eq
    have ha : compare a a = .eq := by simp [compare, compareOfLessAndEq]
    rw [ha, ih]

private theorem list_uint8_compare_asymm {xs ys : List UInt8}
    (h : compare xs ys = .gt) : compare ys xs = .lt := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compare, List.compareLex] at h
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      change (match compare a b with | .eq => compare xs ys | o => o) = .gt at h
      change (match compare b a with | .eq => compare ys xs | o => o) = .lt
      by_cases hlt : a < b
      · have : compare a b = .lt := by simp [compare, compareOfLessAndEq, hlt]
        rw [this] at h; contradiction
      · by_cases heq : a = b
        · subst heq
          have : compare a a = .eq := by simp [compare, compareOfLessAndEq]
          rw [this] at h ⊢
          exact ih h
        · have hgt : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun hba => heq (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hba.symm)))
          have : compare b a = .lt := by simp [compare, compareOfLessAndEq, hgt]
          rw [this]

private theorem list_uint8_compare_trans {xs ys zs : List UInt8}
    (h1 : compare xs ys = .gt) (h2 : compare ys zs = .gt) : compare xs zs = .gt := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> simp [compare, List.compareLex] at h1
  | cons a xs ih =>
    cases ys with
    | nil => cases zs <;> simp [compare, List.compareLex] at h2
    | cons b ys =>
      cases zs with
      | nil => rfl
      | cons c zs =>
        change (match compare a b with | .eq => compare xs ys | o => o) = .gt at h1
        change (match compare b c with | .eq => compare ys zs | o => o) = .gt at h2
        change (match compare a c with | .eq => compare xs zs | o => o) = .gt
        have hba : b ≤ a := by
          by_contra hlt
          have hab : a < b := Nat.lt_of_not_ge hlt
          have : compare a b = .lt := by simp [compare, compareOfLessAndEq, hab]
          rw [this] at h1; contradiction
        have hcb : c ≤ b := by
          by_contra hlt
          have hbc : b < c := Nat.lt_of_not_ge hlt
          have : compare b c = .lt := by simp [compare, compareOfLessAndEq, hbc]
          rw [this] at h2; contradiction
        by_cases hca : c < a
        · have hne : a ≠ c := fun h => by subst h; exact Nat.lt_irrefl _ hca
          have hnot : ¬ (a < c) := Nat.not_lt.mpr (Nat.le_of_lt hca)
          have : compare a c = .gt := by simp [compare, compareOfLessAndEq, hnot, hne]
          rw [this]
        · have hac : a ≤ c := Nat.le_of_not_lt hca
          have hab_eq : a = b := UInt8.le_antisymm (Nat.le_trans hac hcb) hba
          have hbc_eq : b = c := UInt8.le_antisymm (Nat.le_trans hba hac) hcb
          subst hab_eq; subst hbc_eq
          have heq : compare a a = .eq := by simp [compare, compareOfLessAndEq]
          rw [heq] at h1 h2 ⊢
          exact ih h1 h2

private theorem string_compare_self (s : String) : compare s s = .eq := by
  simp [compare, compareOfLessAndEq]

private theorem string_compare_asymm {a b : String} (h : compare a b = .gt) :
    compare b a ≠ .gt := by
  simp only [compare, compareOfLessAndEq] at h ⊢
  split at h
  · contradiction
  · split at h
    · contradiction
    · next hnot hne =>
      have hba : b < a := by
        have hle := String.le_of_not_lt hnot
        exact lt_of_le_of_ne hle (Ne.symm hne)
      simp [hba]

private theorem string_compare_trans {a b c : String}
    (h1 : compare a b = .gt) (h2 : compare b c = .gt) : compare a c = .gt := by
  simp only [compare, compareOfLessAndEq] at h1 h2 ⊢
  split at h1
  · contradiction
  · split at h1
    · contradiction
    · next hnot1 hne1 =>
      split at h2
      · contradiction
      · split at h2
        · contradiction
        · next hnot2 hne2 =>
          have hba : b < a := lt_of_le_of_ne (String.le_of_not_lt hnot1) (Ne.symm hne1)
          have hcb : c < b := lt_of_le_of_ne (String.le_of_not_lt hnot2) (Ne.symm hne2)
          have hca : c < a := lt_trans hcb hba
          have hnotac : ¬ (a < c) := not_lt.mpr (le_of_lt hca)
          have hneac : a ≠ c := ne_of_gt hca
          simp [hnotac, hneac]

theorem Cell.compare?_self_ne_gt (x : Cell) : x.compare? x ≠ some .gt := by
  cases x with
  | array _ | record _ | map _ => simp [compare?]
  | scalar a =>
    cases a with
    | null => simp [compare?]
    | num q => simp [compare?]
    | text s => simp [compare?, string_compare_self]
    | bool b => cases b <;> decide
    | date d | timestamp d | interval d => simp [compare?, compare, compareOfLessAndEq]
    | binary bs => simp [compare?, list_uint8_compare_self]

theorem Cell.compare?_asymm_gt {x y : Cell} (h : x.compare? y = some .gt) :
    y.compare? x ≠ some .gt := by
  cases x with
  | array _ | record _ | map _ => simp [compare?] at h
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> simp [compare?] at h
    | scalar b =>
      cases a <;> cases b <;> simp [compare?] at h ⊢
      · split at h
        · contradiction
        · split at h
          · contradiction
          · next hnot hne =>
            have hba : _ < _ := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
            simp [hba]
      · exact string_compare_asymm h
      · revert h; cases ‹Bool› <;> cases ‹Bool› <;> decide
      · simp [compare, compareOfLessAndEq] at h ⊢
        split at h
        · contradiction
        · split at h
          · contradiction
          · next hnot hne =>
            have hba : _ < _ := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
            simp [hba]
      · simp [compare, compareOfLessAndEq] at h ⊢
        split at h
        · contradiction
        · split at h
          · contradiction
          · next hnot hne =>
            have hba : _ < _ := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
            simp [hba]
      · simp [compare, compareOfLessAndEq] at h ⊢
        split at h
        · contradiction
        · split at h
          · contradiction
          · next hnot hne =>
            have hba : _ < _ := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
            simp [hba]
      · rw [list_uint8_compare_asymm h]; decide

theorem Cell.compare?_trans_gt {x y z : Cell}
    (h1 : x.compare? y = some .gt) (h2 : y.compare? z = some .gt) :
    x.compare? z = some .gt := by
  cases x with
  | array _ | record _ | map _ => simp [compare?] at h1
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> simp [compare?] at h1
    | scalar b =>
      cases z with
      | array _ | record _ | map _ => cases b <;> simp [compare?] at h2
      | scalar c =>
        cases a <;> cases b <;> cases c <;> simp [compare?] at h1 h2 ⊢
        · split at h1
          · contradiction
          · split at h1
            · contradiction
            · split at h2
              · contradiction
              · split at h2
                · contradiction
                · next hnot1 hne1 hnot2 hne2 =>
                  have hba := lt_of_le_of_ne (not_lt.mp hnot1) (Ne.symm hne1)
                  have hcb := lt_of_le_of_ne (not_lt.mp hnot2) (Ne.symm hne2)
                  have hca := lt_trans hcb hba
                  simp [not_lt.mpr hca.le, ne_of_gt hca]
        · exact string_compare_trans h1 h2
        · revert h1 h2; cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> decide
        · simp [compare, compareOfLessAndEq] at h1 h2 ⊢
          split at h1
          · contradiction
          · split at h1
            · contradiction
            · split at h2
              · contradiction
              · split at h2
                · contradiction
                · next hnot1 hne1 hnot2 hne2 =>
                  have hba := lt_of_le_of_ne (not_lt.mp hnot1) (Ne.symm hne1)
                  have hcb := lt_of_le_of_ne (not_lt.mp hnot2) (Ne.symm hne2)
                  have hca := lt_trans hcb hba
                  simp [not_lt.mpr hca.le, ne_of_gt hca]
        · simp [compare, compareOfLessAndEq] at h1 h2 ⊢
          split at h1
          · contradiction
          · split at h1
            · contradiction
            · split at h2
              · contradiction
              · split at h2
                · contradiction
                · next hnot1 hne1 hnot2 hne2 =>
                  have hba := lt_of_le_of_ne (not_lt.mp hnot1) (Ne.symm hne1)
                  have hcb := lt_of_le_of_ne (not_lt.mp hnot2) (Ne.symm hne2)
                  have hca := lt_trans hcb hba
                  simp [not_lt.mpr hca.le, ne_of_gt hca]
        · simp [compare, compareOfLessAndEq] at h1 h2 ⊢
          split at h1
          · contradiction
          · split at h1
            · contradiction
            · split at h2
              · contradiction
              · split at h2
                · contradiction
                · next hnot1 hne1 hnot2 hne2 =>
                  have hba := lt_of_le_of_ne (not_lt.mp hnot1) (Ne.symm hne1)
                  have hcb := lt_of_le_of_ne (not_lt.mp hnot2) (Ne.symm hne2)
                  have hca := lt_trans hcb hba
                  simp [not_lt.mpr hca.le, ne_of_gt hca]
        · exact list_uint8_compare_trans h1 h2

theorem Cell.sqlGt_eq_some_true {x y : Cell} :
    x.sqlGt y = some true ↔ x.compare? y = some .gt := by
  simp [sqlGt]

theorem Cell.sqlGt_irrefl (x : Cell) : x.sqlGt x ≠ some true := by
  rw [sqlGt_eq_some_true]
  exact compare?_self_ne_gt x

theorem Cell.sqlGt_asymm {x y : Cell} (h : x.sqlGt y = some true) :
    y.sqlGt x ≠ some true := by
  rw [sqlGt_eq_some_true] at h ⊢
  exact compare?_asymm_gt h

theorem Cell.sqlGt_trans {x y z : Cell}
    (h1 : x.sqlGt y = some true) (h2 : y.sqlGt z = some true) :
    x.sqlGt z = some true := by
  rw [sqlGt_eq_some_true] at h1 h2 ⊢
  exact compare?_trans_gt h1 h2

theorem Cell.sqlGt_isSome_nonnull {x y : Cell} {b : Bool} (h : x.sqlGt y = some b) :
    x ≠ .null ∧ y ≠ .null := by
  constructor
  · intro hx; subst hx; simp [sqlGt, compare?, Cell.null] at h
  · intro hy; subst hy; cases x with
    | scalar a => cases a <;> simp [sqlGt, compare?, Cell.null] at h
    | array _ | record _ | map _ => simp [sqlGt, compare?, Cell.null] at h

theorem Cell.sqlEq_isSome_nonnull {x y : Cell} {b : Bool} (h : x.sqlEq y = some b) :
    x ≠ .null ∧ y ≠ .null := by
  unfold sqlEq at h
  split at h
  · contradiction
  · next hne => exact not_or.mp hne

/-- Whether `e` strictly propagates `Cell.null` from `target`: whenever `target` evaluates
to `Cell.null`, `e` also evaluates to `Cell.null`. -/
def Expr.strictIn (target : Expr) : Expr → Bool
  | e => e == target || match e with
    | .abs x => x.strictIn target
    | .add a b | .mul a b => a.strictIn target || b.strictIn target
    | _ => false

theorem Expr.strictIn_null (target e : Expr) (r : Row)
    (hs : e.strictIn target = true) (hn : target.eval r = .null) :
    e.eval r = .null := by
  induction e with
  | lit v =>
    simp only [strictIn, Bool.or_false, beq_iff_eq] at hs
    rw [hs, hn]
  | col i =>
    simp only [strictIn, Bool.or_false, beq_iff_eq] at hs
    rw [hs, hn]
  | abs a ih =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | ha
    · exact hn
    · simp [eval, ih ha, Cell.absolute, Cell.null, Cell.number?]
  | add a b iha ihb =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | ha | hb
    · exact hn
    · simp [eval, iha ha, Cell.arith, Cell.null, Cell.number?]
    · simp [eval, ihb hb, Cell.arith_none_right _ _ (by rfl)]
  | mul a b iha ihb =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | ha | hb
    · exact hn
    · simp [eval, iha ha, Cell.arith, Cell.null, Cell.number?]
    · simp [eval, ihb hb, Cell.arith_none_right _ _ (by rfl)]

/-- Whether `p` is guaranteed to evaluate to a two-valued `some b` (never `none` / UNKNOWN). -/
def Pred.isBoolean : Pred → Bool
  | .const _ | .isNull _ | .notDistinct _ _ => true
  | .neg p => p.isBoolean
  | .and a b | .or a b => a.isBoolean && b.isBoolean
  | .unknown | .gt _ _ | .eq _ _ => false

theorem Pred.isBoolean_spec (r : Row) (p : Pred) (h : p.isBoolean = true) :
    ∃ b : Bool, p.eval r = some b := by
  induction p with
  | const b => exact ⟨b, rfl⟩
  | unknown | gt _ _ | eq _ _ => simp [isBoolean] at h
  | isNull a => exact ⟨_, rfl⟩
  | notDistinct a b => exact ⟨_, rfl⟩
  | neg a ih =>
    obtain ⟨b, hb⟩ := ih h
    exact ⟨!b, by simp [eval, hb, Truth.neg]⟩
  | and a b iha ihb =>
    simp only [isBoolean, Bool.and_eq_true] at h
    obtain ⟨ba, hba⟩ := iha h.1
    obtain ⟨bb, hbb⟩ := ihb h.2
    cases ba <;> cases bb <;> exact ⟨_, by simp [eval, hba, hbb, Truth.and]⟩
  | or a b iha ihb =>
    simp only [isBoolean, Bool.and_eq_true] at h
    obtain ⟨ba, hba⟩ := iha h.1
    obtain ⟨bb, hbb⟩ := ihb h.2
    cases ba <;> cases bb <;> exact ⟨_, by simp [eval, hba, hbb, Truth.or]⟩

/-- Flatten top-level conjunctions into a list of conjuncts. -/
def Pred.conjuncts : Pred → List Pred
  | .and a b => a.conjuncts ++ b.conjuncts
  | p => [p]

/-- Rebuild a conjunction from a list of conjuncts. -/
def Pred.ofConjuncts : List Pred → Pred
  | [] => .const true
  | [p] => p
  | p :: ps => .and p (ofConjuncts ps)

theorem Pred.test_conjuncts (p : Pred) (r : Row) :
    p.conjuncts.all (fun c => test c r) = test p r := by
  induction p with
  | and a b iha ihb =>
    simp [conjuncts, List.all_append, iha, ihb]
  | _ => simp [conjuncts]

theorem Pred.test_ofConjuncts (cs : List Pred) (r : Row) :
    test (Pred.ofConjuncts cs) r = cs.all (fun c => test c r) := by
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [ofConjuncts]
    | cons q qs =>
      simp only [ofConjuncts, test_and, List.all_cons]
      rw [ih]

/-- Certified NULL-rejection check: if `p.rejectsNull e = true`, then every row
accepted by `p` has `e.eval r ≠ Cell.null`. Reusable by join/outer-to-inner rules. -/
def Pred.rejectsNull (e : Expr) : Pred → Bool
  | .const false | .unknown => true
  | .neg (.isNull a) => a.strictIn e
  | .eq a b | .neg (.eq a b) | .gt a b | .neg (.gt a b) => a.strictIn e || b.strictIn e
  | .and a b => a.rejectsNull e || b.rejectsNull e
  | .or a b => a.rejectsNull e && b.rejectsNull e
  | _ => false

theorem Pred.rejectsNull_sound (e : Expr) (p : Pred) (r : Row)
    (h : p.rejectsNull e = true) (ht : test p r = true) :
    e.eval r ≠ .null := by
  intro hnull
  induction p with
  | const b =>
    cases b <;> simp [rejectsNull] at h
    simp [test, eval, Truth.accept] at ht
  | unknown =>
    simp [test, eval, Truth.accept] at ht
  | isNull _ | notDistinct _ _ =>
    simp [rejectsNull] at h
  | eq a b =>
    simp only [rejectsNull, Bool.or_eq_true] at h
    simp only [test, eval, Truth.accept] at ht
    cases heq : (a.eval r).sqlEq (b.eval r) with
    | none => simp [heq] at ht
    | some v =>
      have ⟨hna, hnb⟩ := Cell.sqlEq_isSome_nonnull heq
      rcases h with ha | hb
      · exact hna (Expr.strictIn_null e a r ha hnull)
      · exact hnb (Expr.strictIn_null e b r hb hnull)
  | gt a b =>
    simp only [rejectsNull, Bool.or_eq_true] at h
    simp only [test, eval, Truth.accept] at ht
    cases hgt : (a.eval r).sqlGt (b.eval r) with
    | none => simp [hgt] at ht
    | some v =>
      have ⟨hna, hnb⟩ := Cell.sqlGt_isSome_nonnull hgt
      rcases h with ha | hb
      · exact hna (Expr.strictIn_null e a r ha hnull)
      · exact hnb (Expr.strictIn_null e b r hb hnull)
  | neg q _ =>
    cases q with
    | isNull a =>
      simp only [rejectsNull] at h
      have ha := Expr.strictIn_null e a r h hnull
      simp [test, eval, ha, Truth.neg, Truth.accept] at ht
    | eq a b =>
      simp only [rejectsNull, Bool.or_eq_true] at h
      simp only [test, eval, Truth.neg, Truth.accept] at ht
      cases heq : (a.eval r).sqlEq (b.eval r) with
      | none => simp [heq] at ht
      | some v =>
        have ⟨hna, hnb⟩ := Cell.sqlEq_isSome_nonnull heq
        rcases h with ha | hb
        · exact hna (Expr.strictIn_null e a r ha hnull)
        · exact hnb (Expr.strictIn_null e b r hb hnull)
    | gt a b =>
      simp only [rejectsNull, Bool.or_eq_true] at h
      simp only [test, eval, Truth.neg, Truth.accept] at ht
      cases hgt : (a.eval r).sqlGt (b.eval r) with
      | none => simp [hgt] at ht
      | some v =>
        have ⟨hna, hnb⟩ := Cell.sqlGt_isSome_nonnull hgt
        rcases h with ha | hb
        · exact hna (Expr.strictIn_null e a r ha hnull)
        · exact hnb (Expr.strictIn_null e b r hb hnull)
    | _ => simp [rejectsNull] at h
  | and a b iha ihb =>
    simp only [rejectsNull, Bool.or_eq_true] at h
    simp only [test_and, Bool.and_eq_true] at ht
    rcases h with ha | hb
    · exact iha ha ht.1
    · exact ihb hb ht.2
  | or a b iha ihb =>
    simp only [rejectsNull, Bool.and_eq_true] at h
    have hor : a.eval r = some true ∨ b.eval r = some true := by
      rw [← Pred.or_spec]
      cases hev : (Pred.or a b).eval r with
      | none => simp [test, hev, Truth.accept] at ht
      | some v => cases v <;> simp [test, hev, Truth.accept] at ht ⊢
    rcases hor with ha | hb
    · exact iha h.1 (by simp [test, ha, Truth.accept])
    · exact ihb h.2 (by simp [test, hb, Truth.accept])

/-- Extract expression equalities guaranteed to hold on every row accepted by `p`.
Includes symmetric pairs and `isNull a` as `(a, .lit .null)`. Reusable by join rules. -/
def Pred.impliedEqs (p : Pred) : List (Expr × Expr) :=
  p.conjuncts.flatMap fun
    | .eq a b | .notDistinct a b => [(a, b), (b, a)]
    | .isNull a => [(a, .lit .null), (.lit .null, a)]
    | _ => []

theorem Pred.impliedEqs_sound (p : Pred) (r : Row) (a b : Expr)
    (hmem : (a, b) ∈ p.impliedEqs) (ht : test p r = true) :
    a.eval r = b.eval r := by
  rw [← Pred.test_conjuncts] at ht
  simp only [impliedEqs, List.mem_flatMap] at hmem
  obtain ⟨c, hc_mem, hc_pair⟩ := hmem
  have hct : test c r = true := List.all_eq_true.mp ht c hc_mem
  cases c with
  | eq x y =>
    have hxy : x.eval r = y.eval r := by
      have : (Pred.eq x y).eval r = some true := by
        cases hv : (Pred.eq x y).eval r with
        | none => simp [test, hv, Truth.accept] at hct
        | some v => cases v <;> simp [test, hv, Truth.accept] at hct ⊢
      exact ((Pred.eq_spec r x y).mp this).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc_pair
    rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  | notDistinct x y =>
    have hxy : x.eval r = y.eval r := by
      simp [test, eval, Truth.accept] at hct
      exact hct
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc_pair
    rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  | isNull x =>
    have hxn : x.eval r = .null := by
      simp [test, eval, Truth.accept] at hct
      exact hct
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc_pair
    rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxn
    · exact hxn.symm
  | _ => simp at hc_pair

private def testTrue_iff (p : Pred) (r : Row) :
    test p r = true ↔ p.eval r = some true := by
  unfold test Truth.accept
  cases p.eval r with
  | none => simp
  | some b => cases b <;> simp

/-- Check whether two conjuncts cannot simultaneously accept any row. -/
def Pred.pairContradicts (p q : Pred) : Bool :=
  (p == .neg q) || (q == .neg p) ||
  match p, q with
  | .gt a b, .gt c d => a == d && b == c
  | .gt a b, .eq c d | .eq c d, .gt a b
  | .gt a b, .notDistinct c d | .notDistinct c d, .gt a b =>
      (a == c && b == d) || (a == d && b == c)
  | .isNull a, r | r, .isNull a => r.rejectsNull a
  | .eq a (.lit v1), .eq b (.lit v2)
  | .eq a (.lit v1), .eq (.lit v2) b
  | .eq (.lit v1) a, .eq b (.lit v2)
  | .eq (.lit v1) a, .eq (.lit v2) b => a == b && v1 != v2
  | .notDistinct a (.lit v1), .notDistinct b (.lit v2)
  | .notDistinct a (.lit v1), .notDistinct (.lit v2) b
  | .notDistinct (.lit v1) a, .notDistinct b (.lit v2)
  | .notDistinct (.lit v1) a, .notDistinct (.lit v2) b => a == b && v1 != v2
  | .eq a (.lit v1), .notDistinct b (.lit v2)
  | .eq a (.lit v1), .notDistinct (.lit v2) b
  | .eq (.lit v1) a, .notDistinct b (.lit v2)
  | .eq (.lit v1) a, .notDistinct (.lit v2) b
  | .notDistinct a (.lit v1), .eq b (.lit v2)
  | .notDistinct a (.lit v1), .eq (.lit v2) b
  | .notDistinct (.lit v1) a, .eq b (.lit v2)
  | .notDistinct (.lit v1) a, .eq (.lit v2) b => a == b && v1 != v2
  | .gt a (.lit v1), .gt (.lit v2) b | .gt (.lit v2) b, .gt a (.lit v1) =>
      a == b && v2.sqlGt v1 != some true
  | .eq a (.lit v1), .gt b (.lit v2) | .eq (.lit v1) a, .gt b (.lit v2)
  | .gt b (.lit v2), .eq a (.lit v1) | .gt b (.lit v2), .eq (.lit v1) a =>
      a == b && v1.sqlGt v2 != some true
  | .eq a (.lit v1), .gt (.lit v2) b | .eq (.lit v1) a, .gt (.lit v2) b
  | .gt (.lit v2) b, .eq a (.lit v1) | .gt (.lit v2) b, .eq (.lit v1) a =>
      a == b && v2.sqlGt v1 != some true
  | _, _ => false

theorem Pred.pairContradicts_sound (p q : Pred) (r : Row)
    (hc : p.pairContradicts q = true)
    (hp : test p r = true) (hq : test q r = true) : False := by
  have hp' := (testTrue_iff p r).mp hp
  have hq' := (testTrue_iff q r).mp hq
  unfold pairContradicts at hc
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with (rfl | rfl) | hmatch
  · rw [Pred.neg_spec] at hp'
    rw [hq'] at hp'; contradiction
  · rw [Pred.neg_spec] at hq'
    rw [hp'] at hq'; contradiction
  · split at hmatch
    · next a b c d =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩
      exact Cell.sqlGt_asymm hp' hq'
    · next a b c d =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      have heq := ((Pred.eq_spec r c d).mp hq').2
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Pred.eval, heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
      · rw [Pred.eval, ← heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
    · next c d a b =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      have heq := ((Pred.eq_spec r c d).mp hp').2
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Pred.eval, heq] at hq'; exact Cell.sqlGt_irrefl _ hq'
      · rw [Pred.eval, ← heq] at hq'; exact Cell.sqlGt_irrefl _ hq'
    · next a b c d =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      have heq : c.eval r = d.eval r := by simpa [Pred.eval] using hq'
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Pred.eval, heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
      · rw [Pred.eval, ← heq] at hp'; exact Cell.sqlGt_irrefl _ hp'
    · next c d a b =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      have heq : c.eval r = d.eval r := by simpa [Pred.eval] using hp'
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Pred.eval, heq] at hq'; exact Cell.sqlGt_irrefl _ hq'
      · rw [Pred.eval, ← heq] at hq'; exact Cell.sqlGt_irrefl _ hq'
    · next a r' =>
      have hnull : a.eval r = .null := by simpa [Pred.eval] using hp'
      exact rejectsNull_sound a r' r hmatch hq hnull
    · next r' a =>
      have hnull : a.eval r = .null := by simpa [Pred.eval] using hq'
      exact rejectsNull_sound a r' r hmatch hp hnull
    · next a v1 b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r a (.lit v1)).mp hp').2
      have h2 := ((Pred.eq_spec r a (.lit v2)).mp hq').2
      exact hne (h1.symm.trans h2)
    · next a v1 v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r a (.lit v1)).mp hp').2
      have h2 := ((Pred.eq_spec r (.lit v2) a).mp hq').2
      exact hne (h1.symm.trans h2.symm)
    · next v1 a b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r (.lit v1) a).mp hp').2
      have h2 := ((Pred.eq_spec r a (.lit v2)).mp hq').2
      exact hne (h1.trans h2)
    · next v1 a v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r (.lit v1) a).mp hp').2
      have h2 := ((Pred.eq_spec r (.lit v2) a).mp hq').2
      exact hne (h1.trans h2.symm)
    · next a v1 b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : a.eval r = v1 := by simpa [Pred.eval] using hp'
      have h2 : a.eval r = v2 := by simpa [Pred.eval] using hq'
      exact hne (h1.symm.trans h2)
    · next a v1 v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : a.eval r = v1 := by simpa [Pred.eval] using hp'
      have h2 : v2 = a.eval r := by simpa [Pred.eval] using hq'
      exact hne (h1.symm.trans h2.symm)
    · next v1 a b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : v1 = a.eval r := by simpa [Pred.eval] using hp'
      have h2 : a.eval r = v2 := by simpa [Pred.eval] using hq'
      exact hne (h1.trans h2)
    · next v1 a v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : v1 = a.eval r := by simpa [Pred.eval] using hp'
      have h2 : v2 = a.eval r := by simpa [Pred.eval] using hq'
      exact hne (h1.trans h2.symm)
    · next a v1 b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r a (.lit v1)).mp hp').2
      have h2 : a.eval r = v2 := by simpa [Pred.eval] using hq'
      exact hne (h1.symm.trans h2)
    · next a v1 v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r a (.lit v1)).mp hp').2
      have h2 : v2 = a.eval r := by simpa [Pred.eval] using hq'
      exact hne (h1.symm.trans h2.symm)
    · next v1 a b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r (.lit v1) a).mp hp').2
      have h2 : a.eval r = v2 := by simpa [Pred.eval] using hq'
      exact hne (h1.trans h2)
    · next v1 a v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r (.lit v1) a).mp hp').2
      have h2 : v2 = a.eval r := by simpa [Pred.eval] using hq'
      exact hne (h1.trans h2.symm)
    · next a v1 b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : a.eval r = v1 := by simpa [Pred.eval] using hp'
      have h2 := ((Pred.eq_spec r a (.lit v2)).mp hq').2
      exact hne (h1.symm.trans h2)
    · next a v1 v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : a.eval r = v1 := by simpa [Pred.eval] using hp'
      have h2 := ((Pred.eq_spec r (.lit v2) a).mp hq').2
      exact hne (h1.symm.trans h2.symm)
    · next v1 a b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : v1 = a.eval r := by simpa [Pred.eval] using hp'
      have h2 := ((Pred.eq_spec r a (.lit v2)).mp hq').2
      exact hne (h1.trans h2)
    · next v1 a v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 : v1 = a.eval r := by simpa [Pred.eval] using hp'
      have h2 := ((Pred.eq_spec r (.lit v2) a).mp hq').2
      exact hne (h1.trans h2.symm)
    · next a v1 v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      exact hne (Cell.sqlGt_trans hq' hp')
    · next v2 b a v1 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      exact hne (Cell.sqlGt_trans hp' hq')
    · next a v1 b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r a (.lit v1)).mp hp').2
      rw [Pred.eval, Expr.eval, h1] at hq'
      exact hne hq'
    · next v1 a b v2 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r (.lit v1) a).mp hp').2
      rw [Pred.eval, Expr.eval, ← h1] at hq'
      exact hne hq'
    · next b v2 a v1 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h2 := ((Pred.eq_spec r a (.lit v1)).mp hq').2
      rw [Pred.eval, Expr.eval, h2] at hp'
      exact hne hp'
    · next b v2 v1 a =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h2 := ((Pred.eq_spec r (.lit v1) a).mp hq').2
      rw [Pred.eval, Expr.eval, ← h2] at hp'
      exact hne hp'
    · next a v1 v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r a (.lit v1)).mp hp').2
      rw [Pred.eval, Expr.eval, h1] at hq'
      exact hne hq'
    · next v1 a v2 b =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h1 := ((Pred.eq_spec r (.lit v1) a).mp hp').2
      rw [Pred.eval, Expr.eval, ← h1] at hq'
      exact hne hq'
    · next v2 b a v1 =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h2 := ((Pred.eq_spec r a (.lit v1)).mp hq').2
      rw [Pred.eval, Expr.eval, h2] at hp'
      exact hne hp'
    · next v2 b v1 a =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hmatch
      rcases hmatch with ⟨rfl, hne⟩
      have h2 := ((Pred.eq_spec r (.lit v1) a).mp hq').2
      rw [Pred.eval, Expr.eval, ← h2] at hp'
      exact hne hp'
    · contradiction

/-- Certified contradiction check in filter (`Truth.accept`) context.
When `p.isContradiction = true`, `test p r = false` for every row `r`. -/
def Pred.isContradiction : Pred → Bool
  | .const false | .unknown => true
  | .gt a b => a == b
  | .or a b => a.isContradiction && b.isContradiction
  | p@(.and _ _) =>
    let cs := p.conjuncts
    cs.any (fun
      | .const false | .unknown => true
      | .gt a b => a == b
      | .or a b => a.isContradiction && b.isContradiction
      | _ => false) ||
    cs.any fun c1 => cs.any fun c2 => c1.pairContradicts c2
  | _ => false

theorem Pred.isContradiction_sound (p : Pred) (r : Row)
    (hc : p.isContradiction = true) : test p r = false := by
  by_contra hne
  have ht : test p r = true := Bool.eq_true_of_not_eq_false hne
  have aux : ∀ q : Pred,
      (match q with
        | .const false | .unknown => true
        | .gt a b => a == b
        | .or a b => a.isContradiction && b.isContradiction
        | _ => false) = true → test q r = true → False := by
    intro q
    induction q with
    | const b =>
      cases b <;> intro hq hqt
      · simp [test, eval, Truth.accept] at hqt
      · contradiction
    | unknown =>
      intro _ hqt; simp [test, eval, Truth.accept] at hqt
    | gt a b =>
      intro hq hqt
      have hab : a = b := eq_of_beq hq
      subst hab
      exact Cell.sqlGt_irrefl (a.eval r) ((testTrue_iff _ r).mp hqt)
    | or a b _ _ =>
      intro hq hqt
      simp only [Bool.and_eq_true] at hq
      have hor := (Pred.or_spec r a b).mp ((testTrue_iff _ r).mp hqt)
      rcases hor with ha | hb
      · exact (by rw [isContradiction_sound a r hq.1] at *; exact absurd ha (by simp [testTrue_iff]))
      · exact (by rw [isContradiction_sound b r hq.2] at *; exact absurd hb (by simp [testTrue_iff]))
    | _ => intro hq; contradiction
  cases p with
  | const b =>
    cases b <;> simp [isContradiction] at hc
    simp [test, eval, Truth.accept] at ht
  | unknown =>
    simp [test, eval, Truth.accept] at ht
  | gt a b =>
    have hab : a = b := eq_of_beq hc
    subst hab
    exact Cell.sqlGt_irrefl (a.eval r) ((testTrue_iff _ r).mp ht)
  | or a b =>
    simp only [isContradiction, Bool.and_eq_true] at hc
    have hor := (Pred.or_spec r a b).mp ((testTrue_iff _ r).mp ht)
    rcases hor with ha | hb
    · have := isContradiction_sound a r hc.1
      rw [testTrue_iff] at this
      simp [test, ha, Truth.accept] at this
    · have := isContradiction_sound b r hc.2
      simp [test, hb, Truth.accept] at this
  | and a b =>
    rw [← Pred.test_conjuncts] at ht
    simp only [isContradiction, Bool.or_eq_true, List.any_eq_true] at hc
    rcases hc with ⟨c, hcm, hcc⟩ | ⟨c1, hc1m, c2, hc2m, hpair⟩
    · exact aux c hcc (List.all_eq_true.mp ht c hcm)
    · exact pairContradicts_sound c1 c2 r hpair
        (List.all_eq_true.mp ht c1 hc1m) (List.all_eq_true.mp ht c2 hc2m)
  | _ => simp [isContradiction] at hc

/-- Single conjunct implication check `c ⊢ q` in filter context. -/
def Pred.conjunctImplies (c q : Pred) : Bool :=
  c == q || match q with
  | .const true => true
  | .neg (.isNull a) => c.rejectsNull a
  | .notDistinct a b =>
      a == b || match c with
      | .eq x y | .notDistinct x y => (x == a && y == b) || (x == b && y == a)
      | _ => false
  | .eq a b =>
      (a == b && c.rejectsNull a) || match c with
      | .eq x y => x == b && y == a
      | _ => false
  | .gt a (.lit v2) =>
      match c with
      | .gt x (.lit v1) => x == a && v1.sqlGt v2 == some true
      | .eq x (.lit v1) | .eq (.lit v1) x => x == a && v1.sqlGt v2 == some true
      | _ => false
  | .gt (.lit v2) a =>
      match c with
      | .gt (.lit v1) x => x == a && v2.sqlGt v1 == some true
      | .eq x (.lit v1) | .eq (.lit v1) x => x == a && v2.sqlGt v1 == some true
      | _ => false
  | _ => false

theorem Pred.conjunctImplies_sound (c q : Pred) (r : Row)
    (hi : c.conjunctImplies q = true) (hc : test c r = true) :
    test q r = true := by
  unfold conjunctImplies at hi
  simp only [Bool.or_eq_true, beq_iff_eq] at hi
  rcases hi with rfl | hm
  · exact hc
  · have hc' := (testTrue_iff c r).mp hc
    split at hm
    · rfl
    · next a =>
      have hna := rejectsNull_sound a c r hm hc
      simp [test, eval, hna, Truth.neg, Truth.accept]
    · next a b =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm with rfl | hm'
      · simp [test, eval, Truth.accept]
      · split at hm'
        · next x y =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm'
          have hxy := ((Pred.eq_spec r x y).mp hc').2
          rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [test, eval, hxy, Truth.accept]
        · next x y =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm'
          have hxy : x.eval r = y.eval r := by simpa [Pred.eval] using hc'
          rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [test, eval, hxy, Truth.accept]
        · contradiction
    · next a b =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨rfl, hrn⟩ | hm'
      · have hna := rejectsNull_sound a c r hrn hc
        rw [testTrue_iff, Pred.eq_spec]
        exact ⟨hna, rfl⟩
      · split at hm'
        · next x y =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hm'
          rcases hm' with ⟨rfl, rfl⟩
          have ⟨hnx, hxy⟩ := (Pred.eq_spec r x y).mp hc'
          rw [testTrue_iff, Pred.eq_spec]
          exact ⟨by rw [← hxy]; exact hnx, hxy.symm⟩
        · contradiction
    · next a v2 =>
      split at hm
      · next x v1 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, hgt⟩
        rw [testTrue_iff]
        exact Cell.sqlGt_trans hc' hgt
      · next x v1 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, hgt⟩
        have h1 := ((Pred.eq_spec r x (.lit v1)).mp hc').2
        rw [testTrue_iff, Pred.eval, Expr.eval, h1]
        exact hgt
      · next v1 x =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, hgt⟩
        have h1 := ((Pred.eq_spec r (.lit v1) x).mp hc').2
        rw [testTrue_iff, Pred.eval, Expr.eval, ← h1]
        exact hgt
      · contradiction
    · next v2 a =>
      split at hm
      · next v1 x =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, hgt⟩
        rw [testTrue_iff]
        exact Cell.sqlGt_trans hgt hc'
      · next x v1 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, hgt⟩
        have h1 := ((Pred.eq_spec r x (.lit v1)).mp hc').2
        rw [testTrue_iff, Pred.eval, Expr.eval, h1]
        exact hgt
      · next v1 x =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, hgt⟩
        have h1 := ((Pred.eq_spec r (.lit v1) x).mp hc').2
        rw [testTrue_iff, Pred.eval, Expr.eval, ← h1]
        exact hgt
      · contradiction
    · contradiction

/-- Certified filter-context implication check `p ⊢ q`: whenever `p.implies q = true`,
every row accepted by `p` is also accepted by `q`. Reusable by join/predicate rules. -/
def Pred.implies (p q : Pred) : Bool :=
  if p.isContradiction then true
  else match q with
  | .const true => true
  | .and q1 q2 => p.implies q1 && p.implies q2
  | .or q1 q2 => p.conjuncts.any (·.conjunctImplies q) || p.implies q1 || p.implies q2
  | _ =>
    match p with
    | .or p1 p2 => p1.implies q && p2.implies q
    | _ => p.conjuncts.any (·.conjunctImplies q)

theorem Pred.implies_sound (p q : Pred) (r : Row)
    (hi : p.implies q = true) (hp : test p r = true) :
    test q r = true := by
  unfold implies at hi
  split at hi
  · next hc =>
    rw [isContradiction_sound p r hc] at hp
    contradiction
  · cases q with
    | const b =>
      cases b
      · cases p with
        | or p1 p2 =>
          simp only [Bool.and_eq_true] at hi
          have hor := (Pred.or_spec r p1 p2).mp ((testTrue_iff _ r).mp hp)
          rcases hor with h1 | h2
          · exact implies_sound p1 (.const false) r hi.1 ((testTrue_iff _ r).mpr h1)
          · exact implies_sound p2 (.const false) r hi.2 ((testTrue_iff _ r).mpr h2)
        | _ =>
          rw [← Pred.test_conjuncts] at hp
          simp only [List.any_eq_true] at hi
          obtain ⟨c, hcm, hci⟩ := hi
          exact conjunctImplies_sound c (.const false) r hci (List.all_eq_true.mp hp c hcm)
      · rfl
    | and q1 q2 =>
      simp only [Bool.and_eq_true] at hi
      simp only [test_and, Bool.and_eq_true]
      exact ⟨implies_sound p q1 r hi.1 hp, implies_sound p q2 r hi.2 hp⟩
    | or q1 q2 =>
      simp only [Bool.or_eq_true] at hi
      rcases hi with (hdirect | h1) | h2
      · rw [← Pred.test_conjuncts] at hp
        simp only [List.any_eq_true] at hdirect
        obtain ⟨c, hcm, hci⟩ := hdirect
        exact conjunctImplies_sound c (.or q1 q2) r hci (List.all_eq_true.mp hp c hcm)
      · rw [testTrue_iff, Pred.or_spec]
        exact Or.inl ((testTrue_iff q1 r).mp (implies_sound p q1 r h1 hp))
      · rw [testTrue_iff, Pred.or_spec]
        exact Or.inr ((testTrue_iff q2 r).mp (implies_sound p q2 r h2 hp))
    | _ =>
      cases p with
      | or p1 p2 =>
        simp only [Bool.and_eq_true] at hi
        have hor := (Pred.or_spec r p1 p2).mp ((testTrue_iff _ r).mp hp)
        rcases hor with h1 | h2
        · exact implies_sound p1 _ r hi.1 ((testTrue_iff _ r).mpr h1)
        · exact implies_sound p2 _ r hi.2 ((testTrue_iff _ r).mpr h2)
      | _ =>
        rw [← Pred.test_conjuncts] at hp
        simp only [List.any_eq_true] at hi
        obtain ⟨c, hcm, hci⟩ := hi
        exact conjunctImplies_sound c _ r hci (List.all_eq_true.mp hp c hcm)
termination_by sizeOf p + sizeOf q

end SummonDB
