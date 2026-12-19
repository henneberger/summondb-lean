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
  | scalar a => cases a <;> first | rfl | (simp [isOrderedScalar] at h)
  | array _ | record _ | map _ => rfl

theorem Cell.compare?_none_right (x : Cell) {y : Cell} (h : y.isOrderedScalar = false) :
    x.compare? y = none := by
  cases x with
  | scalar a =>
    cases y with
    | scalar b => cases a <;> cases b <;> first | rfl | (simp [isOrderedScalar] at h)
    | array _ | record _ | map _ => cases a <;> rfl
  | array _ | record _ | map _ => rfl

private theorem ord_self_ne_gt {α : Type} [Ord α] [Std.OrientedOrd α] (x : α) :
    compare x x ≠ .gt := by
  intro h
  have hswap := Std.OrientedOrd.eq_swap (a := x) (b := x)
  rw [h] at hswap
  simp at hswap

private theorem ord_asymm_gt {α : Type} [Ord α] [Std.OrientedOrd α] {x y : α}
    (h : compare x y = .gt) : compare y x ≠ .gt := by
  have hswap : compare y x = .lt := by
    have := Std.OrientedOrd.eq_swap (a := y) (b := x)
    rw [h] at this
    exact this
  rw [hswap]
  decide

private theorem ord_trans_gt {α : Type} [Ord α] [Std.OrientedOrd α] [Std.TransOrd α] {x y z : α}
    (h1 : compare x y = .gt) (h2 : compare y z = .gt) : compare x z = .gt := by
  have hzy : compare z y = .lt := by
    have := Std.OrientedOrd.eq_swap (a := z) (b := y)
    rw [h2] at this; exact this
  have hyx : compare y x = .lt := by
    have := Std.OrientedOrd.eq_swap (a := y) (b := x)
    rw [h1] at this; exact this
  have hzx_le : (compare z x).isLE = true :=
    Std.TransOrd.isLE_trans (b := y) (by rw [hzy]; rfl) (by rw [hyx]; rfl)
  cases hzx : compare z x with
  | gt => simp [hzx] at hzx_le
  | eq =>
    have hxz : compare x z = .eq := by
      have := Std.OrientedOrd.eq_swap (a := x) (b := z)
      rw [hzx] at this; exact this
    have hxy_le : (compare x y).isLE = true :=
      Std.TransOrd.isLE_trans (b := z) (by rw [hxz]; rfl) (by rw [hzy]; rfl)
    simp [h1] at hxy_le
  | lt =>
    have := Std.OrientedOrd.eq_swap (a := x) (b := z)
    rw [hzx] at this
    exact this

private theorem list_lex_self {α : Type} (cmp : α → α → Ordering)
    (hself : ∀ a, cmp a a = .eq) (xs : List α) :
    List.compareLex cmp xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [List.compareLex, hself a, ih]

private theorem list_lex_asymm {α : Type} (cmp : α → α → Ordering)
    (hswap : ∀ a b, cmp a b = (cmp b a).swap) {xs ys : List α}
    (h : List.compareLex cmp xs ys = .gt) : List.compareLex cmp ys xs = .lt := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.compareLex] at h
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [List.compareLex] at h ⊢
      cases hab : cmp a b with
      | lt => rw [hab] at h; contradiction
      | gt =>
        have hba : cmp b a = .lt := by
          have := hswap b a; rw [hab] at this; exact this
        simp [hba]
      | eq =>
        rw [hab] at h
        have hba : cmp b a = .eq := by
          have := hswap b a; rw [hab] at this; exact this
        simp [hba, ih h]

private theorem list_lex_trans {α : Type} (cmp : α → α → Ordering)
    (htrans_gt : ∀ a b c, cmp a b = .gt → cmp b c = .gt → cmp a c = .gt)
    (heq : ∀ a b, cmp a b = .eq → a = b)
    {xs ys zs : List α}
    (h1 : List.compareLex cmp xs ys = .gt) (h2 : List.compareLex cmp ys zs = .gt) :
    List.compareLex cmp xs zs = .gt := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> simp [List.compareLex] at h1
  | cons a xs ih =>
    cases ys with
    | nil => cases zs <;> simp [List.compareLex] at h2
    | cons b ys =>
      cases zs with
      | nil => rfl
      | cons c zs =>
        simp only [List.compareLex] at h1 h2 ⊢
        cases hab : cmp a b with
        | lt => rw [hab] at h1; contradiction
        | eq =>
          rw [hab] at h1
          have hba_eq : a = b := heq a b hab
          subst hba_eq
          cases hbc : cmp a c with
          | lt => rw [hbc] at h2; contradiction
          | gt => simp
          | eq =>
            rw [hbc] at h2
            exact ih h1 h2
        | gt =>
          cases hbc : cmp b c with
          | lt => rw [hbc] at h2; contradiction
          | eq =>
            have hbc_eq : b = c := heq b c hbc
            subst hbc_eq
            simp [hab]
          | gt =>
            simp [htrans_gt a b c hab hbc]

private theorem uint8_cmp_self (a : UInt8) : compare a a = .eq := by
  simp [compare, compareOfLessAndEq]

private theorem uint8_cmp_swap (a b : UInt8) : compare a b = (compare b a).swap := by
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

private theorem uint8_cmp_trans_gt (a b c : UInt8)
    (h1 : compare a b = .gt) (h2 : compare b c = .gt) : compare a c = .gt := by
  simp only [compare, compareOfLessAndEq] at h1 h2 ⊢
  split at h1
  · contradiction
  · split at h1
    · contradiction
    · split at h2
      · contradiction
      · split at h2
        · contradiction
        · next hnot1 hne1 hnot2 hne2 =>
          have hba : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnot1)
            (fun h => hne1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))
          have hcb : c < b := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnot2)
            (fun h => hne2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))
          have hca : c < a := Nat.lt_trans hcb hba
          have hnotac : ¬ (a < c) := Nat.not_lt.mpr (Nat.le_of_lt hca)
          have hneac : a ≠ c := fun h => by subst h; exact Nat.lt_irrefl _ hca
          simp [hnotac, hneac]

private theorem uint8_cmp_eq (a b : UInt8) (h : compare a b = .eq) : a = b := by
  simp only [compare, compareOfLessAndEq] at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

theorem Cell.compare?_self_ne_gt (x : Cell) : x.compare? x ≠ some .gt := by
  cases x with
  | array _ | record _ | map _ => simp [compare?]
  | scalar a =>
    cases a with
    | null => simp [compare?]
    | num q => simp [compare?]
    | bool b => cases b <;> decide
    | text s =>
      intro h
      exact ord_self_ne_gt s (Option.some.inj h)
    | binary bs =>
      simp only [compare?, Option.some.injEq]
      have h : compare bs bs = .eq := list_lex_self compare uint8_cmp_self bs
      rw [h]; decide
    | date d | timestamp d | interval d =>
      simp [compare?, compare, compareOfLessAndEq]

theorem Cell.compare?_asymm_gt {x y : Cell} (h : x.compare? y = some .gt) :
    y.compare? x ≠ some .gt := by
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
          split at h
          · contradiction
          · split at h
            · contradiction
            · next hnot hne =>
              have hba : qb < qa := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
              simp [hba]
        | _ => simp [compare?] at h
      | bool ba =>
        cases b with
        | bool bb => revert h; cases ba <;> cases bb <;> decide
        | _ => simp [compare?] at h
      | text sa =>
        cases b with
        | text sb =>
          intro h'
          exact ord_asymm_gt (Option.some.inj h) (Option.some.inj h')
        | _ => simp [compare?] at h
      | binary bsa =>
        cases b with
        | binary bsb =>
          simp only [compare?, Option.some.injEq] at h ⊢
          have hlt : compare bsb bsa = .lt := list_lex_asymm compare uint8_cmp_swap h
          rw [hlt]; decide
        | _ => simp [compare?] at h
      | date da =>
        cases b with
        | date db =>
          intro h'
          exact ord_asymm_gt (Option.some.inj h) (Option.some.inj h')
        | _ => simp [compare?] at h
      | timestamp ta =>
        cases b with
        | timestamp tb =>
          intro h'
          exact ord_asymm_gt (Option.some.inj h) (Option.some.inj h')
        | _ => simp [compare?] at h
      | interval ia =>
        cases b with
        | interval ib =>
          intro h'
          exact ord_asymm_gt (Option.some.inj h) (Option.some.inj h')
        | _ => simp [compare?] at h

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
        cases a with
        | null => simp [compare?] at h1
        | num qa =>
          cases b with
          | num qb =>
            cases c with
            | num qc =>
              simp only [compare?, Option.some.injEq] at h1 h2 ⊢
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
            | _ => simp [compare?] at h2
          | _ => simp [compare?] at h1
        | bool ba =>
          cases b with
          | bool bb =>
            cases c with
            | bool bc => revert h1 h2; cases ba <;> cases bb <;> cases bc <;> decide
            | _ => simp [compare?] at h2
          | _ => simp [compare?] at h1
        | text sa =>
          cases b with
          | text sb =>
            cases c with
            | text sc =>
              simp only [compare?, Option.some.injEq] at h1 h2 ⊢
              exact ord_trans_gt h1 h2
            | _ => simp [compare?] at h2
          | _ => simp [compare?] at h1
        | binary bsa =>
          cases b with
          | binary bsb =>
            cases c with
            | binary bsc =>
              simp only [compare?, Option.some.injEq] at h1 h2 ⊢
              exact list_lex_trans compare uint8_cmp_trans_gt uint8_cmp_eq h1 h2
            | _ => simp [compare?] at h2
          | _ => simp [compare?] at h1
        | date da =>
          cases b with
          | date db =>
            cases c with
            | date dc =>
              simp only [compare?, Option.some.injEq] at h1 h2 ⊢
              exact ord_trans_gt h1 h2
            | _ => simp [compare?] at h2
          | _ => simp [compare?] at h1
        | timestamp ta =>
          cases b with
          | timestamp tb =>
            cases c with
            | timestamp tc =>
              simp only [compare?, Option.some.injEq] at h1 h2 ⊢
              exact ord_trans_gt h1 h2
            | _ => simp [compare?] at h2
          | _ => simp [compare?] at h1
        | interval ia =>
          cases b with
          | interval ib =>
            cases c with
            | interval ic =>
              simp only [compare?, Option.some.injEq] at h1 h2 ⊢
              exact ord_trans_gt h1 h2
            | _ => simp [compare?] at h2
          | _ => simp [compare?] at h1

theorem Cell.sqlGt_eq_some_true {x y : Cell} :
    x.sqlGt y = some true ↔ x.compare? y = some .gt := by
  simp [sqlGt]

theorem Cell.sqlGt_irrefl (x : Cell) : x.sqlGt x ≠ some true :=
  fun h => compare?_self_ne_gt x (sqlGt_eq_some_true.mp h)

theorem Cell.sqlGt_asymm {x y : Cell} (h : x.sqlGt y = some true) :
    y.sqlGt x ≠ some true :=
  fun h' => compare?_asymm_gt (sqlGt_eq_some_true.mp h) (sqlGt_eq_some_true.mp h')

theorem Cell.sqlGt_trans {x y z : Cell}
    (h1 : x.sqlGt y = some true) (h2 : y.sqlGt z = some true) :
    x.sqlGt z = some true :=
  sqlGt_eq_some_true.mpr (compare?_trans_gt (sqlGt_eq_some_true.mp h1) (sqlGt_eq_some_true.mp h2))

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
def Expr.strictIn : Expr → Expr → Bool
  | .abs x, target => (.abs x == target) || x.strictIn target
  | .add a b, target => (.add a b == target) || a.strictIn target || b.strictIn target
  | .mul a b, target => (.mul a b == target) || a.strictIn target || b.strictIn target
  | e, target => e == target

theorem Expr.strictIn_null (target e : Expr) (r : Row)
    (hs : e.strictIn target = true) (hn : target.eval r = .null) :
    e.eval r = .null := by
  induction e with
  | lit v =>
    simp only [strictIn, beq_iff_eq] at hs
    rw [hs, hn]
  | col i =>
    simp only [strictIn, beq_iff_eq] at hs
    rw [hs, hn]
  | abs a ih =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | ha
    · exact hn
    · simp [eval, ih ha, Cell.absolute, Cell.null, Cell.number?]
  | add a b iha ihb =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with (rfl | ha) | hb
    · exact hn
    · simp [eval, iha ha, Cell.arith, Cell.null, Cell.number?]
    · rw [eval, ihb hb]; exact Cell.arith_none_right _ _ rfl
  | mul a b iha ihb =>
    simp only [strictIn, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with (rfl | ha) | hb
    · exact hn
    · simp [eval, iha ha, Cell.arith, Cell.null, Cell.number?]
    · rw [eval, ihb hb]; exact Cell.arith_none_right _ _ rfl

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
    exact ⟨ba && bb, by cases ba <;> cases bb <;> simp [eval, hba, hbb, Truth.and]⟩
  | or a b iha ihb =>
    simp only [isBoolean, Bool.and_eq_true] at h
    obtain ⟨ba, hba⟩ := iha h.1
    obtain ⟨bb, hbb⟩ := ihb h.2
    exact ⟨ba || bb, by cases ba <;> cases bb <;> simp [eval, hba, hbb, Truth.or]⟩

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
      simp only [ofConjuncts, test_and]
      rw [ih]
      rfl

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

private theorem testTrue_iff (p : Pred) (r : Row) :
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

/-- Certified contradiction check in filter (`Truth.accept`) context.
When `p.isContradiction = true`, `test p r = false` for every row `r`. -/
def Pred.isContradiction : Pred → Bool
  | .const false | .unknown => true
  | .gt a b => a == b
  | .or a b => a.isContradiction && b.isContradiction
  | .and a b =>
    a.isContradiction || b.isContradiction ||
    let cs := (Pred.and a b).conjuncts
    cs.any fun c1 => cs.any fun c2 => c1.pairContradicts c2
  | _ => false

theorem Pred.isContradiction_sound (p : Pred) (r : Row)
    (hc : p.isContradiction = true) : test p r = false := by
  induction p with
  | const b =>
    cases b
    · rfl
    · simp [isContradiction] at hc
  | unknown => rfl
  | isNull _ | notDistinct _ _ | eq _ _ | neg _ =>
    simp [isContradiction] at hc
  | gt a b =>
    have hab : a = b := eq_of_beq hc
    subst hab
    by_contra hne
    exact Cell.sqlGt_irrefl (a.eval r) ((testTrue_iff _ r).mp (Bool.eq_true_of_not_eq_false hne))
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
      (match c with
        | .gt x (.lit v1) => x == a && v1.sqlGt v2 == some true
        | _ => false) ||
      (match c.eqLit? with
        | some (x, v1) => x == a && v1.sqlGt v2 == some true
        | none => false)
  | .gt (.lit v2) a =>
      (match c with
        | .gt (.lit v1) x => x == a && v2.sqlGt v1 == some true
        | _ => false) ||
      (match c.eqLit? with
        | some (x, v1) => x == a && v2.sqlGt v1 == some true
        | none => false)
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
      simp only [Bool.or_eq_true] at hm
      rcases hm with hgt | heql
      · split at hgt
        · next x v1 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hgt
          rcases hgt with ⟨rfl, hcmp⟩
          rw [testTrue_iff]
          exact Cell.sqlGt_trans hc' hcmp
        · contradiction
      · cases hce : c.eqLit? with
        | none => simp [hce] at heql
        | some xv1 =>
          rcases xv1 with ⟨x, v1⟩
          simp only [hce, Bool.and_eq_true, beq_iff_eq] at heql
          rcases heql with ⟨rfl, hcmp⟩
          have hx := Pred.eqLit?_sound hce hc
          rw [testTrue_iff, Pred.eval, Expr.eval, hx]
          exact hcmp
    · next v2 a _ =>
      simp only [Bool.or_eq_true] at hm
      rcases hm with hgt | heql
      · split at hgt
        · next v1 x =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hgt
          rcases hgt with ⟨rfl, hcmp⟩
          rw [testTrue_iff]
          exact Cell.sqlGt_trans hcmp hc'
        · contradiction
      · cases hce : c.eqLit? with
        | none => simp [hce] at heql
        | some xv1 =>
          rcases xv1 with ⟨x, v1⟩
          simp only [hce, Bool.and_eq_true, beq_iff_eq] at heql
          rcases heql with ⟨rfl, hcmp⟩
          have hx := Pred.eqLit?_sound hce hc
          rw [testTrue_iff, Pred.eval, Expr.eval, hx]
          exact hcmp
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
