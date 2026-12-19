import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Semantics.Predicates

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

end SummonDB
