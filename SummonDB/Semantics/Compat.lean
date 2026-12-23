import Batteries.Data.Rat.Basic
import Batteries.Data.Rat.Lemmas
import Batteries.Data.List.Basic
import Batteries.Data.List.Lemmas
import Batteries.Data.List.Pairwise
import Batteries.Data.List.Perm
import Batteries.Data.List.Count
import Batteries.Tactic.Basic

/-!
# Lightweight Batteries-Only Compatibility Layer

Provides `Min`/`Max` instances for `Rat` (definitionally equal to Mathlib's) and rational order
lemmas in `SummonDB.RatCompat` using only `Batteries`, avoiding Mathlib's ~900 MB import overhead
in modules that do not require Mathlib's algebraic hierarchy.
-/

instance : Min Rat := minOfLe
instance : Max Rat := maxOfLe

namespace SummonDB

namespace RatCompat

theorem lt_iff {a b : Rat} : a < b ↔ a.num * b.den < b.num * a.den := by
  change a.blt b = true ↔ _
  have ha : (0 : Int) < a.den := Int.ofNat_pos.mpr a.den_pos
  have hb : (0 : Int) < b.den := Int.ofNat_pos.mpr b.den_pos
  unfold Rat.blt
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos h.1 hb
    have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg h.2 (Int.le_of_lt ha)
    exact ⟨fun _ => Int.lt_of_lt_of_le h1 h2, fun _ => rfl⟩
  · split
    · next h0 =>
      simp only [h0, Int.zero_mul, decide_eq_true_eq]
      exact ⟨fun h => Int.mul_pos h ha, fun h => by
        by_contra hle
        have hle' : b.num ≤ 0 := Int.not_lt.mp hle
        have := Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt ha)
        omega⟩
    · split
      · next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have h1 : 0 < a.num * b.den := Int.mul_pos h.1 hb
        have h2 : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h.2 (Int.le_of_lt ha)
        exact ⟨(fun hc => nomatch hc), (fun hlt => by omega)⟩
      · simp only [decide_eq_true_eq]

theorem le_iff {a b : Rat} : a ≤ b ↔ a.num * b.den ≤ b.num * a.den := by
  change b.blt a = false ↔ _
  have h : b.blt a = true ↔ b.num * a.den < a.num * b.den := lt_iff
  constructor
  · intro hf
    by_contra hlt
    have hlt' : b.num * a.den < a.num * b.den := Int.not_le.mp hlt
    have ht := h.mpr hlt'
    rw [hf] at ht; cases ht
  · intro hle
    cases hb : b.blt a with
    | false => rfl
    | true =>
      have := h.mp hb
      omega

theorem eq_iff_mul_eq {a b : Rat} : a = b ↔ a.num * b.den = b.num * a.den := by
  have h := Rat.normalize_eq_iff a.den_nz b.den_nz (n₁ := a.num) (n₂ := b.num)
  rw [Rat.normalize_self, Rat.normalize_self] at h
  exact h

theorem lt_trichotomy (a b : Rat) : a < b ∨ a = b ∨ b < a := by
  rw [lt_iff, lt_iff, eq_iff_mul_eq]
  omega

theorem lt_irrefl (a : Rat) : ¬ a < a := by
  rw [lt_iff]; omega

theorem le_refl (a : Rat) : a ≤ a := by
  rw [le_iff]; exact Int.le_refl _

theorem le_of_lt {a b : Rat} (h : a < b) : a ≤ b := by
  rw [lt_iff] at h; rw [le_iff]; omega

theorem lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  rw [lt_iff] at hab hbc ⊢
  have ha : (0 : Int) < a.den := Int.ofNat_pos.mpr a.den_pos
  have hb : (0 : Int) < b.den := Int.ofNat_pos.mpr b.den_pos
  have hc : (0 : Int) < c.den := Int.ofNat_pos.mpr c.den_pos
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    have eq1 : a.num * b.den * c.den = a.num * c.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    have eq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    have eq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem le_trans {a b c : Rat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rw [le_iff] at hab hbc ⊢
  have ha : (0 : Int) < a.den := Int.ofNat_pos.mpr a.den_pos
  have hb : (0 : Int) < b.den := Int.ofNat_pos.mpr b.den_pos
  have hc : (0 : Int) < c.den := Int.ofNat_pos.mpr c.den_pos
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have eq1 : a.num * b.den * c.den = a.num * c.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    have eq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    have eq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
    omega
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_asymm {a b : Rat} (h : a < b) : ¬ b < a := by
  rw [lt_iff] at h ⊢; omega

theorem le_antisymm {a b : Rat} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  rw [le_iff] at hab hba; rw [eq_iff_mul_eq]; omega

theorem ne_of_lt {a b : Rat} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact lt_irrefl a h

theorem ne_of_gt {a b : Rat} (h : a < b) : b ≠ a := (ne_of_lt h).symm

end RatCompat

namespace ListCompat

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

end ListCompat
end SummonDB
