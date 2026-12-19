import SummonDB.Metadata.Cardinality.Lemmas

namespace SummonDB
open CardinalityLemmas
/-! ## Option Arithmetic Lemmas -/

theorem optAdd_sound {a b : Option Nat} {x y u : Nat}
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optAdd a b = some u) : x + y ≤ u := by
  cases a <;> cases b <;> simp [CardBound.optAdd] at hu
  subst hu
  exact Nat.add_le_add (hx _ rfl) (hy _ rfl)

theorem optMul_sound {a b : Option Nat} {x y u : Nat}
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optMul a b = some u) : x * y ≤ u := by
  cases a with
  | none =>
    cases b with
    | none => simp [CardBound.optMul] at hu
    | some ub =>
      cases ub with
      | zero =>
        simp [CardBound.optMul] at hu
        subst hu
        have : y = 0 := Nat.le_zero.mp (hy 0 rfl)
        simp [this]
      | succ _ => simp [CardBound.optMul] at hu
  | some ua =>
    cases ua with
    | zero =>
      simp [CardBound.optMul] at hu
      subst hu
      have : x = 0 := Nat.le_zero.mp (hx 0 rfl)
      simp [this]
    | succ ua' =>
      cases b with
      | none => simp [CardBound.optMul] at hu
      | some ub =>
        cases ub with
        | zero =>
          simp [CardBound.optMul] at hu
          subst hu
          have : y = 0 := Nat.le_zero.mp (hy 0 rfl)
          simp [this]
        | succ ub' =>
          simp [CardBound.optMul] at hu
          subst hu
          exact Nat.mul_le_mul (hx _ rfl) (hy _ rfl)

theorem optMin_sound {a b : Option Nat} {x y z u : Nat}
    (hzx : z ≤ x) (hzy : z ≤ y)
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optMin a b = some u) : z ≤ u := by
  cases a <;> cases b <;> simp [CardBound.optMin] at hu
  · subst hu; exact Nat.le_trans hzy (hy _ rfl)
  · subst hu; exact Nat.le_trans hzx (hx _ rfl)
  · subst hu; exact Nat.le_min.mpr ⟨Nat.le_trans hzx (hx _ rfl), Nat.le_trans hzy (hy _ rfl)⟩

theorem optMax_sound {a b : Option Nat} {x y u : Nat}
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optMax a b = some u) : max x y ≤ u := by
  cases a <;> cases b <;> simp [CardBound.optMax] at hu
  subst hu
  exact Nat.max_le.mpr ⟨Nat.le_trans (hx _ rfl) (Nat.le_max_left _ _),
                        Nat.le_trans (hy _ rfl) (Nat.le_max_right _ _)⟩

/-! ## RepeatUnion Upper-Bound Recurrence -/

/-- Exact worst-case upper bound recurrence for `iterateRows` over `n` rounds. -/
def repeatUpper (acc delta r : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 =>
    if delta == 0 then acc
    else
      let next := delta * r
      repeatUpper (acc + next) next r n

theorem le_repeatUpper (acc delta r : Nat) :
    ∀ n, acc ≤ repeatUpper acc delta r n
  | 0 => Nat.le_refl _
  | n + 1 => by
    simp only [repeatUpper]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right acc _) (le_repeatUpper _ _ _ n)

theorem repeatUpper_mono {r : Nat} :
    ∀ (n acc₁ acc₂ delta₁ delta₂ : Nat),
      acc₁ ≤ acc₂ → delta₁ ≤ delta₂ →
      repeatUpper acc₁ delta₁ r n ≤ repeatUpper acc₂ delta₂ r n
  | 0, _, _, _, _, hacc, _ => hacc
  | n + 1, acc₁, acc₂, delta₁, delta₂, hacc, hdelta => by
    simp only [repeatUpper]
    cases hd1 : (delta₁ == 0)
    · have hd2 : (delta₂ == 0) = false := by
        cases hd2' : (delta₂ == 0)
        · rfl
        · have : delta₂ = 0 := by simpa using hd2'
          have : delta₁ = 0 := by omega
          simp [this] at hd1
      simp only [hd2, Bool.false_eq_true, ↓reduceIte]
      have hmul : delta₁ * r ≤ delta₂ * r := Nat.mul_le_mul_right r hdelta
      exact repeatUpper_mono n _ _ _ _ (Nat.add_le_add hacc hmul) hmul
    · simp only [↓reduceIte]
      cases hd2 : (delta₂ == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans hacc (Nat.le_trans (Nat.le_add_right acc₂ _) (le_repeatUpper _ _ _ n))
      · simpa using hacc

theorem repeatUpper_zero_r (acc delta : Nat) :
    ∀ n, repeatUpper acc delta 0 n = acc
  | 0 => rfl
  | n + 1 => by
    simp only [repeatUpper, Nat.mul_zero, Nat.add_zero]
    split
    · rfl
    · cases n <;> simp [repeatUpper]

theorem le_length_iterateRows_go (all : Bool) (advance : Table → Table) :
    ∀ (n : Nat) (acc delta : Table), acc.length ≤ (iterateRows.go all advance acc delta n).length
  | 0, acc, _ => Nat.le_refl _
  | n + 1, acc, delta => by
    simp only [iterateRows.go]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (by simp) (le_length_iterateRows_go all advance n (acc ++ _) _)

theorem length_iterateRows_go_le (all : Bool) (advance : Table → Table) (r : Nat)
    (hadv : ∀ d, (advance d).length ≤ d.length * r) :
    ∀ (n : Nat) (acc delta : Table),
      (iterateRows.go all advance acc delta n).length ≤
        repeatUpper acc.length delta.length r n
  | 0, _, _ => Nat.le_refl _
  | n + 1, acc, delta => by
    simp only [iterateRows.go, repeatUpper]
    cases hd : delta.isEmpty
    · have hlen0 : (delta.length == 0) = false := by
        cases delta with
        | nil => simp at hd
        | cons _ _ => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hlen0]
      let next := advance delta
      let fresh := if all then next else next.eraseDups.filter (!acc.contains ·)
      have hfresh : fresh.length ≤ delta.length * r := by
        have h1 : fresh.length ≤ next.length := by
          cases all
          · exact Nat.le_trans (List.length_filter_le _ _) (length_eraseDups_le _)
          · exact Nat.le_refl _
        exact Nat.le_trans h1 (hadv delta)
      have ih := length_iterateRows_go_le all advance r hadv n (acc ++ fresh) fresh
      rw [List.length_append] at ih
      have hmono := repeatUpper_mono (r := r) n (acc.length + fresh.length)
        (acc.length + delta.length * r) fresh.length (delta.length * r)
        (Nat.add_le_add_left hfresh _) hfresh
      exact Nat.le_trans ih hmono
    · have hlen0 : (delta.length == 0) = true := by
        cases delta with
        | nil => rfl
        | cons _ _ => simp at hd
      simp [hlen0]

end SummonDB
