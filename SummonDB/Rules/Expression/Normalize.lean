import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Rules.Expression.Folding

namespace SummonDB

/-- Whether an expression always evaluates to a numeric scalar or `Cell.null`. -/
def Expr.isNumericOrNull : Expr → Bool
  | .abs _ => true
  | .add _ _ => true
  | .mul _ _ => true
  | .lit v => v == .null || v.number?.isSome
  | .col _ => false

/-- Whether an expression always evaluates to a non-negative numeric scalar or `Cell.null`. -/
def Expr.isNonNegNumOrNull : Expr → Bool
  | .abs _ => true
  | .lit (.scalar (.num q)) => decide (0 ≤ q)
  | .lit (.scalar .null) => true
  | .add a b => a.isNonNegNumOrNull && b.isNonNegNumOrNull
  | .mul a b => a.isNonNegNumOrNull && b.isNonNegNumOrNull
  | _ => false

theorem Cell.arith_none_left (f : ℚ → ℚ → ℚ) {x : Cell} (hx : x.number? = none) (y : Cell) :
    Cell.arith f x y = .null := by
  simp [Cell.arith, hx]

theorem Cell.arith_none_right (f : ℚ → ℚ → ℚ) (x : Cell) {y : Cell} (hy : y.number? = none) :
    Cell.arith f x y = .null := by
  unfold Cell.arith
  cases x.number? <;> simp [hy]

theorem Cell.arith_comm (f : ℚ → ℚ → ℚ) (hcomm : ∀ a b, f a b = f b a) (x y : Cell) :
    Cell.arith f x y = Cell.arith f y x := by
  unfold Cell.arith
  cases x.number? <;> cases y.number? <;> simp [hcomm]

theorem Cell.arith_assoc (f : ℚ → ℚ → ℚ) (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (x y z : Cell) :
    Cell.arith f (Cell.arith f x y) z = Cell.arith f x (Cell.arith f y z) := by
  unfold Cell.arith
  cases hx : x.number? with
  | none => rfl
  | some a =>
    cases hy : y.number? with
    | none => simp [Cell.number?, Cell.null]
    | some b =>
      cases hz : z.number? with
      | none => simp [Cell.number?, Cell.null, Cell.num]
      | some c => simp [Cell.number?, Cell.num, hassoc]

theorem Cell.arith_add_zero_right {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· + ·) x (.num 0) = x := by
  rcases hx with rfl | ⟨q, rfl⟩
  · rfl
  · simp [Cell.arith, Cell.num, Cell.number?]

theorem Cell.arith_add_zero_left {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· + ·) (.num 0) x = x := by
  rw [Cell.arith_comm (· + ·) add_comm]
  exact Cell.arith_add_zero_right hx

theorem Cell.arith_mul_one_right {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· * ·) x (.num 1) = x := by
  rcases hx with rfl | ⟨q, rfl⟩
  · rfl
  · simp [Cell.arith, Cell.num, Cell.number?]

theorem Cell.arith_mul_one_left {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· * ·) (.num 1) x = x := by
  rw [Cell.arith_comm (· * ·) mul_comm]
  exact Cell.arith_mul_one_right hx

theorem Cell.absolute_of_nonneg {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q ∧ 0 ≤ q) :
    x.absolute = x := by
  rcases hx with rfl | ⟨q, rfl, hq⟩
  · rfl
  · simp [Cell.absolute, Cell.num, Cell.number?, not_lt.mpr hq]

theorem Cell.absolute_neg_one_mul (x : Cell) :
    (Cell.arith (· * ·) (.num (-1)) x).absolute = x.absolute := by
  unfold Cell.arith Cell.absolute
  cases hx : x.number? with
  | none => rfl
  | some q =>
    simp only [Cell.num, Cell.number?, neg_one_mul]
    by_cases h : q < 0
    · have h1 : ¬ (-q < 0) := not_lt.mpr (neg_nonneg.mpr h.le)
      simp [h, h1]
    · by_cases h0 : q = 0
      · subst h0; simp
      · have hpos : 0 < q := lt_of_le_of_ne (not_lt.mp h) (Ne.symm h0)
        have hneg : -q < 0 := neg_lt_zero.mpr hpos
        simp [h, hneg]

theorem Cell.mul_absolute_self (x : Cell) :
    Cell.arith (· * ·) x.absolute x.absolute = Cell.arith (· * ·) x x := by
  unfold Cell.arith Cell.absolute
  cases hx : x.number? with
  | none => rfl
  | some q =>
    simp only [Cell.num, Cell.number?]
    split <;> simp

theorem Expr.isNumericOrNull_spec (r : Row) (e : Expr) (h : e.isNumericOrNull = true) :
    e.eval r = .null ∨ ∃ q, e.eval r = .num q := by
  cases e with
  | col _ => simp [isNumericOrNull] at h
  | abs a =>
    simp only [eval, Cell.absolute]
    cases (a.eval r).number? with
    | none => exact Or.inl rfl
    | some q => exact Or.inr ⟨_, rfl⟩
  | add a b =>
    simp only [eval, Cell.arith]
    cases (a.eval r).number? <;> cases (b.eval r).number?
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  | mul a b =>
    simp only [eval, Cell.arith]
    cases (a.eval r).number? <;> cases (b.eval r).number?
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  | lit v =>
    simp only [isNumericOrNull, Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    rcases h with rfl | ⟨q, hq⟩
    · exact Or.inl rfl
    · cases v with
      | scalar a =>
        cases a with
        | num x =>
          simp [Cell.number?] at hq
          exact Or.inr ⟨x, rfl⟩
        | _ => simp [Cell.number?] at hq
      | _ => simp [Cell.number?] at hq

theorem Expr.isNonNegNumOrNull_spec (r : Row) (e : Expr) (h : e.isNonNegNumOrNull = true) :
    e.eval r = .null ∨ ∃ q, e.eval r = .num q ∧ 0 ≤ q := by
  induction e with
  | col _ => simp [isNonNegNumOrNull] at h
  | lit v =>
    cases v with
    | scalar a =>
      cases a with
      | null => exact Or.inl rfl
      | num q =>
        simp only [isNonNegNumOrNull, decide_eq_true_eq] at h
        exact Or.inr ⟨q, rfl, h⟩
      | _ => simp [isNonNegNumOrNull] at h
    | _ => simp [isNonNegNumOrNull] at h
  | abs a _ =>
    simp only [eval, Cell.absolute]
    cases hnum : (a.eval r).number? with
    | none => exact Or.inl rfl
    | some q =>
      dsimp only
      split
      · next hlt => exact Or.inr ⟨-q, rfl, neg_nonneg.mpr hlt.le⟩
      · next hge => exact Or.inr ⟨q, rfl, not_lt.mp hge⟩
  | add a b iha ihb =>
    simp only [isNonNegNumOrNull, Bool.and_eq_true] at h
    rcases iha h.1 with ha | ⟨qa, ha, hqa⟩
    · simp [eval, ha, Cell.arith, Cell.null, Cell.number?]
    · rcases ihb h.2 with hb | ⟨qb, hb, hqb⟩
      · simp [eval, ha, hb, Cell.arith, Cell.null, Cell.num, Cell.number?]
      · exact Or.inr ⟨qa + qb, by simp [eval, ha, hb, Cell.arith, Cell.num, Cell.number?],
          add_nonneg hqa hqb⟩
  | mul a b iha ihb =>
    simp only [isNonNegNumOrNull, Bool.and_eq_true] at h
    rcases iha h.1 with ha | ⟨qa, ha, hqa⟩
    · simp [eval, ha, Cell.arith, Cell.null, Cell.number?]
    · rcases ihb h.2 with hb | ⟨qb, hb, hqb⟩
      · simp [eval, ha, hb, Cell.arith, Cell.null, Cell.num, Cell.number?]
      · exact Or.inr ⟨qa * qb, by simp [eval, ha, hb, Cell.arith, Cell.num, Cell.number?],
          mul_nonneg hqa hqb⟩

/-- Eliminate additive 0 and multiplicative 1 identities only when the operand is
guaranteed numeric-or-null (so non-numeric cells still collapse to NULL). -/
def Expr.elimIdentity : Expr → Expr
  | .add e (.lit (.scalar (.num 0))) => if e.isNumericOrNull then e else .add e (.lit (.num 0))
  | .add (.lit (.scalar (.num 0))) e => if e.isNumericOrNull then e else .add (.lit (.num 0)) e
  | .mul e (.lit (.scalar (.num 1))) => if e.isNumericOrNull then e else .mul e (.lit (.num 1))
  | .mul (.lit (.scalar (.num 1))) e => if e.isNumericOrNull then e else .mul (.lit (.num 1)) e
  | e => e

theorem Expr.elimIdentity_eval (r : Row) (e : Expr) : e.elimIdentity.eval r = e.eval r := by
  unfold elimIdentity
  split
  · next e' =>
    split
    · next h => exact (Cell.arith_add_zero_right (isNumericOrNull_spec r e' h)).symm
    · rfl
  · next e' _ =>
    split
    · next h => exact (Cell.arith_add_zero_left (isNumericOrNull_spec r e' h)).symm
    · rfl
  · next e' =>
    split
    · next h => exact (Cell.arith_mul_one_right (isNumericOrNull_spec r e' h)).symm
    · rfl
  · next e' _ =>
    split
    · next h => exact (Cell.arith_mul_one_left (isNumericOrNull_spec r e' h)).symm
    · rfl
  · rfl

/-- Collapse arithmetic with a non-numeric (including NULL) literal operand to `.lit .null`. -/
def Expr.absorbNonNum : Expr → Expr
  | .add (.lit v) b => if v.number?.isNone then .lit .null else .add (.lit v) b
  | .add a (.lit v) => if v.number?.isNone then .lit .null else .add a (.lit v)
  | .mul (.lit v) b => if v.number?.isNone then .lit .null else .mul (.lit v) b
  | .mul a (.lit v) => if v.number?.isNone then .lit .null else .mul a (.lit v)
  | e => e

theorem Expr.absorbNonNum_eval (r : Row) (e : Expr) : e.absorbNonNum.eval r = e.eval r := by
  unfold absorbNonNum
  split
  · next v b =>
    split
    · next hv =>
      rw [Option.isNone_iff_eq_none] at hv
      simp [eval, Cell.arith_none_left _ hv]
    · rfl
  · next a v =>
    split
    · next hv =>
      rw [Option.isNone_iff_eq_none] at hv
      simp [eval, Cell.arith_none_right _ _ hv]
    · rfl
  · next v b =>
    split
    · next hv =>
      rw [Option.isNone_iff_eq_none] at hv
      simp [eval, Cell.arith_none_left _ hv]
    · rfl
  · next a v =>
    split
    · next hv =>
      rw [Option.isNone_iff_eq_none] at hv
      simp [eval, Cell.arith_none_right _ _ hv]
    · rfl
  · rfl

private def asAdd? : Expr → Option (Expr × Expr)
  | .add a b => some (a, b)
  | _ => none

private def asMul? : Expr → Option (Expr × Expr)
  | .mul a b => some (a, b)
  | _ => none

private def numLit? : Expr → Option ℚ
  | .lit (.scalar (.num q)) => some q
  | _ => none

private theorem numLit?_sound {e : Expr} {q : ℚ} (h : numLit? e = some q) (r : Row) :
    e.eval r = .num q := by
  unfold numLit? at h
  split at h
  · cases h; rfl
  · contradiction

private def reassocLitPair (mk : Expr → Expr → Expr) (f : ℚ → ℚ → ℚ)
    (x y : Expr) (c : ℚ) : Option Expr :=
  match numLit? y, numLit? x with
  | some d, _ => some (mk x (.lit (.num (f d c))))
  | none, some d => some (mk y (.lit (.num (f d c))))
  | none, none => none

private theorem reassocLitPair_eval (mk : Expr → Expr → Expr) (f : ℚ → ℚ → ℚ)
    (hcomm : ∀ a b, f a b = f b a) (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hmk : ∀ r a b, (mk a b).eval r = Cell.arith f (a.eval r) (b.eval r))
    {x y out : Expr} {c : ℚ} (h : reassocLitPair mk f x y c = some out) (r : Row) :
    out.eval r = Cell.arith f (Cell.arith f (x.eval r) (y.eval r)) (.num c) := by
  unfold reassocLitPair at h
  cases hy : numLit? y with
  | some d =>
    simp [hy] at h; subst h
    rw [hmk, numLit?_sound hy r, Cell.arith_assoc f hassoc]; rfl
  | none =>
    cases hx : numLit? x with
    | none => simp [hy, hx] at h
    | some d =>
      simp [hy, hx] at h; subst h
      rw [hmk, numLit?_sound hx r, Cell.arith_comm f hcomm (.num d), Cell.arith_assoc f hassoc]
      rfl

private def reassocBin (mk : Expr → Expr → Expr) (un : Expr → Option (Expr × Expr))
    (f : ℚ → ℚ → ℚ) (e : Expr) : Expr :=
  match un e with
  | some (l, r) =>
    let lhs := match un l, numLit? r with
      | some (x, y), some b => reassocLitPair mk f x y b
      | _, _ => none
    lhs.getD <| match numLit? l, un r with
      | some a, some (x, y) => (reassocLitPair mk f x y a).getD e
      | _, _ => e
  | none => e

private theorem reassocBin_eval (mk : Expr → Expr → Expr) (un : Expr → Option (Expr × Expr))
    (f : ℚ → ℚ → ℚ)
    (hcomm : ∀ a b, f a b = f b a)
    (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hmk : ∀ r a b, (mk a b).eval r = Cell.arith f (a.eval r) (b.eval r))
    (hun : ∀ {e a b}, un e = some (a, b) → ∀ r, e.eval r = Cell.arith f (a.eval r) (b.eval r))
    (r : Row) (e : Expr) :
    (reassocBin mk un f e).eval r = e.eval r := by
  unfold reassocBin
  cases he : un e with
  | none => rfl
  | some lr =>
    rcases lr with ⟨l, rr⟩
    have hev := hun he r
    dsimp only
    cases hleft : (match un l, numLit? rr with
        | some (x, y), some b => reassocLitPair mk f x y b
        | _, _ => none) with
    | some out =>
      dsimp only [Option.getD_some]
      cases hl : un l with
      | none => simp [hl] at hleft
      | some xy =>
        cases hr : numLit? rr with
        | none => simp [hl, hr] at hleft
        | some b =>
          rcases xy with ⟨x, y⟩; simp only [hl, hr] at hleft
          rw [reassocLitPair_eval mk f hcomm hassoc hmk hleft r, hev, hun hl r, numLit?_sound hr r]
    | none =>
      dsimp only [Option.getD_none]
      cases hl : numLit? l with
      | none => rfl
      | some a =>
        cases hr : un rr with
        | none => rfl
        | some xy =>
          rcases xy with ⟨x, y⟩; dsimp only
          cases hout : reassocLitPair mk f x y a with
          | none => rfl
          | some out =>
            rw [Option.getD_some, reassocLitPair_eval mk f hcomm hassoc hmk hout r,
                hev, hun hr r, numLit?_sound hl r, Cell.arith_comm f hcomm (.num a)]

/-- Constant reassociation for nested addition with numeric literals. -/
def Expr.reassocAdd : Expr → Expr :=
  reassocBin .add asAdd? (· + ·)

theorem Expr.reassocAdd_eval (r : Row) (e : Expr) : e.reassocAdd.eval r = e.eval r :=
  reassocBin_eval .add asAdd? (· + ·) add_comm add_assoc
    (fun _ _ _ => rfl)
    (by intro e a b h r; cases e <;> simp [asAdd?] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    r e

/-- Constant reassociation for nested multiplication with numeric literals. -/
def Expr.reassocMul : Expr → Expr :=
  reassocBin .mul asMul? (· * ·)

theorem Expr.reassocMul_eval (r : Row) (e : Expr) : e.reassocMul.eval r = e.eval r :=
  reassocBin_eval .mul asMul? (· * ·) mul_comm mul_assoc
    (fun _ _ _ => rfl)
    (by intro e a b h r; cases e <;> simp [asMul?] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    r e

/-- Algebraic `abs` simplifications (sign elimination, non-negative idempotence, self-product). -/
def Expr.reduceAbs : Expr → Expr
  | .abs (.mul (.lit (.scalar (.num q))) x) =>
      if q == -1 then .abs x else .abs (.mul (.lit (.num q)) x)
  | .abs (.mul x (.lit (.scalar (.num q)))) =>
      if q == -1 then .abs x else .abs (.mul x (.lit (.num q)))
  | .abs x => if x.isNonNegNumOrNull then x else .abs x
  | .mul (.abs x) (.abs y) => if x == y then .mul x x else .mul (.abs x) (.abs y)
  | x => x

theorem Expr.reduceAbs_eval (r : Row) (e : Expr) : e.reduceAbs.eval r = e.eval r := by
  unfold reduceAbs
  split
  · next q x =>
    split
    · next hq =>
      have hq' : q = -1 := eq_of_beq hq
      subst hq'
      simpa [eval] using (Cell.absolute_neg_one_mul (x.eval r)).symm
    · rfl
  · next x q _ =>
    split
    · next hq =>
      have hq' : q = -1 := eq_of_beq hq
      subst hq'
      simp only [eval]
      rw [Cell.arith_comm (· * ·) mul_comm (x.eval r) (.scalar (.num (-1)))]
      exact (Cell.absolute_neg_one_mul (x.eval r)).symm
    · rfl
  · next x _ _ =>
    split
    · next hx =>
      symm
      exact Cell.absolute_of_nonneg (isNonNegNumOrNull_spec r x hx)
    · rfl
  · next x y =>
    split
    · next hxy =>
      have heq : x = y := eq_of_beq hxy
      subst heq
      simpa [eval] using (Cell.mul_absolute_self (x.eval r)).symm
    · rfl
  · rfl

/-- Additional NULL-safe and type-safe algebraic expression rewrites beyond `Expr.reduce`. -/
def Expr.normalizeStep (e : Expr) : Expr :=
  e.absorbNonNum.reassocAdd.reassocMul.reduceAbs.elimIdentity

theorem Expr.normalizeStep_eval (r : Row) (e : Expr) : e.normalizeStep.eval r = e.eval r := by
  simp [normalizeStep, elimIdentity_eval, reduceAbs_eval, reassocMul_eval, reassocAdd_eval,
    absorbNonNum_eval]

/-- Combined single-step expression reduction reusing `Expr.reduce` and `Expr.normalizeStep`. -/
def Expr.reduceExtended (e : Expr) : Expr :=
  (e.reduce.normalizeStep).reduce

theorem Expr.reduceExtended_eval (r : Row) (e : Expr) :
    e.reduceExtended.eval r = e.eval r := by
  simp [reduceExtended, Expr.reduce_eval, Expr.normalizeStep_eval]

end SummonDB
