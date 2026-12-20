import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Rules.Expression.Folding

namespace SummonDB

/-- Whether an expression always evaluates to a numeric scalar or `Cell.null`. -/
def Expr.isNumericOrNull : Expr → Bool
  | .abs _ => true
  | .add _ _ => true
  | .mul _ _ => true
  | .lit v => v == .null || v.number?.isSome
  | .col _ | .call .. => false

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
  simp only [Cell.arith, hx]

theorem Cell.arith_none_right (f : ℚ → ℚ → ℚ) (x : Cell) {y : Cell} (hy : y.number? = none) :
    Cell.arith f x y = .null := by
  unfold Cell.arith
  cases x.number? with
  | none => rfl
  | some _ => simp only [hy]

theorem Cell.arith_comm (f : ℚ → ℚ → ℚ) (hcomm : ∀ a b, f a b = f b a) (x y : Cell) :
    Cell.arith f x y = Cell.arith f y x := by
  unfold Cell.arith
  cases x.number? <;> cases y.number?
  · rfl
  · rfl
  · rfl
  · simp only [hcomm]

theorem Cell.arith_assoc (f : ℚ → ℚ → ℚ) (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (x y z : Cell) :
    Cell.arith f (Cell.arith f x y) z = Cell.arith f x (Cell.arith f y z) := by
  unfold Cell.arith
  cases hx : x.number? with
  | none => rfl
  | some a =>
    cases hy : y.number? with
    | none => simp only [Cell.number?, Cell.null]
    | some b =>
      cases hz : z.number? with
      | none => simp only [Cell.number?, Cell.null, Cell.num]
      | some c => simp only [Cell.number?, Cell.num, hassoc]

theorem Cell.arith_add_zero_right {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· + ·) x (.num 0) = x := by
  rcases hx with rfl | ⟨q, rfl⟩
  · rfl
  · simp only [Cell.arith, Cell.num, Cell.number?, add_zero]

theorem Cell.arith_add_zero_left {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· + ·) (.num 0) x = x := by
  rw [Cell.arith_comm (· + ·) add_comm]
  exact Cell.arith_add_zero_right hx

theorem Cell.arith_mul_one_right {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· * ·) x (.num 1) = x := by
  rcases hx with rfl | ⟨q, rfl⟩
  · rfl
  · simp only [Cell.arith, Cell.num, Cell.number?, mul_one]

theorem Cell.arith_mul_one_left {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q) :
    Cell.arith (· * ·) (.num 1) x = x := by
  rw [Cell.arith_comm (· * ·) mul_comm]
  exact Cell.arith_mul_one_right hx

theorem Cell.absolute_of_nonneg {x : Cell} (hx : x = .null ∨ ∃ q, x = .num q ∧ 0 ≤ q) :
    x.absolute = x := by
  rcases hx with rfl | ⟨q, rfl, hq⟩
  · rfl
  · simp only [Cell.absolute, Cell.num, Cell.number?, not_lt.mpr hq, ↓reduceIte]

theorem Cell.absolute_neg_one_mul (x : Cell) :
    (Cell.arith (· * ·) (.num (-1)) x).absolute = x.absolute := by
  unfold Cell.arith Cell.absolute
  cases hx : x.number? with
  | none => rfl
  | some q =>
    simp only [Cell.num, Cell.number?, neg_one_mul]
    by_cases h : q < 0
    · rw [if_pos h, if_neg (not_lt.mpr (neg_nonneg.mpr h.le))]
    · by_cases h0 : q = 0
      · subst h0; simp only [neg_zero, lt_self_iff_false, ↓reduceIte]
      · have hpos : 0 < q := lt_of_le_of_ne (not_lt.mp h) (Ne.symm h0)
        rw [if_neg h, if_pos (neg_lt_zero.mpr hpos), neg_neg]

theorem Cell.mul_absolute_self (x : Cell) :
    Cell.arith (· * ·) x.absolute x.absolute = Cell.arith (· * ·) x x := by
  unfold Cell.arith Cell.absolute
  cases hx : x.number? with
  | none => rfl
  | some q =>
    simp only [Cell.num, Cell.number?]
    by_cases h : q < 0
    · rw [if_pos h]; simp only [Cell.num, Cell.number?, neg_mul_neg]
    · rw [if_neg h]

theorem Expr.isNumericOrNull_spec (r : Row) (e : Expr) (h : e.isNumericOrNull = true) :
    e.eval r = .null ∨ ∃ q, e.eval r = .num q := by
  cases e with
  | col _ | call _ _ _ => cases h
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
        | num x => exact Or.inr ⟨x, rfl⟩
        | _ => cases hq
      | _ => cases hq

theorem Expr.isNonNegNumOrNull_spec (r : Row) (e : Expr) (h : e.isNonNegNumOrNull = true) :
    e.eval r = .null ∨ ∃ q, e.eval r = .num q ∧ 0 ≤ q := by
  induction e with
  | col _ | call _ _ _ _ _ => cases h
  | lit v =>
    cases v with
    | scalar a =>
      cases a with
      | null => exact Or.inl rfl
      | num q =>
        simp only [isNonNegNumOrNull, decide_eq_true_eq] at h
        exact Or.inr ⟨q, rfl, h⟩
      | _ => cases h
    | _ => cases h
  | abs a _ =>
    simp only [eval, Cell.absolute]
    cases hnum : (a.eval r).number? with
    | none => exact Or.inl rfl
    | some q =>
      dsimp only
      by_cases hlt : q < 0
      · rw [if_pos hlt]; exact Or.inr ⟨-q, rfl, neg_nonneg.mpr hlt.le⟩
      · rw [if_neg hlt]; exact Or.inr ⟨q, rfl, not_lt.mp hlt⟩
  | add a b iha ihb =>
    simp only [isNonNegNumOrNull, Bool.and_eq_true] at h
    rcases iha h.1 with ha | ⟨qa, ha, hqa⟩
    · exact Or.inl (by simp only [eval, ha, Cell.arith, Cell.null, Cell.number?])
    · rcases ihb h.2 with hb | ⟨qb, hb, hqb⟩
      · exact Or.inl (by simp only [eval, ha, hb, Cell.arith, Cell.null, Cell.num, Cell.number?])
      · exact Or.inr ⟨qa + qb,
          by simp only [eval, ha, hb, Cell.arith, Cell.num, Cell.number?],
          add_nonneg hqa hqb⟩
  | mul a b iha ihb =>
    simp only [isNonNegNumOrNull, Bool.and_eq_true] at h
    rcases iha h.1 with ha | ⟨qa, ha, hqa⟩
    · exact Or.inl (by simp only [eval, ha, Cell.arith, Cell.null, Cell.number?])
    · rcases ihb h.2 with hb | ⟨qb, hb, hqb⟩
      · exact Or.inl (by simp only [eval, ha, hb, Cell.arith, Cell.null, Cell.num, Cell.number?])
      · exact Or.inr ⟨qa * qb,
          by simp only [eval, ha, hb, Cell.arith, Cell.num, Cell.number?],
          mul_nonneg hqa hqb⟩

private def numLit? : Expr → Option ℚ
  | .lit (.scalar (.num q)) => some q
  | _ => none

private theorem numLit?_sound {e : Expr} {q : ℚ} (h : numLit? e = some q) (r : Row) :
    e.eval r = .num q := by
  cases e with
  | lit v =>
    cases v with
    | scalar s =>
      cases s with
      | num x => cases h; rfl
      | _ => cases h
    | _ => cases h
  | _ => cases h

private def isLitNum (k : ℚ) (e : Expr) : Bool :=
  match numLit? e with
  | some q => decide (q = k)
  | none => false

private theorem isLitNum_sound {k : ℚ} {e : Expr} (h : isLitNum k e = true) (r : Row) :
    e.eval r = .num k := by
  unfold isLitNum at h
  cases hq : numLit? e with
  | none => simp only [hq] at h; cases h
  | some q =>
    simp only [hq, decide_eq_true_eq] at h
    subst h
    exact numLit?_sound hq r

private def elimBinId (mk : Expr → Expr → Expr) (k : ℚ) (a b : Expr) : Expr :=
  if isLitNum k b then
    if a.isNumericOrNull then a else mk a (.lit (.num k))
  else if isLitNum k a then
    if b.isNumericOrNull then b else mk (.lit (.num k)) b
  else
    mk a b

private theorem elimBinId_eval (mk : Expr → Expr → Expr) (f : ℚ → ℚ → ℚ) (k : ℚ)
    (hmk : ∀ r a b, (mk a b).eval r = Cell.arith f (a.eval r) (b.eval r))
    (hidR : ∀ {x}, x = .null ∨ (∃ q, x = .num q) → Cell.arith f x (.num k) = x)
    (hidL : ∀ {x}, x = .null ∨ (∃ q, x = .num q) → Cell.arith f (.num k) x = x)
    (r : Row) (a b : Expr) :
    (elimBinId mk k a b).eval r = Cell.arith f (a.eval r) (b.eval r) := by
  unfold elimBinId
  by_cases hb : isLitNum k b = true
  · rw [if_pos hb]
    by_cases ha : a.isNumericOrNull = true
    · rw [if_pos ha, isLitNum_sound hb r, hidR (Expr.isNumericOrNull_spec r a ha)]
    · rw [if_neg ha, hmk, isLitNum_sound hb r]; rfl
  · rw [if_neg hb]
    by_cases ha : isLitNum k a = true
    · rw [if_pos ha]
      by_cases hb' : b.isNumericOrNull = true
      · rw [if_pos hb', isLitNum_sound ha r, hidL (Expr.isNumericOrNull_spec r b hb')]
      · rw [if_neg hb', hmk, isLitNum_sound ha r]; rfl
    · rw [if_neg ha, hmk]

/-- Eliminate additive 0 and multiplicative 1 identities only when the operand is
guaranteed numeric-or-null (so non-numeric cells still collapse to NULL). -/
def Expr.elimIdentity : Expr → Expr
  | .add a b => elimBinId .add 0 a b
  | .mul a b => elimBinId .mul 1 a b
  | e => e

theorem Expr.elimIdentity_eval (r : Row) (e : Expr) : e.elimIdentity.eval r = e.eval r := by
  cases e with
  | add a b =>
    exact elimBinId_eval .add (· + ·) 0 (fun _ _ _ => rfl)
      Cell.arith_add_zero_right Cell.arith_add_zero_left r a b
  | mul a b =>
    exact elimBinId_eval .mul (· * ·) 1 (fun _ _ _ => rfl)
      Cell.arith_mul_one_right Cell.arith_mul_one_left r a b
  | _ => rfl

private def absorbBin (mk : Expr → Expr → Expr) (a b : Expr) : Expr :=
  match a with
  | .lit v => if v.number?.isNone then .lit .null else mk (.lit v) b
  | _ =>
    match b with
    | .lit v => if v.number?.isNone then .lit .null else mk a (.lit v)
    | _ => mk a b

private theorem absorbBin_eval (mk : Expr → Expr → Expr) (f : ℚ → ℚ → ℚ)
    (hmk : ∀ r a b, (mk a b).eval r = Cell.arith f (a.eval r) (b.eval r))
    (r : Row) (a b : Expr) :
    (absorbBin mk a b).eval r = Cell.arith f (a.eval r) (b.eval r) := by
  unfold absorbBin
  cases a with
  | lit v =>
    dsimp only
    by_cases hv : v.number?.isNone = true
    · rw [if_pos hv]
      exact (Cell.arith_none_left f (Option.isNone_iff_eq_none.mp hv) _).symm
    · rw [if_neg hv, hmk]
  | _ =>
    dsimp only
    cases b with
    | lit v =>
      dsimp only
      by_cases hv : v.number?.isNone = true
      · rw [if_pos hv]
        exact (Cell.arith_none_right f _ (Option.isNone_iff_eq_none.mp hv)).symm
      · rw [if_neg hv, hmk]
    | _ => exact hmk r _ _

/-- Collapse arithmetic with a non-numeric (including NULL) literal operand to `.lit .null`. -/
def Expr.absorbNonNum : Expr → Expr
  | .add a b => absorbBin .add a b
  | .mul a b => absorbBin .mul a b
  | e => e

theorem Expr.absorbNonNum_eval (r : Row) (e : Expr) : e.absorbNonNum.eval r = e.eval r := by
  cases e with
  | add a b => exact absorbBin_eval .add (· + ·) (fun _ _ _ => rfl) r a b
  | mul a b => exact absorbBin_eval .mul (· * ·) (fun _ _ _ => rfl) r a b
  | _ => rfl

private def asAdd? : Expr → Option (Expr × Expr)
  | .add a b => some (a, b)
  | _ => none

private def asMul? : Expr → Option (Expr × Expr)
  | .mul a b => some (a, b)
  | _ => none

private def reassocInner (mk : Expr → Expr → Expr) (combine : ℚ → ℚ) (x y : Expr) : Option Expr :=
  match numLit? y with
  | some d => some (mk x (.lit (.num (combine d))))
  | none =>
    match numLit? x with
    | some d => some (mk y (.lit (.num (combine d))))
    | none => none

private theorem reassocInner_eval (mk : Expr → Expr → Expr) (f : ℚ → ℚ → ℚ)
    (combine : ℚ → ℚ) (c : ℚ)
    (hcomm : ∀ a b, f a b = f b a)
    (hassoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hmk : ∀ r a b, (mk a b).eval r = Cell.arith f (a.eval r) (b.eval r))
    (hcomb : ∀ d, combine d = f d c)
    {x y out : Expr} (h : reassocInner mk combine x y = some out) (r : Row) :
    out.eval r = Cell.arith f (Cell.arith f (x.eval r) (y.eval r)) (.num c) := by
  unfold reassocInner at h
  cases hy : numLit? y with
  | some d =>
    simp only [hy, Option.some.injEq] at h; subst h
    rw [hmk, numLit?_sound hy r, hcomb d, Cell.arith_assoc f hassoc]; rfl
  | none =>
    cases hx : numLit? x with
    | none => simp only [hy, hx, reduceCtorEq] at h
    | some d =>
      simp only [hy, hx, Option.some.injEq] at h; subst h
      rw [hmk, numLit?_sound hx r, hcomb d, Cell.arith_comm f hcomm (.num d),
          Cell.arith_assoc f hassoc]; rfl

private def reassocBin (mk : Expr → Expr → Expr) (un : Expr → Option (Expr × Expr))
    (f : ℚ → ℚ → ℚ) (e : Expr) : Expr :=
  match un e with
  | none => e
  | some (l, r) =>
    match un l with
    | some (x, y) =>
      match numLit? r with
      | some b => (reassocInner mk (f · b) x y).getD e
      | none => e
    | none =>
      match numLit? l with
      | some a =>
        match un r with
        | some (x, y) => (reassocInner mk (f a ·) x y).getD e
        | none => e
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
    cases hl : un l with
    | some xy =>
      rcases xy with ⟨x, y⟩; dsimp only
      cases hr : numLit? rr with
      | none => rfl
      | some b =>
        dsimp only
        cases hout : reassocInner mk (f · b) x y with
        | none => rfl
        | some out =>
          rw [Option.getD_some,
              reassocInner_eval mk f (f · b) b hcomm hassoc hmk (fun _ => rfl) hout r,
              hev, hun hl r, numLit?_sound hr r]
    | none =>
      dsimp only
      cases hl' : numLit? l with
      | none => rfl
      | some a =>
        dsimp only
        cases hr' : un rr with
        | none => rfl
        | some xy =>
          rcases xy with ⟨x, y⟩; dsimp only
          cases hout : reassocInner mk (f a ·) x y with
          | none => rfl
          | some out =>
            rw [Option.getD_some,
                reassocInner_eval mk f (f a ·) a hcomm hassoc hmk (fun d => hcomm a d) hout r,
                hev, hun hr' r, numLit?_sound hl' r, Cell.arith_comm f hcomm (.num a)]

/-- Constant reassociation for nested addition with numeric literals. -/
def Expr.reassocAdd : Expr → Expr :=
  reassocBin .add asAdd? (· + ·)

theorem Expr.reassocAdd_eval (r : Row) (e : Expr) : e.reassocAdd.eval r = e.eval r :=
  reassocBin_eval .add asAdd? (· + ·) add_comm add_assoc
    (fun _ _ _ => rfl)
    (by intro e a b h r; cases e with
        | add _ _ => cases h; rfl
        | _ => cases h)
    r e

/-- Constant reassociation for nested multiplication with numeric literals. -/
def Expr.reassocMul : Expr → Expr :=
  reassocBin .mul asMul? (· * ·)

theorem Expr.reassocMul_eval (r : Row) (e : Expr) : e.reassocMul.eval r = e.eval r :=
  reassocBin_eval .mul asMul? (· * ·) mul_comm mul_assoc
    (fun _ _ _ => rfl)
    (by intro e a b h r; cases e with
        | mul _ _ => cases h; rfl
        | _ => cases h)
    r e

private def absIfNonNeg (x : Expr) : Expr :=
  if x.isNonNegNumOrNull then x else .abs x

private theorem absIfNonNeg_eval (r : Row) (x : Expr) :
    (absIfNonNeg x).eval r = (x.eval r).absolute := by
  unfold absIfNonNeg
  by_cases hnn : x.isNonNegNumOrNull = true
  · rw [if_pos hnn]
    exact (Cell.absolute_of_nonneg (Expr.isNonNegNumOrNull_spec r x hnn)).symm
  · rw [if_neg hnn]; rfl

private def reduceAbsInner (x : Expr) : Expr :=
  match x with
  | .mul a b =>
    match numLit? a with
    | some q => if q = -1 then .abs b else .abs (.mul a b)
    | none =>
      match numLit? b with
      | some q => if q = -1 then .abs a else .abs (.mul a b)
      | none => absIfNonNeg x
  | _ => absIfNonNeg x

private theorem reduceAbsInner_eval (r : Row) (x : Expr) :
    (reduceAbsInner x).eval r = (x.eval r).absolute := by
  cases x with
  | mul a b =>
    dsimp only [reduceAbsInner]
    cases ha : numLit? a with
    | some q =>
      dsimp only
      by_cases hq : q = -1
      · rw [if_pos hq]; subst hq
        change (b.eval r).absolute = (Cell.arith (· * ·) (a.eval r) (b.eval r)).absolute
        rw [numLit?_sound ha r, Cell.absolute_neg_one_mul]
      · rw [if_neg hq]; rfl
    | none =>
      dsimp only
      cases hb : numLit? b with
      | some q =>
        dsimp only
        by_cases hq : q = -1
        · rw [if_pos hq]; subst hq
          change (a.eval r).absolute = (Cell.arith (· * ·) (a.eval r) (b.eval r)).absolute
          rw [numLit?_sound hb r, Cell.arith_comm (· * ·) mul_comm (a.eval r) (.num (-1)),
              Cell.absolute_neg_one_mul]
        · rw [if_neg hq]; rfl
      | none => exact absIfNonNeg_eval r (.mul a b)
  | _ => exact absIfNonNeg_eval r _

/-- Algebraic `abs` simplifications (sign elimination, non-negative idempotence, self-product). -/
def Expr.reduceAbs : Expr → Expr
  | .abs x => reduceAbsInner x
  | .mul (.abs x) (.abs y) => if x == y then .mul x x else .mul (.abs x) (.abs y)
  | x => x

theorem Expr.reduceAbs_eval (r : Row) (e : Expr) : e.reduceAbs.eval r = e.eval r := by
  cases e with
  | abs x => exact reduceAbsInner_eval r x
  | mul a b =>
    cases a with
    | abs x =>
      cases b with
      | abs y =>
        dsimp only [reduceAbs]
        by_cases hxy : (x == y) = true
        · rw [if_pos hxy]
          have heq : x = y := eq_of_beq hxy
          subst heq
          exact (Cell.mul_absolute_self (x.eval r)).symm
        · rw [if_neg hxy]
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- Additional NULL-safe and type-safe algebraic expression rewrites beyond `Expr.reduce`. -/
def Expr.normalizeStep (e : Expr) : Expr :=
  e.absorbNonNum.reassocAdd.reassocMul.reduceAbs.elimIdentity

theorem Expr.normalizeStep_eval (r : Row) (e : Expr) : e.normalizeStep.eval r = e.eval r := by
  simp only [normalizeStep, elimIdentity_eval, reduceAbs_eval, reassocMul_eval, reassocAdd_eval,
    absorbNonNum_eval]

/-- Combined single-step expression reduction reusing `Expr.reduce` and `Expr.normalizeStep`. -/
def Expr.reduceExtended (e : Expr) : Expr :=
  (e.reduce.normalizeStep).reduce

theorem Expr.reduceExtended_eval (r : Row) (e : Expr) :
    e.reduceExtended.eval r = e.eval r := by
  simp only [reduceExtended, Expr.reduce_eval, Expr.normalizeStep_eval]

end SummonDB
