import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Substitution

namespace SummonDB

/-!
# Compositional 3-Valued NULL Logic and Scalar Laws

Reusable algebraic and NULL-propagation laws for `Truth`, `Cell`, `Expr`, and `Pred`.
Preserves the distinction between `none` (SQL UNKNOWN) and `some false` across negation
and filtering (`Truth.accept` / `test`).
-/

namespace Truth

@[simp] theorem and_true_left (p : Truth) : Truth.and (some true) p = p := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem and_true_right (p : Truth) : Truth.and p (some true) = p := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem and_false_left (p : Truth) : Truth.and (some false) p = some false := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem and_false_right (p : Truth) : Truth.and p (some false) = some false := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem and_none_none : Truth.and none none = none := rfl

theorem and_comm (p q : Truth) : Truth.and p q = Truth.and q p := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rfl

theorem and_assoc (p q r : Truth) :
    Truth.and (Truth.and p q) r = Truth.and p (Truth.and q r) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> rfl

@[simp] theorem and_idem (p : Truth) : Truth.and p p = p := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem or_true_left (p : Truth) : Truth.or (some true) p = some true := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem or_true_right (p : Truth) : Truth.or p (some true) = some true := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem or_false_left (p : Truth) : Truth.or (some false) p = p := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem or_false_right (p : Truth) : Truth.or p (some false) = p := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem or_none_none : Truth.or none none = none := rfl

theorem or_comm (p q : Truth) : Truth.or p q = Truth.or q p := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rfl

theorem or_assoc (p q r : Truth) :
    Truth.or (Truth.or p q) r = Truth.or p (Truth.or q r) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> rfl

@[simp] theorem or_idem (p : Truth) : Truth.or p p = p := by
  rcases p with _ | (_ | _) <;> rfl

@[simp] theorem neg_none : Truth.neg none = none := rfl

@[simp] theorem neg_some (b : Bool) : Truth.neg (some b) = some (!b) := rfl

@[simp] theorem neg_neg (p : Truth) : Truth.neg (Truth.neg p) = p := by
  rcases p with _ | (_ | _) <;> rfl

theorem neg_and (p q : Truth) :
    Truth.neg (Truth.and p q) = Truth.or (Truth.neg p) (Truth.neg q) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rfl

theorem neg_or (p q : Truth) :
    Truth.neg (Truth.or p q) = Truth.and (Truth.neg p) (Truth.neg q) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rfl

theorem and_or_distrib_left (p q r : Truth) :
    Truth.and p (Truth.or q r) = Truth.or (Truth.and p q) (Truth.and p r) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> rfl

theorem or_and_distrib_left (p q r : Truth) :
    Truth.or p (Truth.and q r) = Truth.and (Truth.or p q) (Truth.or p r) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rcases r with _ | (_ | _) <;> rfl

@[simp] theorem accept_none : Truth.accept none = false := rfl

@[simp] theorem accept_some (b : Bool) : Truth.accept (some b) = b := rfl

@[simp] theorem accept_or (p q : Truth) :
    Truth.accept (Truth.or p q) = (Truth.accept p || Truth.accept q) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rfl

theorem accept_eq_true_iff (p : Truth) :
    Truth.accept p = true ↔ p = some true := by
  rcases p with _ | (_ | _) <;> simp [Truth.accept]

theorem accept_neg_eq_true_iff (p : Truth) :
    Truth.accept (Truth.neg p) = true ↔ p = some false := by
  rcases p with _ | (_ | _) <;> simp [Truth.accept, Truth.neg]

/-- SQL UNKNOWN (`none`) and `some false` both fail `accept`, yet behave differently under `neg`. -/
theorem unknown_vs_false_under_neg :
    Truth.accept none = Truth.accept (some false) ∧
    Truth.accept (Truth.neg none) ≠ Truth.accept (Truth.neg (some false)) := by
  decide

/-- Filtering negation is strictly stronger than Boolean negation of filtering:
    `accept (neg p) = !accept p` fails at `p = none`. -/
theorem accept_neg_ne_not_accept :
    ∃ p : Truth, Truth.accept (Truth.neg p) ≠ !Truth.accept p :=
  ⟨none, by decide⟩

end Truth

namespace Cell

@[simp] theorem number?_null : Cell.null.number? = none := rfl

@[simp] theorem number?_num (q : ℚ) : (Cell.num q).number? = some q := rfl

@[simp] theorem arith_null_left (f : ℚ → ℚ → ℚ) (y : Cell) :
    Cell.arith f .null y = .null := rfl

@[simp] theorem arith_null_right (f : ℚ → ℚ → ℚ) (x : Cell) :
    Cell.arith f x .null = .null := by
  unfold Cell.arith
  cases x.number? <;> rfl

@[simp] theorem absolute_null : Cell.null.absolute = .null := rfl

@[simp] theorem sqlEq_null_left (y : Cell) : Cell.sqlEq .null y = none := by
  simp [Cell.sqlEq]

@[simp] theorem sqlEq_null_right (x : Cell) : Cell.sqlEq x .null = none := by
  simp [Cell.sqlEq]

theorem sqlEq_comm (x y : Cell) : Cell.sqlEq x y = Cell.sqlEq y x := by
  unfold Cell.sqlEq
  by_cases hx : x = .null <;> by_cases hy : y = .null <;> simp [hx, hy, eq_comm]

theorem sqlEq_self_iff_nonnull (x : Cell) :
    Cell.sqlEq x x = some true ↔ x ≠ .null := by
  by_cases hx : x = .null <;> simp [Cell.sqlEq, hx]

@[simp] theorem compare?_null_left (y : Cell) : Cell.compare? .null y = none := by
  cases y with
  | scalar a => cases a <;> rfl
  | array _ | record _ | map _ => rfl

@[simp] theorem compare?_null_right (x : Cell) : Cell.compare? x .null = none := by
  cases x with
  | scalar a => cases a <;> rfl
  | array _ | record _ | map _ => rfl

@[simp] theorem sqlGt_null_left (y : Cell) : Cell.sqlGt .null y = none := by
  simp [Cell.sqlGt]

@[simp] theorem sqlGt_null_right (x : Cell) : Cell.sqlGt x .null = none := by
  simp [Cell.sqlGt]

end Cell

namespace Row

theorem atCol_out_of_bounds (r : Row) (i : Nat) (h : r.length ≤ i) :
    Row.atCol r i = .null := by
  simp [Row.atCol, List.getElem?_eq_none h]

/-- Out-of-bounds column access (`r[i]? = none`) is distinct from an in-bounds SQL NULL cell
    (`r[i]? = some .null`) even though `Row.atCol` yields `.null` for both. -/
theorem invalid_offset_vs_null_cell :
    ([Cell.null] : Row)[0]? = some .null ∧
    ([Cell.null] : Row)[1]? = none ∧
    Row.atCol [Cell.null] 0 = .null ∧
    Row.atCol [Cell.null] 1 = .null := by
  decide

end Row

namespace Expr

theorem mul_null_left_eval (r : Row) (e : Expr) :
    (Expr.mul (.lit .null) e).eval r = .null := rfl

theorem mul_null_right_eval (r : Row) (e : Expr) :
    (Expr.mul e (.lit .null)).eval r = .null := by
  simp [Expr.eval]

/-- NULL * 0 evaluates to NULL, never 0. -/
theorem mul_null_zero_eval (r : Row) (e : Expr) (h : e.eval r = .null) :
    (Expr.mul e (.lit 0)).eval r = .null := by
  simp [Expr.eval, h]

theorem add_null_left_eval (r : Row) (e : Expr) :
    (Expr.add (.lit .null) e).eval r = .null := rfl

theorem add_null_right_eval (r : Row) (e : Expr) :
    (Expr.add e (.lit .null)).eval r = .null := by
  simp [Expr.eval]

end Expr

namespace Pred

@[simp] theorem eval_const (b : Bool) (r : Row) : (Pred.const b).eval r = some b := rfl

@[simp] theorem eval_unknown (r : Row) : Pred.unknown.eval r = none := rfl

@[simp] theorem eval_neg_unknown (r : Row) : (Pred.neg .unknown).eval r = none := rfl

@[simp] theorem test_const (b : Bool) (r : Row) : test (.const b) r = b := rfl

@[simp] theorem test_unknown (r : Row) : test .unknown r = false := rfl

@[simp] theorem test_neg_unknown (r : Row) : test (.neg .unknown) r = false := rfl

@[simp] theorem test_or (a b : Pred) (r : Row) :
    test (.or a b) r = (test a r || test b r) := by
  simp [test, Pred.eval]

theorem test_eq_true_iff (p : Pred) (r : Row) :
    test p r = true ↔ p.eval r = some true :=
  Truth.accept_eq_true_iff (p.eval r)

theorem test_neg_eq_true_iff (p : Pred) (r : Row) :
    test (.neg p) r = true ↔ p.eval r = some false :=
  Truth.accept_neg_eq_true_iff (p.eval r)

theorem test_isNull_eq_true_iff (e : Expr) (r : Row) :
    test (.isNull e) r = true ↔ e.eval r = .null := by
  simp [test, Pred.eval]

theorem test_notDistinct_eq_true_iff (a b : Expr) (r : Row) :
    test (.notDistinct a b) r = true ↔ a.eval r = b.eval r := by
  simp [test, Pred.eval]

@[simp] theorem eval_notDistinct_self (e : Expr) (r : Row) :
    (Pred.notDistinct e e).eval r = some true := by
  simp [Pred.eval]

@[simp] theorem test_notDistinct_self (e : Expr) (r : Row) :
    test (.notDistinct e e) r = true := by
  simp [test, Pred.eval]

/-- Self-equality `e = e` evaluates to `none` (and fails `test`) when `e` evaluates to NULL,
    so `e = e` is NOT equivalent to `const true`. -/
theorem eval_eq_self_null (e : Expr) (r : Row) (h : e.eval r = .null) :
    (Pred.eq e e).eval r = none ∧ test (.eq e e) r = false ∧ test (.neg (.eq e e)) r = false := by
  simp [test, Pred.eval, h]

theorem eval_and_comm (a b : Pred) (r : Row) :
    (Pred.and a b).eval r = (Pred.and b a).eval r :=
  Truth.and_comm _ _

theorem eval_and_assoc (a b c : Pred) (r : Row) :
    (Pred.and (.and a b) c).eval r = (Pred.and a (.and b c)).eval r :=
  Truth.and_assoc _ _ _

theorem eval_or_comm (a b : Pred) (r : Row) :
    (Pred.or a b).eval r = (Pred.or b a).eval r :=
  Truth.or_comm _ _

theorem eval_or_assoc (a b c : Pred) (r : Row) :
    (Pred.or (.or a b) c).eval r = (Pred.or a (.or b c)).eval r :=
  Truth.or_assoc _ _ _

theorem eval_neg_neg (p : Pred) (r : Row) :
    (Pred.neg (.neg p)).eval r = p.eval r :=
  Truth.neg_neg _

theorem eval_neg_and (a b : Pred) (r : Row) :
    (Pred.neg (.and a b)).eval r = (Pred.or (.neg a) (.neg b)).eval r :=
  Truth.neg_and _ _

theorem eval_neg_or (a b : Pred) (r : Row) :
    (Pred.neg (.or a b)).eval r = (Pred.and (.neg a) (.neg b)).eval r :=
  Truth.neg_or _ _

/-- Compositional substitution lemma for `test` across `project`. -/
theorem test_substCols (es : List Expr) (p : Pred) (r : Row) :
    test (p.mapExpr (Expr.substCols es)) r = test p (project es r) := by
  unfold test
  rw [Pred.map_eval (Expr.substCols es) r (project es r) (Expr.subst_eval es r) p]

end Pred

end SummonDB
