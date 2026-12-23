import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Rules.Dialects.Types
import SummonDB.Semantics.Values
import SummonDB.Semantics.Aggregates
import SummonDB.Semantics.Builtin
import SummonDB.Rewrite.Registry.Core

/-!
# Verified Analytical Numeric, Text, Sum & Fixed-Point/Decimal Laws

Ported and adapted from `cypher-lean`:
- `CypherLean/Database/Analytical/IntegerLaws.lean`
- `CypherLean/Database/Analytical/Sum.lean`
- `CypherLean/Database/Analytical/Text.lean`
- `CypherLean/Conversion/Types/FixedPoint.lean`
- `CypherLean/Conversion/Types/AnalyticalDecimal.lean`

Built directly on `SummonDB.Cell`, `SummonDB.Expr`, `SummonDB.Builtin`,
`SummonDB.Aggregate`, and registered via `SummonDB.DAG.Scalar` / `DAG.Rule`
into the single existing `Optimizer.optimize` pipeline.
-/
namespace SummonDB.Dialects.NumericLaws

open SummonDB.Dialects.Types

/-! ## Integer `ABS`, `LEAST`, `COUNT`, and `SUM` laws on `SummonDB.Cell` -/

theorem cell_abs_idem (c : Cell) : c.absolute.absolute = c.absolute := by
  cases c with
  | scalar a =>
    cases a with
    | num q =>
      simp only [Cell.absolute, Cell.number?, Cell.num]
      by_cases h : q < 0
      · have hpos : ¬ (-q < 0) := not_lt.mpr (le_of_lt (neg_pos.mpr h))
        simp [h, hpos]
      · simp [h]
    | _ => rfl
  | _ => rfl

theorem cell_abs_nonneg_eq (q : ℚ) (h : 0 ≤ q) :
    (Cell.num q).absolute = .num q := by
  simp [Cell.absolute, Cell.number?, Cell.num, not_lt.mpr h]

theorem cell_abs_lt_iff (q k : ℚ) :
    (if q < 0 then -q else q) < k ↔ -k < q ∧ q < k := by
  split_ifs with h
  · constructor
    · intro hk
      exact ⟨neg_lt.mp hk, lt_trans h (lt_trans (neg_pos.mpr h) hk)⟩
    · intro ⟨h1, _⟩
      exact neg_lt.mp h1
  · have hnn : 0 ≤ q := not_lt.mp h
    constructor
    · intro hk
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr (lt_of_le_of_lt hnn hk)) hnn, hk⟩
    · intro ⟨_, h2⟩
      exact h2

/-- Verified `DAG.Scalar` rule eliminating nested `ABS(ABS(x))` -> `ABS(x)`. -/
def absIdemExpr : Expr → Expr
  | .abs (.abs x) => .abs x
  | e => e

theorem absIdemExpr_sound (r : Row) (e : Expr) :
    (absIdemExpr e).eval r = e.eval r := by
  cases e with
  | abs x =>
    cases x with
    | abs y => exact (cell_abs_idem (y.eval r)).symm
    | _ => rfl
  | _ => rfl

def absIdemScalar : DAG.Scalar where
  expr := absIdemExpr
  expr_sound := absIdemExpr_sound

def absIdemRule : DAG.Rule :=
  .ofScalar
    ⟨"numeric.abs-idem", "scalar", DAG.cleanupPhases, 14, fun _ => true⟩
    absIdemScalar

/-- Analytical `INTEGER` `ABS` overflow guard: safe on `signed 32` iff input `≠ INT32_MIN`. -/
def int32AbsSafe (n : Int) : Bool := n != (signed 32).lo

theorem int32AbsSafe_iff (n : Int) :
    int32AbsSafe n = true ↔ n ≠ (signed 32).lo := by
  simp [int32AbsSafe]

/-- `LEAST` on numeric `SummonDB.Cell`s (NULL-ignoring binary min). -/
def cellLeast (x y : Cell) : Cell :=
  match x.number?, y.number? with
  | none, _ => y
  | _, none => x
  | some a, some b => .num (min a b)

theorem cellLeast_comm_num (a b : ℚ) :
    cellLeast (.num a) (.num b) = cellLeast (.num b) (.num a) := by
  simp [cellLeast, Cell.num, Cell.number?, min_comm]

theorem cellLeast_assoc_num (a b c : ℚ) :
    cellLeast (cellLeast (.num a) (.num b)) (.num c) =
    cellLeast (.num a) (cellLeast (.num b) (.num c)) := by
  simp [cellLeast, Cell.number?, Cell.num, min_assoc]

theorem cellLeast_idem_num (a : ℚ) :
    cellLeast (.num a) (.num a) = .num a := by
  simp [cellLeast, Cell.number?, Cell.num]

theorem cellLeast_dup_num (a b : ℚ) :
    cellLeast (.num a) (cellLeast (.num a) (.num b)) = cellLeast (.num a) (.num b) := by
  rw [← cellLeast_assoc_num, cellLeast_idem_num]

/-- Chunk-level `COUNT(*)` additivity on `SummonDB.Table`. -/
theorem count_flatten (chunks : List Table) :
    SummonDB.count chunks.flatten = (chunks.map SummonDB.count).sum := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatten_cons, SummonDB.count, List.length_append, List.map_cons, List.sum_cons]
    exact congrArg (c.length + ·) ih

/-- Chunk-level `SUM` recombination using `(nonNullCount, subtotal)` pairs (handles all-NULL chunks). -/
theorem sum_append_exact (e : Expr) (xs ys : Table) :
    (Aggregate.sum e).eval (xs ++ ys) =
      match (Aggregate.sum e).eval xs, (Aggregate.sum e).eval ys with
      | none, b => b
      | a, none => a
      | some a, some b => some (a + b) := by
  simp only [Aggregate.eval, numbers, List.filterMap_append, List.length_append, List.sum_append,
    finishSum]
  by_cases hx : (xs.filterMap fun r => (e.eval r).number?).length = 0 <;>
  by_cases hy : (ys.filterMap fun r => (e.eval r).number?).length = 0
  · simp [hx, hy]
  · have hxy : (xs.filterMap fun r => (e.eval r).number?).length +
        (ys.filterMap fun r => (e.eval r).number?).length ≠ 0 := by omega
    have hnil : xs.filterMap (fun r => (e.eval r).number?) = [] := List.eq_nil_of_length_eq_zero hx
    simp [hx, hy, hxy, hnil]
  · have hxy : (xs.filterMap fun r => (e.eval r).number?).length +
        (ys.filterMap fun r => (e.eval r).number?).length ≠ 0 := by omega
    have hnil : ys.filterMap (fun r => (e.eval r).number?) = [] := List.eq_nil_of_length_eq_zero hy
    simp [hx, hy, hxy, hnil]
  · have hxy : (xs.filterMap fun r => (e.eval r).number?).length +
        (ys.filterMap fun r => (e.eval r).number?).length ≠ 0 := by omega
    simp [hx, hy, hxy]

/-- Every sum of up to `INT64_MAX` `INT32` values fits inside `HUGEINT` (`signed 128`). -/
theorem int32_sum_fits_hugeint (xs : List Int)
    (hlen : xs.length ≤ 9223372036854775807)
    (hbounds : ∀ x ∈ xs, (signed 32).contains x) :
    (signed 128).contains xs.sum := by
  have hbound : -2147483648 * (xs.length : Int) ≤ xs.sum ∧
      xs.sum ≤ 2147483647 * (xs.length : Int) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx : -2147483648 ≤ x ∧ x ≤ 2147483647 := hbounds x (by simp)
      have hr := ih (by simp at hlen; omega) (fun y hy => hbounds y (by simp [hy]))
      rw [List.sum_cons, List.length_cons, Int.natCast_succ]
      omega
  have h2_31 : (2147483648 : Int) = 2 ^ 31 := rfl
  have h2_63 : (9223372036854775808 : Int) = 2 ^ 63 := rfl
  have h127 : (2 : Int) ^ 31 * 2 ^ 63 ≤ 2 ^ 127 := by
    rw [← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 31 + 63 ≤ 127)
  have hlo : (signed 128).lo ≤ xs.sum := by
    change -(2 : Int) ^ (128 - 1) ≤ xs.sum
    have : (2 : Int) ^ (128 - 1) = 2 ^ 127 := rfl
    rw [this]
    have hmul : (2147483648 : Int) * (xs.length : Int) ≤ 2 ^ 31 * 2 ^ 63 := by
      rw [h2_31, ← h2_63]
      exact Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    omega
  have hhi : xs.sum ≤ (signed 128).hi := by
    change xs.sum ≤ (2 : Int) ^ (128 - 1) - 1
    have : (2 : Int) ^ (128 - 1) = 2 ^ 127 := rfl
    rw [this]
    have hmul : (2147483647 : Int) * (xs.length : Int) ≤ 2 ^ 31 * 2 ^ 63 - 1 := by
      have h1 : (2147483647 : Int) * (xs.length : Int) ≤ 2147483647 * 9223372036854775807 :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (2147483647 : Int) * 9223372036854775807 ≤ 2 ^ 31 * 2 ^ 63 - 1 := by
        rw [← h2_31, ← h2_63]; decide
      omega
    omega
  exact ⟨hlo, hhi⟩

/-- Constant multiplication preserves `signed 32` bounds whenever both interval endpoints fit. -/
theorem int32_scale_fits {lo hi k x : Int}
    (hlo : (signed 32).contains (lo * k))
    (hhi : (signed 32).contains (hi * k))
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    (signed 32).contains (x * k) := by
  by_cases pos : 0 ≤ k
  · exact ⟨Int.le_trans hlo.1 (Int.mul_le_mul_of_nonneg_right hxlo pos),
           Int.le_trans (Int.mul_le_mul_of_nonneg_right hxhi pos) hhi.2⟩
  · have neg : k ≤ 0 := by omega
    exact ⟨Int.le_trans hhi.1 (Int.mul_le_mul_of_nonpos_right hxhi neg),
           Int.le_trans (Int.mul_le_mul_of_nonpos_right hxlo neg) hlo.2⟩

/-! ## Text laws bridged to `SummonDB.Builtin` -/

namespace Text

def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def asciiUpperChar (c : Char) : Char :=
  if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

def strLower (s : String) : String := String.mk (s.toList.map asciiLowerChar)
def strUpper (s : String) : String := String.mk (s.toList.map asciiUpperChar)
def strReverse (s : String) : String := String.mk s.toList.reverse

def strSubstr (s : String) (pos : Nat) (len : Option Nat) : String :=
  let start := if pos == 0 then 0 else pos - 1
  let tail := s.toList.drop start
  match len with
  | none => String.mk tail
  | some n => String.mk (tail.take n)

def dropWhileIn (chars : List Char) : List Char → List Char
  | [] => []
  | c :: cs => if chars.contains c then dropWhileIn chars cs else c :: cs

def strLtrim (s chars : String) : String := String.mk (dropWhileIn chars.toList s.toList)
def strRtrim (s chars : String) : String := String.mk (dropWhileIn chars.toList s.toList.reverse).reverse
def strTrim (s chars : String) : String := strRtrim (strLtrim s chars) chars

theorem lowerChar_twice (c : Char) : asciiLowerChar (asciiLowerChar c) = asciiLowerChar c := by
  unfold asciiLowerChar
  by_cases h : ('A' ≤ c && c ≤ 'Z') = true
  · simp only [h, ite_true]
    have hb : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
      exact h
    have hv : (Char.ofNat (c.toNat + 32)).toNat = c.toNat + 32 := by
      change 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 at hb
      have hvalid : (c.val.toNat + 32).isValidChar := Or.inl (by omega)
      simp only [Char.ofNat, Char.ofNatAux, Char.toNat, hvalid, dite_true]
      rfl
    have hnot : ¬ ('A' ≤ Char.ofNat (c.toNat + 32) && Char.ofNat (c.toNat + 32) ≤ 'Z') = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le]
      change ¬ (65 ≤ (Char.ofNat (c.toNat + 32)).toNat ∧ (Char.ofNat (c.toNat + 32)).toNat ≤ 90)
      rw [hv]
      omega
    simp [hnot]
  · simp [h]

theorem upperChar_twice (c : Char) : asciiUpperChar (asciiUpperChar c) = asciiUpperChar c := by
  unfold asciiUpperChar
  by_cases h : ('a' ≤ c && c ≤ 'z') = true
  · simp only [h, ite_true]
    have hb : 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
      exact h
    have hv : (Char.ofNat (c.toNat - 32)).toNat = c.toNat - 32 := by
      change 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122 at hb
      have hvalid : (c.val.toNat - 32).isValidChar := Or.inl (by omega)
      simp only [Char.ofNat, Char.ofNatAux, Char.toNat, hvalid, dite_true]
      rfl
    have hnot : ¬ ('a' ≤ Char.ofNat (c.toNat - 32) && Char.ofNat (c.toNat - 32) ≤ 'z') = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le]
      change ¬ (97 ≤ (Char.ofNat (c.toNat - 32)).toNat ∧ (Char.ofNat (c.toNat - 32)).toNat ≤ 122)
      rw [hv]
      omega
    simp [hnot]
  · simp [h]

theorem strLower_idem (s : String) : strLower (strLower s) = strLower s := by
  simp [strLower, String.toList, List.map_map, Function.comp_def, lowerChar_twice]

theorem strUpper_idem (s : String) : strUpper (strUpper s) = strUpper s := by
  simp [strUpper, String.toList, List.map_map, Function.comp_def, upperChar_twice]

theorem strReverse_involution (s : String) : strReverse (strReverse s) = s := by
  simp [strReverse, String.toList]

theorem strLower_append (s t : String) : strLower (s ++ t) = strLower s ++ strLower t := by
  apply String.ext; simp [strLower, String.toList, String.data_append]

theorem strUpper_append (s t : String) : strUpper (s ++ t) = strUpper s ++ strUpper t := by
  apply String.ext; simp [strUpper, String.toList, String.data_append]

theorem strReverse_append (s t : String) : strReverse (s ++ t) = strReverse t ++ strReverse s := by
  apply String.ext; simp [strReverse, String.toList, String.data_append]

theorem dropWhileIn_idem (chars xs : List Char) :
    dropWhileIn chars (dropWhileIn chars xs) = dropWhileIn chars xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [dropWhileIn]
    split
    · exact ih
    · next h =>
      have hn : c ∉ chars := by simpa using h
      simp [dropWhileIn, hn]

theorem strLtrim_idem (s chars : String) : strLtrim (strLtrim s chars) chars = strLtrim s chars := by
  simp [strLtrim, String.toList, dropWhileIn_idem]

theorem strRtrim_idem (s chars : String) : strRtrim (strRtrim s chars) chars = strRtrim s chars := by
  simp [strRtrim, String.toList, dropWhileIn_idem]

/-- `SummonDB.Builtin.slice` agrees with SQL `SUBSTR` for positive start positions. -/
theorem builtin_slice_eq_substr (s : String) (pos len : Nat) (hpos : 0 < pos) :
    Builtin.raw (.slice pos len) (.text s) .null = .text (strSubstr s pos (some len)) := by
  have hne : (pos == 0) = false := by simp [Nat.ne_of_gt hpos]
  simp [Builtin.raw, Cell.text, strSubstr, hne]

/-- `SummonDB.Builtin.charLength` is preserved by ASCII `lower`, `upper`, and `reverse`. -/
theorem builtin_charLength_lower (s : String) :
    Builtin.raw .charLength (.text (strLower s)) .null =
      Builtin.raw .charLength (.text s) .null := by
  simp [Builtin.raw, Cell.text, strLower, String.length]

theorem builtin_charLength_upper (s : String) :
    Builtin.raw .charLength (.text (strUpper s)) .null =
      Builtin.raw .charLength (.text s) .null := by
  simp [Builtin.raw, Cell.text, strUpper, String.length]

theorem builtin_charLength_reverse (s : String) :
    Builtin.raw .charLength (.text (strReverse s)) .null =
      Builtin.raw .charLength (.text s) .null := by
  simp [Builtin.raw, Cell.text, strReverse, String.length]

end Text

/-! ## Fixed-point decimal laws & `decimalAdd` rule on `SummonDB.Builtin` -/

theorem builtin_decimalAdd_eval_eq_arith (scale : Nat) (a b : Cell) :
    Builtin.eval (.decimalAdd scale) a b = Cell.arith (· + ·) a b := by
  unfold Builtin.eval Builtin.result Builtin.raw DataType.checked
  cases a with
  | scalar sa =>
    cases sa with
    | num x =>
      cases b with
      | scalar sb =>
        cases sb with
        | num y =>
          have hunit : ((10 ^ scale : Nat) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
          simp only [Cell.arith, Cell.number?, Cell.num, DataType.number, DataType.accepts,
            ScalarType.accepts, Atom.kind, beq_self_eq_true, Bool.or_true, ite_true]
          congr 2
          rw [← add_mul, mul_div_cancel_right₀ _ hunit]
        | _ => simp [Cell.arith, Cell.number?, DataType.number, DataType.accepts, Cell.null]
      | _ => simp [Cell.arith, Cell.number?, DataType.number, DataType.accepts, Cell.null]
    | _ => simp [Cell.arith, Cell.number?, DataType.number, DataType.accepts, Cell.null]
  | _ => simp [Cell.arith, Cell.number?, DataType.number, DataType.accepts, Cell.null]

/-- Unconditionally folds `Builtin.decimalAdd scale` to exact `Expr.add` on `SummonDB.Expr`. -/
def decimalAddExpr : Expr → Expr
  | .call (.decimalAdd _) a b => .add a b
  | e => e

theorem decimalAddExpr_sound (r : Row) (e : Expr) :
    (decimalAddExpr e).eval r = e.eval r := by
  cases e with
  | call op a b =>
    cases op with
    | decimalAdd scale => exact (builtin_decimalAdd_eval_eq_arith scale (a.eval r) (b.eval r)).symm
    | _ => rfl
  | _ => rfl

def decimalAddScalar : DAG.Scalar where
  expr := decimalAddExpr
  expr_sound := decimalAddExpr_sound

def decimalAddRule : DAG.Rule :=
  .ofScalar
    ⟨"numeric.decimal-add-exact", "scalar", DAG.cleanupPhases, 15, fun _ => true⟩
    decimalAddScalar

/-- Fixed-point rescaling preserves exact rational values when widening scale. -/
theorem rescale_widen_exact (m : Int) {s₁ s₂ : Nat} (hle : s₁ ≤ s₂) :
    ((m * 10 ^ (s₂ - s₁) : Int) : ℚ) / (10 ^ s₂ : ℚ) =
      (m : ℚ) / (10 ^ s₁ : ℚ) := by
  have h10 : (10 : ℚ) ^ s₁ ≠ 0 := pow_ne_zero s₁ (by decide)
  have hd : (10 : ℚ) ^ (s₂ - s₁) ≠ 0 := pow_ne_zero (s₂ - s₁) (by decide)
  have hp : (10 : ℚ) ^ s₂ = (10 : ℚ) ^ s₁ * (10 : ℚ) ^ (s₂ - s₁) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hp, Int.cast_mul, Int.cast_pow, div_eq_div_iff (mul_ne_zero h10 hd) h10]
  push_cast
  rw [mul_assoc, mul_comm ((10 : ℚ) ^ (s₂ - s₁)), ← mul_assoc]

/-- Analytical decimal storage layout for BigQuery/Snowflake exact numeric declarations. -/
inductive DecimalLayout where
  | native (precision scale : Nat)
  | words (params : Option (Nat × Nat))
  deriving Repr, DecidableEq

def DecimalLayout.grid : DecimalLayout → Grid
  | .native p s | .words (some (p, s)) => decimal p s
  | .words none => bigNumericGrid

def decimalLayout (d : Declaration) : Option DecimalLayout := do
  guard (d.effectiveVersion.engine == d.engine)
  let col ← d.column
  if d.engine == .snowflake then
    let .decimal p s ← Types.classify d | none
    let dst : Declaration := { engine := .analytical, name := "DECIMAL", args := [p, s], nullable := d.nullable }
    guard (Types.check d dst)
    return .native p s
  guard (d.engine == .bigquery)
  let big := isBigNumericName d.name
  guard (big || d.name == "NUMERIC" || d.name == "DECIMAL")
  if big && d.args.isEmpty then
    guard (col.grid == bigNumericGrid)
    return .words none
  let (p, s) ← match d.args with
    | [] => some (38, 9) | [p] => some (p, 0) | [p, s] => some (p, s) | _ => none
  if p ≤ 38 then
    let dst : Declaration := { engine := .analytical, name := "DECIMAL", args := [p, s], nullable := d.nullable }
    guard (Types.check d dst)
    return .native p s
  guard (big && col.grid == decimal p s &&
         bigNumericGrid.lo ≤ col.grid.lo && col.grid.hi ≤ bigNumericGrid.hi)
  return .words (some (p, s))

/-- Combined verified scalar rule set ready for `DAG.Registry`. -/
def numericRules : List DAG.Rule :=
  [dialectCastElimRule, absIdemRule, decimalAddRule]

end SummonDB.Dialects.NumericLaws
