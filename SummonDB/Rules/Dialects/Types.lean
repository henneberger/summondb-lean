import Mathlib.Algebra.Order.Field.Rat
import SummonDB.IR.Types.Schema
import SummonDB.IR.Types.Row
import SummonDB.Rewrite.Registry.Core

/-!
# Exact Fixed-Point Type Grids & Promotion Contracts

Builds directly on `SummonDB.ScalarType`, `SummonDB.DataType`, `SummonDB.Cell`,
`SummonDB.Builtin`, `SummonDB.Expr`, and `SummonDB.DAG.Rule` (no parallel IR).
-/
namespace SummonDB.Dialects.Types

/-! ## Closed fixed-point grids refining `SummonDB.DataType` -/

/-- Closed uniform grid refining a `SummonDB.DataType` with exact integer-coefficient
bounds `[lo, hi]` at denominator `radix` (`coefficient / radix ∈ ℚ`). -/
structure Grid where
  base : ScalarType
  lo : Int
  hi : Int
  radix : Nat
  deriving DecidableEq, Repr, Hashable

/-- Lift a dialect `Grid` to `SummonDB.DataType`. -/
def Grid.toDataType (g : Grid) : DataType := .scalar g.base

def signed (bits : Nat) : Grid :=
  let n : Int := 2 ^ (bits - 1)
  ⟨.number, -n, n - 1, 1⟩

def unsigned (bits : Nat) : Grid :=
  ⟨.number, 0, 2 ^ bits - 1, 1⟩

def decimal (precision scale : Nat) : Grid :=
  let n : Int := 10 ^ precision - 1
  ⟨.number, -n, n, 10 ^ scale⟩

/-- Shared portable temporal profile covering 1900-01-01 through 2100-01-01. -/
def temporal (base : ScalarType) (places : Nat) : Grid :=
  let r : Nat := 10 ^ places
  match base with
  | .date => ⟨.date, -25567, 47481, 1⟩
  | .interval => ⟨.interval, 0, 86400 * (r : Int) - 1, r⟩
  | _ => ⟨base, -2208988800 * (r : Int), 4102444800 * (r : Int) - 1, r⟩

def boolean : Grid := ⟨.boolean, 0, 1, 1⟩
def portableLength : Nat := 2 ^ 20
def text (chars : Nat) : Grid := ⟨.text, 0, chars, 1⟩
def bytes (size : Nat) : Grid := ⟨.binary, 0, size, 1⟩

def Grid.contains (g : Grid) (n : Int) : Prop := g.lo ≤ n ∧ n ≤ g.hi

instance (g : Grid) (x : Int) : Decidable (g.contains x) := by
  unfold Grid.contains
  infer_instance

/-- Exact dialect column refining `SummonDB.DataType` with a `Grid` and nullability flag. -/
structure Column where
  grid : Grid
  nullable : Bool
  deriving DecidableEq, Repr, Hashable

def Column.toDataType (c : Column) : DataType := c.grid.toDataType

/-- Check whether a `SummonDB.Cell` fits within the dialect column's exact domain. -/
def Column.accepts (c : Column) : Cell → Prop
  | .scalar .null => c.nullable = true
  | .scalar (.num q) =>
    c.grid.base = .number ∧
    ∃ n : Int, q = (n : ℚ) / (c.grid.radix : ℚ) ∧ c.grid.contains n
  | .scalar (.bool _) => c.grid.base = .boolean
  | .scalar (.text s) => c.grid.base = .text ∧ c.grid.contains s.length
  | .scalar (.binary bs) => c.grid.base = .binary ∧ c.grid.contains bs.length
  | .scalar (.date d) => c.grid.base = .date ∧ c.grid.contains d
  | .scalar (.timestamp ts) => c.grid.base = .timestamp ∧ c.grid.contains ts
  | .scalar (.interval iv) => c.grid.base = .interval ∧ c.grid.contains iv
  | _ => False

/-- Every `Cell` accepted by a dialect `Column` conforms to `SummonDB.DataType.accepts`. -/
theorem Column.accepts_implies_dataType {c : Column} {x : Cell} (hx : c.accepts x) :
    c.toDataType.accepts x = true := by
  cases x with
  | scalar a =>
    cases a <;> simp only [Column.accepts] at hx
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, Cell.null]
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, ScalarType.accepts, Atom.kind, hx.1]
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, ScalarType.accepts, Atom.kind, hx]
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, ScalarType.accepts, Atom.kind, hx.1]
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, ScalarType.accepts, Atom.kind, hx.1]
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, ScalarType.accepts, Atom.kind, hx.1]
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, ScalarType.accepts, Atom.kind, hx.1]
    · simp [Column.toDataType, Grid.toDataType, DataType.accepts, ScalarType.accepts, Atom.kind, hx.1]
  | _ => exact False.elim hx

/-! ## Proof-carrying widening/rescaling evidence on `SummonDB.Cell` -/

/-- Certifies that every value in `a` embeds losslessly into `b` at radix multiplier `k`. -/
structure Evidence (a b : Column) (k : Int) : Prop where
  base : a.grid.base = b.grid.base
  nulls : a.nullable = true → b.nullable = true
  positive : 0 < k
  source : 0 < a.grid.radix
  radix : (b.grid.radix : Int) = k * a.grid.radix
  lower : b.grid.lo ≤ a.grid.lo * k
  upper : a.grid.hi * k ≤ b.grid.hi
  identity : a.grid.base ≠ .number → k = 1

instance (a b : Column) (k : Int) : Decidable (Evidence a b k) :=
  decidable_of_iff
    (a.grid.base = b.grid.base ∧ (a.nullable = true → b.nullable = true) ∧
     0 < k ∧ 0 < a.grid.radix ∧ (b.grid.radix : Int) = k * a.grid.radix ∧
     b.grid.lo ≤ a.grid.lo * k ∧ a.grid.hi * k ≤ b.grid.hi ∧
     (a.grid.base ≠ .number → k = 1))
    ⟨fun ⟨f, n, p, r, d, l, u, i⟩ => ⟨f, n, p, r, d, l, u, i⟩,
     fun h => ⟨h.base, h.nulls, h.positive, h.source, h.radix, h.lower, h.upper, h.identity⟩⟩

theorem Evidence.bounds {a b : Column} {k : Int} (h : Evidence a b k) {x : Int}
    (hx : a.grid.contains x) : b.grid.contains (x * k) :=
  ⟨Int.le_trans h.lower (Int.mul_le_mul_of_nonneg_right hx.1 (Int.le_of_lt h.positive)),
   Int.le_trans (Int.mul_le_mul_of_nonneg_right hx.2 (Int.le_of_lt h.positive)) h.upper⟩

/-- Soundness on `SummonDB.Cell`: widening preserves the exact cell value (since
`Cell.num` already denotes an exact rational `ℚ`). -/
theorem Evidence.sound {a b : Column} {k : Int} (h : Evidence a b k) (x : Cell)
    (hx : a.accepts x) : b.accepts x := by
  cases x with
  | scalar sa =>
    cases sa with
    | null => exact h.nulls hx
    | num q =>
      obtain ⟨hb, n, hq, hcont⟩ := hx
      refine ⟨h.base.symm.trans hb, n * k, ?_, h.bounds hcont⟩
      have hrad : (b.grid.radix : ℚ) = (k : ℚ) * (a.grid.radix : ℚ) := by
        exact_mod_cast h.radix
      have ha0 : (a.grid.radix : ℚ) ≠ 0 := by
        intro h0
        have : a.grid.radix = 0 := by exact_mod_cast h0
        exact Nat.ne_of_gt h.source this
      have hk0 : (k : ℚ) ≠ 0 := by
        intro h0
        have : k = 0 := by exact_mod_cast h0
        exact Int.ne_of_gt h.positive this
      rw [hq, hrad, Int.cast_mul, div_eq_div_iff ha0 (mul_ne_zero hk0 ha0), mul_assoc]
    | bool _ => exact h.base.symm.trans hx
    | text _ =>
      exact ⟨h.base.symm.trans hx.1, by simpa [h.identity (by rw [hx.1]; decide)] using h.bounds hx.2⟩
    | binary _ =>
      exact ⟨h.base.symm.trans hx.1, by simpa [h.identity (by rw [hx.1]; decide)] using h.bounds hx.2⟩
    | date _ =>
      exact ⟨h.base.symm.trans hx.1, by simpa [h.identity (by rw [hx.1]; decide)] using h.bounds hx.2⟩
    | timestamp _ =>
      exact ⟨h.base.symm.trans hx.1, by simpa [h.identity (by rw [hx.1]; decide)] using h.bounds hx.2⟩
    | interval _ =>
      exact ⟨h.base.symm.trans hx.1, by simpa [h.identity (by rw [hx.1]; decide)] using h.bounds hx.2⟩
  | _ => exact False.elim hx

/-- Check exact widenability between two dialect columns using `certify`. -/
def certify (src dst : Column) : Option (PLift (∀ x : Cell, src.accepts x → dst.accepts x)) :=
  let factor := Int.ofNat (dst.grid.radix / src.grid.radix)
  if h : Evidence src dst factor then some ⟨h.sound⟩ else none

/-- For exact numeric and non-temporal columns, `Evidence` guarantees lossless preservation
of `SummonDB.Cell` values. -/
def Evidence.check (src dst : Column) : Bool :=
  let factor := Int.ofNat (dst.grid.radix / src.grid.radix)
  decide (Evidence src dst factor)

/-! ## Exact numeric kinds & decimal promotion -/

inductive NumericKind where
  | signedInt (bits : Nat)
  | decimal (precision scale : Nat)
  deriving DecidableEq, Repr, Hashable

def NumericKind.grid : NumericKind → Grid
  | .signedInt bits => signed bits
  | .decimal p s => Types.decimal p s

def Storage.fixedKind (p s maxP maxS : Nat) : Option NumericKind := do
  guard (0 < p && p ≤ maxP && s ≤ p && s ≤ maxS)
  return .decimal p s

def Storage.fixed (p s maxP maxS : Nat) : Option Grid :=
  (Storage.fixedKind p s maxP maxS).map NumericKind.grid

def Storage.bounded (f : Nat → Grid) (n : Nat) : Option Grid := do
  guard (0 < n && n ≤ portableLength)
  return f n

def Storage.fractionalMax (maxPlaces : Nat) (base : ScalarType) (n : Nat) : Option Grid := do
  guard (n ≤ maxPlaces)
  return temporal base n

def signedIntDigits : Nat → Option Nat
  | 8 => some 3
  | 16 => some 5
  | 32 => some 10
  | 64 => some 19
  | _ => none

def mergeDecimal (maxP maxS p1 s1 p2 s2 : Nat) : Option (Nat × Nat) :=
  let intDigits := max (p1 - s1) (p2 - s2)
  let s := max s1 s2
  let p := intDigits + s
  if 0 < p1 && s1 ≤ p1 && 0 < p2 && s2 ≤ p2 && p ≤ maxP && s ≤ maxS then some (p, s) else none

theorem mergeDecimal_least {mp ms p₁ s₁ p₂ s₂ p s : Nat}
    (h : mergeDecimal mp ms p₁ s₁ p₂ s₂ = some (p, s)) :
    p ≤ mp ∧ s ≤ ms ∧ s₁ ≤ s ∧ s₂ ≤ s ∧ p₁ - s₁ ≤ p - s ∧ p₂ - s₂ ≤ p - s ∧
    ∀ q t : Nat, t ≤ q → s₁ ≤ t → s₂ ≤ t → p₁ - s₁ ≤ q - t → p₂ - s₂ ≤ q - t →
      s ≤ t ∧ p - s ≤ q - t ∧ p ≤ q := by
  simp only [mergeDecimal] at h
  split at h
  · rename_i fits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    cases h
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    intros
    omega
  · contradiction

def mergeNumeric (integerName : Nat → Option String) (decimalName : String)
    (maxP maxS : Nat) (a b : NumericKind) : Option (String × List Nat) := do
  match a, b with
  | .signedInt w1, .signedInt w2 => return (← integerName (max w1 w2), [])
  | .signedInt w, .decimal p s | .decimal p s, .signedInt w =>
    let d ← signedIntDigits w
    let (p', s') ← mergeDecimal maxP maxS d 0 p s
    return (decimalName, [p', s'])
  | .decimal p1 s1, .decimal p2 s2 =>
    let (p, s) ← mergeDecimal maxP maxS p1 s1 p2 s2
    return (decimalName, [p, s])

structure NumericSyntax where
  classify : String → List Nat → Option NumericKind
  integerName : Nat → Option String := fun _ => none
  common : String → String → NumericKind → NumericKind → Option (String × List Nat)

structure StorageCatalog where
  storage : String → List Nat → Option Grid
  numeric : Option NumericSyntax := none

/-! ## Generic analytical type profile -/

namespace Analytical
open Storage

def numeric : String → List Nat → Option NumericKind
  | "TINYINT", [] | "INT1", [] => some (.signedInt 8)
  | "SMALLINT", [] | "INT2", [] | "SHORT", [] => some (.signedInt 16)
  | "INT", [] | "INTEGER", [] | "INT4", [] => some (.signedInt 32)
  | "BIGINT", [] | "INT8", [] | "LONG", [] => some (.signedInt 64)
  | "HUGEINT", [] | "INT128", [] => some (.signedInt 128)
  | "DECIMAL", [] | "NUMERIC", [] => some (.decimal 18 3)
  | "DECIMAL", [p] | "NUMERIC", [p] => fixedKind p 0 38 38
  | "DECIMAL", [p, s] | "NUMERIC", [p, s] => fixedKind p s 38 38
  | _, _ => none

def storage : String → List Nat → Option Grid
  | "BOOLEAN", [] | "BOOL", [] => some boolean
  | "UTINYINT", [] => some (unsigned 8) | "USMALLINT", [] => some (unsigned 16)
  | "UINTEGER", [] | "UINT", [] => some (unsigned 32) | "UBIGINT", [] => some (unsigned 64)
  | "UHUGEINT", [] | "UINT128", [] => some (unsigned 128)
  | "VARCHAR", [] | "TEXT", [] | "STRING", [] => some (text portableLength)
  | "VARCHAR", [n] => bounded text n
  | "BLOB", [] | "BYTEA", [] | "BINARY", [] => some (bytes portableLength)
  | "DATE", [] => some (temporal .date 0)
  | "TIME", [] => some (temporal .interval 6)
  | "TIMESTAMP_S", [] => some (temporal .timestamp 0)
  | "TIMESTAMP_MS", [] => some (temporal .timestamp 3)
  | "TIMESTAMP", [] => some (temporal .timestamp 6)
  | "TIMESTAMP_NS", [] => some (temporal .timestamp 9)
  | "TIMESTAMPTZ", [] | "TIMESTAMP WITH TIME ZONE", [] => some (temporal .timestamp 6)
  | "TIMESTAMPTZ_NS", [] => some (temporal .timestamp 9)
  | name, args => (numeric name args).map NumericKind.grid

private def integerName : Nat → Option String
  | 8 => some "TINYINT" | 16 => some "SMALLINT" | 32 => some "INTEGER"
  | 64 => some "BIGINT" | 128 => some "HUGEINT" | _ => none

def coercions : NumericSyntax where
  classify := numeric
  integerName := integerName
  common := fun _ _ => mergeNumeric integerName "DECIMAL" 38 38

end Analytical

/-! ## Restriction contracts -/

structure Assumptions where
  range : Bool := false
  nonNull : Bool := false
  deriving DecidableEq, Repr, Hashable

def restrict (src dst : Column) (flags : Assumptions) : Column :=
  let g :=
    if flags.range && src.grid.base == .number && dst.grid.base == .number &&
       src.grid.radix == dst.grid.radix then
      { src.grid with lo := max src.grid.lo dst.grid.lo, hi := min src.grid.hi dst.grid.hi }
    else src.grid
  ⟨g, src.nullable && !flags.nonNull⟩

theorem restrict_subset (src dst : Column) (flags : Assumptions) (x : Cell)
    (hx : (restrict src dst flags).accepts x) : src.accepts x := by
  unfold restrict at hx
  dsimp only at hx
  cases x with
  | scalar a =>
    cases a with
    | null =>
      simp only [Column.accepts, Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
      exact hx.1
    | num q =>
      simp only [Column.accepts] at hx ⊢
      split at hx
      · obtain ⟨hb, n, hq, hcont⟩ := hx
        exact ⟨hb, n, hq,
          ⟨Int.le_trans (Int.le_max_left _ _) hcont.1,
           Int.le_trans hcont.2 (Int.min_le_left _ _)⟩⟩
      · exact hx
    | bool _ =>
      simp only [Column.accepts] at hx ⊢
      split at hx <;> exact hx
    | text _ | binary _ | date _ | timestamp _ | interval _ =>
      simp only [Column.accepts] at hx ⊢
      split at hx
      · exact ⟨hx.1, Int.le_trans (Int.le_max_left _ _) hx.2.1,
                     Int.le_trans hx.2.2 (Int.min_le_left _ _)⟩
      · exact hx
  | _ => exact False.elim hx

/-! ## Directly composable `SummonDB.DAG.Scalar` / `DAG.Rule` -/

/-- Eliminates redundant `Builtin.cast t` wrapping a `Builtin.cast t` (idempotent cast)
and collapses `Builtin.cast t` over literals that already conform to `t`. -/
def castElimExpr : Expr → Expr
  | .call (.cast t) (.lit v) _ =>
    if t.accepts v then .lit v else .call (.cast t) (.lit v) (.lit .null)
  | .call (.cast t) (.call (.cast u) x y) _ =>
    if t == u then .call (.cast t) x y else .call (.cast t) (.call (.cast u) x y) (.lit .null)
  | e => e

theorem castElimExpr_sound (r : Row) (e : Expr) :
    (castElimExpr e).eval r = e.eval r := by
  cases e with
  | call op a b =>
    cases op with
    | cast t =>
      cases a with
      | lit v =>
        simp only [castElimExpr]
        split
        · next h => simp [Expr.eval, Builtin.eval, Builtin.result, Builtin.raw, DataType.checked, h]
        · rfl
      | call op2 x y =>
        cases op2 with
        | cast u =>
          simp only [castElimExpr]
          split
          · next h =>
            have htu : t = u := beq_iff_eq.mp h
            subst htu
            simp only [Expr.eval, Builtin.eval, Builtin.result, Builtin.raw, DataType.checked]
            by_cases ha : t.accepts (x.eval r) = true
            · simp [ha]
            · simp only [ha, Bool.false_eq_true, ite_false]
              have hnull : t.accepts Cell.null = true := by simp [DataType.accepts, Cell.null]
              simp [hnull]
          · rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

def dialectCastElimScalar : DAG.Scalar where
  expr := castElimExpr
  expr_sound := castElimExpr_sound

def dialectCastElimRule : DAG.Rule :=
  .ofScalar
    ⟨"dialect.cast-elim", "scalar", DAG.cleanupPhases, 12, fun _ => true⟩
    dialectCastElimScalar

end SummonDB.Dialects.Types
