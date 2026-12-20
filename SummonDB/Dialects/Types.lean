import Mathlib.Algebra.Order.Field.Rat
import SummonDB.IR.Types.Schema
import SummonDB.IR.Types.Row
import SummonDB.Rewrite.Registry.Core

/-!
# Multi-Dialect Type Profiles & Exact Promotion Contracts

Ported and adapted from `cypher-lean`:
- `CypherLean/Database/Types/{Domain,Storage,Binding,Promotion}.lean`
- `CypherLean/Database/{BigQuery,Databricks,Flink,MySQL,Postgres,Snowflake,Analytical}/Types.lean`
- `CypherLean/Conversion/Types/{Profiles,Contracts,Coercion}.lean`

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

def bigNumericScale : Nat := 38
def bigNumericGrid : Grid := { signed 256 with radix := 10 ^ 38 }

def isBigNumericName (name : String) : Bool :=
  name == "BIGNUMERIC" || name == "BIGDECIMAL"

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
  | bigNumeric
  deriving DecidableEq, Repr, Hashable

def NumericKind.grid : NumericKind → Grid
  | .signedInt bits => signed bits
  | .decimal p s => Types.decimal p s
  | .bigNumeric => bigNumericGrid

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
  | _, _ => none

structure NumericSyntax where
  classify : String → List Nat → Option NumericKind
  integerName : Nat → Option String := fun _ => none
  common : String → String → NumericKind → NumericKind → Option (String × List Nat)

structure StorageCatalog where
  storage : String → List Nat → Option Grid
  numeric : Option NumericSyntax := none

/-! ## All 7 engine profiles -/

namespace BigQuery
open Storage

def numeric : String → List Nat → Option NumericKind
  | "INT64", [] | "INTEGER", [] | "INT", [] | "BIGINT", [] => some (.signedInt 64)
  | "NUMERIC", [] | "DECIMAL", [] => some (.decimal 38 9)
  | "NUMERIC", [p] | "DECIMAL", [p] => fixedKind p 0 29 9
  | "NUMERIC", [p, s] | "DECIMAL", [p, s] => fixedKind p s (29 + s) 9
  | "BIGNUMERIC", [] | "BIGDECIMAL", [] => some .bigNumeric
  | "BIGNUMERIC", [p] | "BIGDECIMAL", [p] => fixedKind p 0 38 bigNumericScale
  | "BIGNUMERIC", [p, s] | "BIGDECIMAL", [p, s] => fixedKind p s (38 + s) bigNumericScale
  | _, _ => none

def storage : String → List Nat → Option Grid
  | "BOOL", [] | "BOOLEAN", [] => some boolean
  | "STRING", [] => some (text portableLength)
  | "STRING", [n] => bounded text n
  | "BYTES", [] => some (bytes portableLength)
  | "BYTES", [n] => bounded bytes n
  | "DATE", [] => some (temporal .date 0)
  | "TIME", [] => some (temporal .interval 6)
  | "DATETIME", [] => some (temporal .timestamp 6)
  | "TIMESTAMP", [] => some (temporal .timestamp 6)
  | name, args => (numeric name args).map NumericKind.grid

def coercions : NumericSyntax where
  classify := numeric
  integerName | 64 => some "INT64" | _ => none
  common := fun a b ka kb =>
    if isBigNumericName a || isBigNumericName b then some ("BIGNUMERIC", [])
    else match ka, kb with
      | .signedInt _, .signedInt _ => some ("INT64", [])
      | _, _ => some ("NUMERIC", [])

end BigQuery

namespace Databricks
open Storage

def storage : String → List Nat → Option Grid
  | "BOOLEAN", [] => some boolean
  | "TINYINT", [] | "BYTE", [] => some (signed 8)
  | "SMALLINT", [] | "SHORT", [] => some (signed 16)
  | "INT", [] | "INTEGER", [] => some (signed 32)
  | "BIGINT", [] | "LONG", [] => some (signed 64)
  | "DECIMAL", [] => some (decimal 10 0)
  | "DECIMAL", [p] => fixed p 0 38 38
  | "DECIMAL", [p, s] => fixed p s 38 38
  | "STRING", [] => some (text portableLength)
  | "BINARY", [] => some (bytes portableLength)
  | "DATE", [] => some (temporal .date 0)
  | "TIMESTAMP_NTZ", [] => some (temporal .timestamp 6)
  | _, _ => none

end Databricks

namespace Flink
open Storage

def numeric : String → List Nat → Option NumericKind
  | "TINYINT", [] => some (.signedInt 8)
  | "SMALLINT", [] => some (.signedInt 16)
  | "INT", [] | "INTEGER", [] => some (.signedInt 32)
  | "BIGINT", [] => some (.signedInt 64)
  | "DECIMAL", [] => some (.decimal 10 0)
  | "DECIMAL", [p] => fixedKind p 0 38 38
  | "DECIMAL", [p, s] => fixedKind p s 38 38
  | _, _ => none

def storage : String → List Nat → Option Grid
  | "BOOLEAN", [] => some boolean
  | "STRING", [] => some (text portableLength)
  | "BYTES", [] => some (bytes portableLength)
  | "VARCHAR", [n] => bounded text n
  | "VARBINARY", [n] => bounded bytes n
  | "DATE", [] => some (temporal .date 0)
  | "TIME", [] | "TIME", [0] => some (temporal .interval 0)
  | "TIMESTAMP", [p] => fractionalMax 9 .timestamp p
  | "TIMESTAMP_LTZ", [p] => fractionalMax 9 .timestamp p
  | name, args => (numeric name args).map NumericKind.grid

private def integerName : Nat → Option String
  | 8 => some "TINYINT" | 16 => some "SMALLINT" | 32 => some "INT" | 64 => some "BIGINT" | _ => none

def coercions : NumericSyntax where
  classify := numeric
  integerName := integerName
  common := fun _ _ => mergeNumeric integerName "DECIMAL" 38 38

end Flink

namespace MySQL
open Storage

def storage : String → List Nat → Option Grid
  | "BOOLEAN", [] | "BOOL", [] => some boolean
  | "TINYINT", [] => some (signed 8) | "TINYINT UNSIGNED", [] => some (unsigned 8)
  | "SMALLINT", [] => some (signed 16) | "SMALLINT UNSIGNED", [] => some (unsigned 16)
  | "MEDIUMINT", [] => some (signed 24) | "MEDIUMINT UNSIGNED", [] => some (unsigned 24)
  | "INT", [] | "INTEGER", [] => some (signed 32)
  | "INT UNSIGNED", [] | "INTEGER UNSIGNED", [] => some (unsigned 32)
  | "BIGINT", [] => some (signed 64) | "BIGINT UNSIGNED", [] => some (unsigned 64)
  | "DECIMAL", [] | "NUMERIC", [] => some (decimal 10 0)
  | "DECIMAL", [p] | "NUMERIC", [p] => fixed p 0 65 30
  | "DECIMAL", [p, s] | "NUMERIC", [p, s] => fixed p s 65 30
  | "VARCHAR", [n] | "CHAR", [n] => bounded text n
  | "TINYTEXT", [] => some (text 255) | "TEXT", [] => some (text 65535)
  | "MEDIUMTEXT", [] | "LONGTEXT", [] => some (text portableLength)
  | "VARBINARY", [n] | "BINARY", [n] => bounded bytes n
  | "TINYBLOB", [] => some (bytes 255) | "BLOB", [] => some (bytes 65535)
  | "MEDIUMBLOB", [] | "LONGBLOB", [] => some (bytes portableLength)
  | "DATE", [] => some (temporal .date 0)
  | "TIME", [] => some (temporal .interval 0) | "TIME", [p] => fractionalMax 6 .interval p
  | "DATETIME", [] => some (temporal .timestamp 0) | "DATETIME", [p] => fractionalMax 6 .timestamp p
  | "TIMESTAMP", [] => some (temporal .timestamp 0) | "TIMESTAMP", [p] => fractionalMax 6 .timestamp p
  | _, _ => none

end MySQL

namespace Postgres
open Storage

def numeric : String → List Nat → Option NumericKind
  | "SMALLINT", [] | "INT2", [] => some (.signedInt 16)
  | "INTEGER", [] | "INT", [] | "INT4", [] => some (.signedInt 32)
  | "BIGINT", [] | "INT8", [] => some (.signedInt 64)
  | "NUMERIC", [p] | "DECIMAL", [p] => fixedKind p 0 65 38
  | "NUMERIC", [p, s] | "DECIMAL", [p, s] => fixedKind p s 65 38
  | _, _ => none

def storage : String → List Nat → Option Grid
  | "BOOLEAN", [] | "BOOL", [] => some boolean
  | "TEXT", [] | "VARCHAR", [] | "CHARACTER VARYING", [] => some (text portableLength)
  | "VARCHAR", [n] | "CHARACTER VARYING", [n] | "CHAR", [n] | "CHARACTER", [n] => bounded text n
  | "BYTEA", [] => some (bytes portableLength)
  | "DATE", [] => some (temporal .date 0)
  | "TIME", [] | "TIME WITHOUT TIME ZONE", [] => some (temporal .interval 6)
  | "TIME", [p] => fractionalMax 6 .interval p
  | "TIMESTAMP", [] | "TIMESTAMP WITHOUT TIME ZONE", [] => some (temporal .timestamp 6)
  | "TIMESTAMP", [p] => fractionalMax 6 .timestamp p
  | "TIMESTAMPTZ", [] | "TIMESTAMP WITH TIME ZONE", [] => some (temporal .timestamp 6)
  | "TIMESTAMPTZ", [p] => fractionalMax 6 .timestamp p
  | name, args => (numeric name args).map NumericKind.grid

end Postgres

namespace Snowflake
open Storage

def numeric : String → List Nat → Option NumericKind
  | "NUMBER", [] | "DECIMAL", [] | "NUMERIC", [] | "INT", [] | "BIGINT", []
  | "INTEGER", [] | "SMALLINT", [] | "TINYINT", [] => some (.decimal 38 0)
  | "NUMBER", [p] | "DECIMAL", [p] | "NUMERIC", [p] => fixedKind p 0 38 37
  | "NUMBER", [p, s] | "DECIMAL", [p, s] | "NUMERIC", [p, s] => fixedKind p s 38 37
  | _, _ => none

def storage : String → List Nat → Option Grid
  | "BOOLEAN", [] => some boolean
  | "VARCHAR", [] | "STRING", [] => some (text portableLength)
  | "VARCHAR", [n] => bounded text n
  | "BINARY", [] => some (bytes portableLength)
  | "BINARY", [n] => bounded bytes n
  | "DATE", [] => some (temporal .date 0)
  | "TIME", [p] => fractionalMax 9 .interval p
  | "TIMESTAMP_NTZ", [p] => fractionalMax 9 .timestamp p
  | "TIMESTAMP_LTZ", [p] => fractionalMax 9 .timestamp p
  | name, args => (numeric name args).map NumericKind.grid

def coercions : NumericSyntax where
  classify := numeric
  common
    | _, _, .decimal p₁ s₁, .decimal p₂ s₂ => do
      let (p, s) ← mergeDecimal 38 37 p₁ s₁ p₂ s₂
      return ("NUMBER", [p, s])
    | _, _, _, _ => none

end Snowflake

namespace Analytical
open Storage

inductive Version where
  | v1_0_0 | v1_2 | v2_0_1
  deriving DecidableEq, Repr, Hashable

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

def storage (version : Version) : String → List Nat → Option Grid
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
  | "TIMESTAMPTZ_NS", [] => if version != .v1_0_0 then some (temporal .timestamp 9) else none
  | name, args => (numeric name args).map NumericKind.grid

private def integerName : Nat → Option String
  | 8 => some "TINYINT" | 16 => some "SMALLINT" | 32 => some "INTEGER"
  | 64 => some "BIGINT" | 128 => some "HUGEINT" | _ => none

def coercions : NumericSyntax where
  classify := numeric
  integerName := integerName
  common := fun _ _ => mergeNumeric integerName "DECIMAL" 38 38

end Analytical

/-! ## Unified engine registry, declarations, and restriction contracts -/

inductive Engine where
  | bigquery | databricks | flink | mysql | postgres | snowflake | analytical
  deriving DecidableEq, Repr, Hashable

inductive EngineVersion where
  | flink_1_20 | flink_2_2_1
  | bigquery_2026_12
  | snowflake_docs_2026_12_13
  | analytical_1_0_0 | analytical_1_2 | analytical_2_0_1
  | postgres_14 | postgres_16 | postgres_17
  | mysql_8_0 | mysql_8_4
  | databricks_sql_v1
  deriving DecidableEq, Repr, Hashable

def EngineVersion.engine : EngineVersion → Engine
  | .flink_1_20 | .flink_2_2_1 => .flink
  | .bigquery_2026_12 => .bigquery
  | .snowflake_docs_2026_12_13 => .snowflake
  | .analytical_1_0_0 | .analytical_1_2 | .analytical_2_0_1 => .analytical
  | .postgres_14 | .postgres_16 | .postgres_17 => .postgres
  | .mysql_8_0 | .mysql_8_4 => .mysql
  | .databricks_sql_v1 => .databricks

def EngineVersion.label : EngineVersion → String
  | .flink_1_20 => "flink@1.20" | .flink_2_2_1 => "flink@2.2.1"
  | .bigquery_2026_12 => "bigquery@2026-12"
  | .snowflake_docs_2026_12_13 => "snowflake@docs-2026-12-13"
  | .analytical_1_0_0 => "analytical@1.0.0" | .analytical_1_2 => "analytical@1.2" | .analytical_2_0_1 => "analytical@2.0.1"
  | .postgres_14 => "postgres@14" | .postgres_16 => "postgres@16" | .postgres_17 => "postgres@17"
  | .mysql_8_0 => "mysql@8.0" | .mysql_8_4 => "mysql@8.4"
  | .databricks_sql_v1 => "databricks@sql-v1"

def Engine.defaultVersion : Engine → EngineVersion
  | .flink => .flink_2_2_1 | .bigquery => .bigquery_2026_12
  | .snowflake => .snowflake_docs_2026_12_13 | .analytical => .analytical_2_0_1
  | .postgres => .postgres_16 | .mysql => .mysql_8_4 | .databricks => .databricks_sql_v1

def engine? (raw : String) : Option Engine :=
  match raw.trim.toLower with
  | "flink" => some .flink | "bigquery" | "bq" => some .bigquery
  | "snowflake" => some .snowflake | "analytical" => some .analytical
  | "postgres" | "postgresql" | "pg" => some .postgres
  | "mysql" => some .mysql | "databricks" => some .databricks
  | _ => none

def engineVersion? (raw : String) : Option EngineVersion :=
  match raw.trim.toLower.splitOn "@" with
  | [eng] => (engine? eng).map Engine.defaultVersion
  | [eng, ver] =>
    match engine? eng, ver with
    | some .flink, "1.20" => some .flink_1_20
    | some .flink, "2.2.1" | some .flink, "2.2" => some .flink_2_2_1
    | some .bigquery, "2026-12" | some .bigquery, "latest" => some .bigquery_2026_12
    | some .snowflake, "docs-2026-12-13" | some .snowflake, "latest" => some .snowflake_docs_2026_12_13
    | some .analytical, "1.0" | some .analytical, "1.0.0" => some .analytical_1_0_0
    | some .analytical, "1.2" | some .analytical, "1.2.0" => some .analytical_1_2
    | some .analytical, "2.0" | some .analytical, "2.0.1" => some .analytical_2_0_1
    | some .postgres, "14" => some .postgres_14 | some .postgres, "16" => some .postgres_16
    | some .postgres, "17" => some .postgres_17
    | some .mysql, "8.0" => some .mysql_8_0 | some .mysql, "8.4" => some .mysql_8_4
    | some .databricks, "sql-v1" => some .databricks_sql_v1
    | _, _ => none
  | _ => none

def catalog : EngineVersion → StorageCatalog
  | .flink_1_20 | .flink_2_2_1 => ⟨Flink.storage, some Flink.coercions⟩
  | .bigquery_2026_12 => ⟨BigQuery.storage, some BigQuery.coercions⟩
  | .snowflake_docs_2026_12_13 => ⟨Snowflake.storage, some Snowflake.coercions⟩
  | .analytical_1_0_0 => ⟨Analytical.storage .v1_0_0, some Analytical.coercions⟩
  | .analytical_1_2 => ⟨Analytical.storage .v1_2, some Analytical.coercions⟩
  | .analytical_2_0_1 => ⟨Analytical.storage .v2_0_1, some Analytical.coercions⟩
  | .postgres_14 | .postgres_16 | .postgres_17 => ⟨Postgres.storage, none⟩
  | .mysql_8_0 | .mysql_8_4 => ⟨MySQL.storage, none⟩
  | .databricks_sql_v1 => ⟨Databricks.storage, none⟩

def resolveVersion (ev : EngineVersion) : String → List Nat → Option Grid := (catalog ev).storage
def resolve (e : Engine) : String → List Nat → Option Grid := resolveVersion e.defaultVersion

structure Declaration where
  engine : Engine
  name : String
  args : List Nat := []
  nullable : Bool := true
  version : Option EngineVersion := none
  deriving Repr, DecidableEq, Hashable

def Declaration.effectiveVersion (d : Declaration) : EngineVersion :=
  d.version.getD d.engine.defaultVersion

def Declaration.column (d : Declaration) : Option Column :=
  if d.effectiveVersion.engine = d.engine then
    (resolveVersion d.effectiveVersion d.name d.args).map fun g => ⟨g, d.nullable⟩
  else none

def Declaration.toDataType (d : Declaration) : Option DataType :=
  d.column.map Column.toDataType

def classify (d : Declaration) : Option NumericKind := do
  guard (d.effectiveVersion.engine == d.engine)
  let rules ← (catalog d.effectiveVersion).numeric
  rules.classify d.name d.args

def commonTypeSpec (a b : Declaration) : Option (String × List Nat) := do
  guard (a.engine == b.engine && a.effectiveVersion == b.effectiveVersion)
  let rules ← (catalog a.effectiveVersion).numeric
  rules.common a.name b.name (← classify a) (← classify b)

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

/-- Check exact widenability between two dialect declarations. -/
def check (src dst : Declaration) : Bool :=
  match src.column, dst.column with
  | some a, some b => Evidence.check a b
  | _, _ => false

theorem check_sound {src dst : Declaration} (h : check src dst = true)
    {a b : Column} (hs : src.column = some a) (ht : dst.column = some b)
    (x : Cell) (hx : a.accepts x) :
    b.accepts x ∧ b.toDataType.accepts x = true := by
  unfold check at h
  rw [hs, ht] at h
  have hev : Evidence a b (Int.ofNat (b.grid.radix / a.grid.radix)) := of_decide_eq_true h
  have hb := hev.sound x hx
  exact ⟨hb, Column.accepts_implies_dataType hb⟩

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

/-! ## Cross-dialect profile sanity theorems -/

theorem analytical_timestamptz_ns_versioned :
    resolveVersion .analytical_1_0_0 "TIMESTAMPTZ_NS" [] = none ∧
    resolveVersion .analytical_1_2 "TIMESTAMPTZ_NS" [] = some (temporal .timestamp 9) ∧
    resolveVersion .analytical_2_0_1 "TIMESTAMPTZ_NS" [] = some (temporal .timestamp 9) := by
  decide

theorem bigquery_numeric_default :
    resolve .bigquery "NUMERIC" [] = some (decimal 38 9) := by
  unfold resolve Engine.defaultVersion resolveVersion catalog BigQuery.storage BigQuery.numeric NumericKind.grid
  rfl

theorem snowflake_int_is_number38 :
    resolve .snowflake "BIGINT" [] = some (decimal 38 0) := by
  unfold resolve Engine.defaultVersion resolveVersion catalog Snowflake.storage Snowflake.numeric NumericKind.grid
  rfl

theorem flink_decimal_default :
    resolve .flink "DECIMAL" [] = some (decimal 10 0) := by
  unfold resolve Engine.defaultVersion resolveVersion catalog Flink.storage Flink.numeric NumericKind.grid
  rfl

theorem mysql_unsigned_bigint :
    resolve .mysql "BIGINT UNSIGNED" [] = some (unsigned 64) := by
  decide

theorem postgres_numeric_exact :
    resolve .postgres "NUMERIC" [18, 4] = some (decimal 18 4) := by
  unfold resolve Engine.defaultVersion resolveVersion catalog Postgres.storage Postgres.numeric
    Storage.fixedKind NumericKind.grid
  rfl

theorem databricks_long_is_int64 :
    resolve .databricks "LONG" [] = some (signed 64) := by
  decide

end SummonDB.Dialects.Types
