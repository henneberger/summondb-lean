import SummonDB.IR.Types.Schema

/-!
# Exact Logical Type System

Models exact SQL logical types directly in `SummonDB.IR.Types`:
- Signed integers: `TINYINT` (i8), `SMALLINT` (i16), `INTEGER` (i32), `BIGINT` (i64), `HUGEINT` (i128)
- Unsigned integers: `UTINYINT` (u8), `USMALLINT` (u16), `UINTEGER` (u32), `UBIGINT` (u64), `UHUGEINT` (u128)
- Exact fixed-point decimals: `DECIMAL(width, scale)` (width 1..38, backed by i16/i32/i64/i128)
- IEEE 754 floating point: `FLOAT` (f32), `DOUBLE` (f64)
- Scalar: `SQLNULL`, `BOOLEAN`, `VARCHAR`, `BLOB`, `UUID`, `DATE`, `TIME`, `TIMESTAMP`, `TIMESTAMPTZ`, `INTERVAL`
- Nested: `LIST(T)`, `ARRAY(T, len)`, `MAP(K, V)`, `STRUCT(fields)`

Provides fixed vector byte widths, integer/decimal bounds, lossless-cast
predicates, implicit `promote` (max logical type), and projection into `SummonDB.DataType`.
-/

namespace SummonDB

inductive PrimitiveType where
  | sqlNull
  | boolean
  | tinyint
  | smallint
  | integer
  | bigint
  | hugeint
  | utinyint
  | usmallint
  | uinteger
  | ubigint
  | uhugeint
  | float
  | double
  | decimal (width scale : Nat)
  | varchar
  | blob
  | uuid
  | date
  | time
  | timestamp
  | timestamptz
  | interval
  deriving Repr, DecidableEq, Hashable

inductive LogicalType where
  | prim (p : PrimitiveType)
  | list (elem : LogicalType)
  | array (elem : LogicalType) (len : Nat)
  | map (key val : LogicalType)
  | struct (fields : List (String × LogicalType))
  deriving Repr, Hashable

namespace PrimitiveType

/-- Fixed physical byte width in columnar vectors (`none` for variable-width types). -/
def byteWidth : PrimitiveType → Option Nat
  | .sqlNull => some 0
  | .boolean | .tinyint | .utinyint => some 1
  | .smallint | .usmallint => some 2
  | .integer | .uinteger | .float | .date => some 4
  | .bigint | .ubigint | .double | .time | .timestamp | .timestamptz => some 8
  | .hugeint | .uhugeint | .uuid | .interval => some 16
  | .decimal w _ =>
    if w ≤ 4 then some 2
    else if w ≤ 9 then some 4
    else if w ≤ 18 then some 8
    else if w ≤ 38 then some 16
    else none
  | .varchar | .blob => none

/-- Exact closed integer range `[lo, hi]` for signed and unsigned integer types. -/
def intBounds? : PrimitiveType → Option (Int × Int)
  | .tinyint => some (-(2 ^ 7), 2 ^ 7 - 1)
  | .smallint => some (-(2 ^ 15), 2 ^ 15 - 1)
  | .integer => some (-(2 ^ 31), 2 ^ 31 - 1)
  | .bigint => some (-(2 ^ 63), 2 ^ 63 - 1)
  | .hugeint => some (-(2 ^ 127), 2 ^ 127 - 1)
  | .utinyint => some (0, 2 ^ 8 - 1)
  | .usmallint => some (0, 2 ^ 16 - 1)
  | .uinteger => some (0, 2 ^ 32 - 1)
  | .ubigint => some (0, 2 ^ 64 - 1)
  | .uhugeint => some (0, 2 ^ 128 - 1)
  | _ => none

/-- Exact unscaled range `[lo, hi]` and `scale` for `DECIMAL(width, scale)`. -/
def decimalBounds? : PrimitiveType → Option (Int × Int × Nat)
  | .decimal w s =>
    if 1 ≤ w ∧ w ≤ 38 ∧ s ≤ w then
      let lim : Int := 10 ^ w - 1
      some (-lim, lim, s)
    else none
  | _ => none

/-- Integer bit width and signedness (`some (bits, isSigned)`). -/
def intSpec? : PrimitiveType → Option (Nat × Bool)
  | .tinyint => some (8, true)
  | .smallint => some (16, true)
  | .integer => some (32, true)
  | .bigint => some (64, true)
  | .hugeint => some (128, true)
  | .utinyint => some (8, false)
  | .usmallint => some (16, false)
  | .uinteger => some (32, false)
  | .ubigint => some (64, false)
  | .uhugeint => some (128, false)
  | _ => none

def isNumeric : PrimitiveType → Bool
  | .tinyint | .smallint | .integer | .bigint | .hugeint
  | .utinyint | .usmallint | .uinteger | .ubigint | .uhugeint
  | .float | .double | .decimal _ _ => true
  | _ => false

def isIntegral : PrimitiveType → Bool
  | .tinyint | .smallint | .integer | .bigint | .hugeint
  | .utinyint | .usmallint | .uinteger | .ubigint | .uhugeint => true
  | _ => false

/-- Project a primitive type into `SummonDB.ScalarType`. -/
def toScalarType : PrimitiveType → ScalarType
  | .sqlNull => .null
  | .boolean => .boolean
  | .tinyint | .smallint | .integer | .bigint | .hugeint
  | .utinyint | .usmallint | .uinteger | .ubigint | .uhugeint
  | .float | .double | .decimal _ _ => .number
  | .varchar | .uuid => .text
  | .blob => .binary
  | .date => .date
  | .time | .timestamp | .timestamptz => .timestamp
  | .interval => .interval

/-- Exact lossless widening cast between primitive types (preserves all values and ordering
    without overflow, truncation, or rounding loss). -/
def isLosslessCast (src dst : PrimitiveType) : Bool :=
  if src == dst then true
  else if src == .sqlNull then true
  else match src.intBounds?, dst.intBounds? with
  | some (lo1, hi1), some (lo2, hi2) => decide (lo2 ≤ lo1 ∧ hi1 ≤ hi2)
  | some (lo1, hi1), none =>
    match dst with
    | .decimal w s =>
      if 1 ≤ w ∧ w ≤ 38 ∧ s ≤ w then
        let maxInt : Int := 10 ^ (w - s) - 1
        decide (-maxInt ≤ lo1 ∧ hi1 ≤ maxInt)
      else false
    | .float => match src with | .tinyint | .utinyint | .smallint | .usmallint => true | _ => false
    | .double => match src with
      | .tinyint | .utinyint | .smallint | .usmallint | .integer | .uinteger => true
      | _ => false
    | _ => false
  | none, _ =>
    match src, dst with
    | .float, .double => true
    | .decimal w1 s1, .decimal w2 s2 =>
      decide (1 ≤ w1 ∧ w1 ≤ 38 ∧ s1 ≤ w1 ∧ 1 ≤ w2 ∧ w2 ≤ 38 ∧ s2 ≤ w2 ∧
        s1 ≤ s2 ∧ w1 - s1 ≤ w2 - s2)
    | .date, .timestamp | .date, .timestamptz => true
    | _, _ => false

theorem isLosslessCast_refl (t : PrimitiveType) : t.isLosslessCast t = true := by
  unfold isLosslessCast
  simp

private def signedForBits : Nat → PrimitiveType
  | 8 => .tinyint
  | 16 => .smallint
  | 32 => .integer
  | 64 => .bigint
  | _ => .hugeint

private def unsignedForBits : Nat → PrimitiveType
  | 8 => .utinyint
  | 16 => .usmallint
  | 32 => .uinteger
  | 64 => .ubigint
  | _ => .uhugeint

/-- Implicit type promotion (max logical type) for binary operations and `UNION`. -/
def promote (a b : PrimitiveType) : Option PrimitiveType :=
  if a == b then some a
  else if a == .sqlNull then some b
  else if b == .sqlNull then some a
  else if a == .double then if b.isNumeric then some .double else none
  else if b == .double then if a.isNumeric then some .double else none
  else if a == .float then
    if b.isNumeric then
      match b with
      | .tinyint | .utinyint | .smallint | .usmallint => some .float
      | _ => some .double
    else none
  else if b == .float then
    if a.isNumeric then
      match a with
      | .tinyint | .utinyint | .smallint | .usmallint => some .float
      | _ => some .double
    else none
  else match a, b with
  | .decimal w1 s1, .decimal w2 s2 =>
    let s := max s1 s2
    let w := max (w1 - s1) (w2 - s2) + s
    if w ≤ 38 then some (.decimal w s) else some .double
  | .decimal w s, t | t, .decimal w s =>
    match t.intSpec? with
    | some (bits, _) =>
      let intDigits :=
        if bits ≤ 8 then 3 else if bits ≤ 16 then 5
        else if bits ≤ 32 then 10 else if bits ≤ 64 then 19 else 38
      let w' := max (w - s) intDigits + s
      if w' ≤ 38 then some (.decimal w' s) else some .double
    | none => none
  | .date, .timestamp | .timestamp, .date => some .timestamp
  | .date, .timestamptz | .timestamptz, .date => some .timestamptz
  | .timestamp, .timestamptz | .timestamptz, .timestamp => some .timestamptz
  | _, _ =>
    match a.intSpec?, b.intSpec? with
    | some (ba, true), some (bb, true) => some (signedForBits (max ba bb))
    | some (ba, false), some (bb, false) => some (unsignedForBits (max ba bb))
    | some (bs, true), some (bu, false)
    | some (bu, false), some (bs, true) =>
      let need := max bs (bu * 2)
      if need ≤ 128 then some (signedForBits need) else some .double
    | _, _ => none

theorem promote_self (t : PrimitiveType) : t.promote t = some t := by
  unfold promote
  simp

end PrimitiveType

namespace LogicalType

mutual
def beq : LogicalType → LogicalType → Bool
  | .prim a, .prim b => a == b
  | .list e1, .list e2 => beq e1 e2
  | .array e1 n1, .array e2 n2 => beq e1 e2 && n1 == n2
  | .map k1 v1, .map k2 v2 => beq k1 k2 && beq v1 v2
  | .struct fs1, .struct fs2 => beqFields fs1 fs2
  | _, _ => false

def beqFields : List (String × LogicalType) → List (String × LogicalType) → Bool
  | [], [] => true
  | (n1, t1) :: r1, (n2, t2) :: r2 => n1 == n2 && beq t1 t2 && beqFields r1 r2
  | _, _ => false
end

instance : BEq LogicalType := ⟨beq⟩

mutual
theorem beq_self : ∀ (t : LogicalType), beq t t = true
  | .prim _ => by simp [beq]
  | .list e => beq_self e
  | .array e _ => by simp [beq, beq_self e]
  | .map k v => by simp [beq, beq_self k, beq_self v]
  | .struct fs => beqFields_self fs

theorem beqFields_self : ∀ (fs : List (String × LogicalType)), beqFields fs fs = true
  | [] => rfl
  | (_, t) :: r => by simp [beqFields, beq_self t, beqFields_self r]
end

/-- Fixed physical byte width in columnar vectors (`none` for variable-width types). -/
def byteWidth : LogicalType → Option Nat
  | .prim p => p.byteWidth
  | .array elem len => (byteWidth elem).map (· * len)
  | .list _ | .map _ _ | .struct _ => none

/-- Project a `LogicalType` into `SummonDB.ScalarType`. -/
def toScalarType : LogicalType → ScalarType
  | .prim p => p.toScalarType
  | .list _ | .array _ _ | .map _ _ | .struct _ => .text

/-- Project a `LogicalType` into the core `SummonDB.DataType`. -/
def toDataType : LogicalType → DataType
  | .prim p => .scalar p.toScalarType
  | .list e | .array e _ => .array e.toScalarType
  | .map k v => .map k.toScalarType v.toScalarType
  | .struct fs => .record (fs.map fun (n, t) => (n, t.toScalarType))

def isLosslessCast : LogicalType → LogicalType → Bool
  | .prim a, .prim b => a.isLosslessCast b
  | a, b => beq a b

theorem isLosslessCast_refl : ∀ (t : LogicalType), t.isLosslessCast t = true
  | .prim p => p.isLosslessCast_refl
  | .list e => beq_self (.list e)
  | .array e n => beq_self (.array e n)
  | .map k v => beq_self (.map k v)
  | .struct fs => beq_self (.struct fs)

def promote : LogicalType → LogicalType → Option LogicalType
  | .prim a, .prim b => (a.promote b).map .prim
  | a, b => if beq a b then some a else none

theorem promote_self : ∀ (t : LogicalType), t.promote t = some t
  | .prim p => by simp [promote, p.promote_self]
  | .list e => by simp [promote, beq_self]
  | .array e n => by simp [promote, beq_self]
  | .map k v => by simp [promote, beq_self]
  | .struct fs => by simp [promote, beq_self]

/-- A typed schema using exact `LogicalType` per column. -/
abbrev LogicalSchema := List LogicalType

/-- Project a `LogicalSchema` into the core `SummonDB.Schema`. -/
def toSchema (s : LogicalSchema) : Schema := s.map LogicalType.toDataType

end LogicalType
end SummonDB
