import SummonDB.IR.Types.Logical
import SummonDB.Cost.Operators.Resources

/-!
# Columnar Logical-Type Row Sizing

Bridges `SummonDB.IR.Types.Logical` (`PrimitiveType`, `LogicalType`, `LogicalSchema`)
into the cost model's `RowSizing` parameters:
- Fixed-width primitives, decimals, and fixed-length arrays use exact `LogicalType.byteWidth`.
- Variable-width scalars (`varchar`, `blob`, out-of-range decimals) fall back to `sz.rowBytes`.
- Variable-length containers (`list`, `map`) combine `sz.hashEntryBytes` header overhead with
  child element widths; `struct` sums its field widths.
- Provides `LogicalSchema.estimatedRowBytes` and `RowSizing.withLogicalSchema`, together
  with exactness, additivity, and monotonicity theorems.
-/

namespace SummonDB.Cost

mutual
/-- Estimate the columnar byte width of a `LogicalType` under `RowSizing` defaults.
    Matches `LogicalType.byteWidth` whenever the type has a fixed physical width. -/
def LogicalType.estimatedBytes (sz : RowSizing) : LogicalType → Nat
  | .prim p => p.byteWidth.getD sz.rowBytes
  | .list elem => sz.hashEntryBytes + LogicalType.estimatedBytes sz elem
  | .array elem len => LogicalType.estimatedBytes sz elem * len
  | .map key val =>
      sz.hashEntryBytes + LogicalType.estimatedBytes sz key + LogicalType.estimatedBytes sz val
  | .struct fields => LogicalType.estimatedFieldsBytes sz fields

/-- Sum estimated columnar byte widths across a list of struct fields. -/
def LogicalType.estimatedFieldsBytes (sz : RowSizing) : List (String × LogicalType) → Nat
  | [] => 0
  | (_, t) :: rest => LogicalType.estimatedBytes sz t + LogicalType.estimatedFieldsBytes sz rest
end

/-- Estimate total row byte width for a `LogicalSchema` by summing column widths. -/
def LogicalSchema.estimatedRowBytes (sz : RowSizing) (s : LogicalType.LogicalSchema) : Nat :=
  match s with
  | [] => 0
  | t :: rest => LogicalType.estimatedBytes sz t + LogicalSchema.estimatedRowBytes sz rest

/-- Specialize a `RowSizing` configuration with the estimated row byte width of a `LogicalSchema`. -/
def RowSizing.withLogicalSchema (sz : RowSizing) (s : LogicalType.LogicalSchema) : RowSizing :=
  { sz with rowBytes := LogicalSchema.estimatedRowBytes sz s }

/-! ### Exactness theorems for fixed-width types -/

theorem LogicalType.estimatedBytes_prim_fixed (sz : RowSizing) (p : PrimitiveType) {w : Nat}
    (h : p.byteWidth = some w) :
    LogicalType.estimatedBytes sz (.prim p) = w := by
  simp [LogicalType.estimatedBytes, h]

theorem LogicalType.estimatedBytes_eq_byteWidth (sz : RowSizing) :
    ∀ (t : LogicalType) {w : Nat}, t.byteWidth = some w →
      LogicalType.estimatedBytes sz t = w
  | .prim p, _, h => LogicalType.estimatedBytes_prim_fixed sz p h
  | .array elem len, w, h => by
    simp only [LogicalType.byteWidth] at h
    cases hw0 : elem.byteWidth with
    | none => simp [hw0] at h
    | some w0 =>
      simp only [hw0, Option.map_some', Option.some.injEq] at h
      subst h
      simp only [LogicalType.estimatedBytes]
      rw [LogicalType.estimatedBytes_eq_byteWidth sz elem hw0]
  | .list _, _, h => by simp [LogicalType.byteWidth] at h
  | .map _ _, _, h => by simp [LogicalType.byteWidth] at h
  | .struct _, _, h => by simp [LogicalType.byteWidth] at h

theorem LogicalType.estimatedBytes_varchar (sz : RowSizing) :
    LogicalType.estimatedBytes sz (.prim .varchar) = sz.rowBytes := rfl

theorem LogicalType.estimatedBytes_blob (sz : RowSizing) :
    LogicalType.estimatedBytes sz (.prim .blob) = sz.rowBytes := rfl

theorem LogicalType.estimatedBytes_array (sz : RowSizing) (elem : LogicalType) (len : Nat) :
    LogicalType.estimatedBytes sz (.array elem len) =
      LogicalType.estimatedBytes sz elem * len := rfl

/-! ### Struct field and schema algebraic laws -/

theorem LogicalType.estimatedFieldsBytes_nil (sz : RowSizing) :
    LogicalType.estimatedFieldsBytes sz [] = 0 := rfl

theorem LogicalType.estimatedFieldsBytes_cons (sz : RowSizing) (name : String)
    (t : LogicalType) (rest : List (String × LogicalType)) :
    LogicalType.estimatedFieldsBytes sz ((name, t) :: rest) =
      LogicalType.estimatedBytes sz t + LogicalType.estimatedFieldsBytes sz rest := rfl

theorem LogicalType.estimatedFieldsBytes_append (sz : RowSizing)
    (fs1 fs2 : List (String × LogicalType)) :
    LogicalType.estimatedFieldsBytes sz (fs1 ++ fs2) =
      LogicalType.estimatedFieldsBytes sz fs1 + LogicalType.estimatedFieldsBytes sz fs2 := by
  induction fs1 with
  | nil => simp [LogicalType.estimatedFieldsBytes]
  | cons hd tl ih =>
    rcases hd with ⟨name, t⟩
    simp [LogicalType.estimatedFieldsBytes, ih, Nat.add_assoc]

theorem LogicalSchema.estimatedRowBytes_nil (sz : RowSizing) :
    LogicalSchema.estimatedRowBytes sz [] = 0 := rfl

theorem LogicalSchema.estimatedRowBytes_cons (sz : RowSizing) (t : LogicalType)
    (s : LogicalType.LogicalSchema) :
    LogicalSchema.estimatedRowBytes sz (t :: s) =
      LogicalType.estimatedBytes sz t + LogicalSchema.estimatedRowBytes sz s := rfl

theorem LogicalSchema.estimatedRowBytes_singleton (sz : RowSizing) (t : LogicalType) :
    LogicalSchema.estimatedRowBytes sz [t] = LogicalType.estimatedBytes sz t := by
  simp [LogicalSchema.estimatedRowBytes]

theorem LogicalSchema.estimatedRowBytes_append (sz : RowSizing)
    (s1 s2 : LogicalType.LogicalSchema) :
    LogicalSchema.estimatedRowBytes sz (s1 ++ s2) =
      LogicalSchema.estimatedRowBytes sz s1 + LogicalSchema.estimatedRowBytes sz s2 := by
  induction s1 with
  | nil => simp [LogicalSchema.estimatedRowBytes]
  | cons t tl ih =>
    simp [LogicalSchema.estimatedRowBytes, ih, Nat.add_assoc]

/-! ### Monotonicity in `RowSizing` defaults -/

mutual
theorem LogicalType.estimatedBytes_mono {sz1 sz2 : RowSizing}
    (hr : sz1.rowBytes ≤ sz2.rowBytes) (hh : sz1.hashEntryBytes ≤ sz2.hashEntryBytes) :
    ∀ (t : LogicalType), LogicalType.estimatedBytes sz1 t ≤ LogicalType.estimatedBytes sz2 t
  | .prim p => by
    simp only [LogicalType.estimatedBytes]
    cases p.byteWidth with
    | none => exact hr
    | some w => exact Nat.le_refl w
  | .list elem =>
    Nat.add_le_add hh (LogicalType.estimatedBytes_mono hr hh elem)
  | .array elem len =>
    Nat.mul_le_mul_right len (LogicalType.estimatedBytes_mono hr hh elem)
  | .map key val =>
    Nat.add_le_add
      (Nat.add_le_add hh (LogicalType.estimatedBytes_mono hr hh key))
      (LogicalType.estimatedBytes_mono hr hh val)
  | .struct fields =>
    LogicalType.estimatedFieldsBytes_mono hr hh fields

theorem LogicalType.estimatedFieldsBytes_mono {sz1 sz2 : RowSizing}
    (hr : sz1.rowBytes ≤ sz2.rowBytes) (hh : sz1.hashEntryBytes ≤ sz2.hashEntryBytes) :
    ∀ (fs : List (String × LogicalType)),
      LogicalType.estimatedFieldsBytes sz1 fs ≤ LogicalType.estimatedFieldsBytes sz2 fs
  | [] => Nat.le_refl 0
  | (_, t) :: rest =>
    Nat.add_le_add
      (LogicalType.estimatedBytes_mono hr hh t)
      (LogicalType.estimatedFieldsBytes_mono hr hh rest)
end

theorem LogicalSchema.estimatedRowBytes_mono {sz1 sz2 : RowSizing}
    (hr : sz1.rowBytes ≤ sz2.rowBytes) (hh : sz1.hashEntryBytes ≤ sz2.hashEntryBytes)
    (s : LogicalType.LogicalSchema) :
    LogicalSchema.estimatedRowBytes sz1 s ≤ LogicalSchema.estimatedRowBytes sz2 s := by
  induction s with
  | nil => exact Nat.le_refl 0
  | cons t tl ih =>
    exact Nat.add_le_add (LogicalType.estimatedBytes_mono hr hh t) ih

/-! ### `RowSizing.withLogicalSchema` helpers -/

theorem RowSizing.withLogicalSchema_rowBytes (sz : RowSizing) (s : LogicalType.LogicalSchema) :
    (sz.withLogicalSchema s).rowBytes = LogicalSchema.estimatedRowBytes sz s := rfl

theorem RowSizing.withLogicalSchema_pageBytes (sz : RowSizing) (s : LogicalType.LogicalSchema) :
    (sz.withLogicalSchema s).pageBytes = sz.pageBytes := rfl

theorem RowSizing.withLogicalSchema_hashEntryBytes (sz : RowSizing)
    (s : LogicalType.LogicalSchema) :
    (sz.withLogicalSchema s).hashEntryBytes = sz.hashEntryBytes := rfl

end SummonDB.Cost
