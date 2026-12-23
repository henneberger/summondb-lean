import SummonDB.IR.Types.Logical

/-!
# Logical Type Metadata Properties

Provides SQL type name parsing and verified range/cast properties for `PrimitiveType`:
- `PrimitiveType.parse?`: parses standard SQL primitive type names (including `DECIMAL(w,s)`
  and `NUMERIC(w,s)`).
- Verified bounds properties (`intBounds?_valid`, `decimalBounds?_valid`,
  `intBounds?_iff_isIntegral`).
- Verified lossless-cast containment (`isLosslessCast_intBounds`,
  `isLosslessCast_of_intBounds`, `isLosslessCast_int_trans`).
- Constant-range contradiction helper (`intOutsideBounds`) with soundness proof showing no
  valid integer value of the type equals an out-of-range constant.
-/

namespace SummonDB.PrimitiveType

/-! ### SQL Type Name Parser -/

private def parseDecimalArgs (inner : String) : Option PrimitiveType :=
  match inner.splitOn "," with
  | [wStr, sStr] =>
    match wStr.trim.toNat?, sStr.trim.toNat? with
    | some w, some s =>
      if 1 ≤ w && w ≤ 38 && s ≤ w then some (.decimal w s) else none
    | _, _ => none
  | [wStr] =>
    match wStr.trim.toNat? with
    | some w =>
      if 1 ≤ w && w ≤ 38 then some (.decimal w 0) else none
    | none => none
  | _ => none

/-- Parse a standard SQL primitive type name (case-insensitive, surrounding whitespace ignored).
    Supports fixed-point `DECIMAL(w, s)` and `NUMERIC(w, s)` with `1 ≤ w ≤ 38` and `s ≤ w`. -/
def parse? (raw : String) : Option PrimitiveType :=
  let s := raw.trim.toUpper
  match s with
  | "SQLNULL" | "NULL" => some .sqlNull
  | "BOOLEAN" | "BOOL" => some .boolean
  | "TINYINT" | "INT1" => some .tinyint
  | "SMALLINT" | "INT2" => some .smallint
  | "INTEGER" | "INT" | "INT4" => some .integer
  | "BIGINT" | "INT8" => some .bigint
  | "HUGEINT" | "INT128" => some .hugeint
  | "UTINYINT" => some .utinyint
  | "USMALLINT" => some .usmallint
  | "UINTEGER" => some .uinteger
  | "UBIGINT" => some .ubigint
  | "UHUGEINT" => some .uhugeint
  | "FLOAT" | "REAL" | "FLOAT4" => some .float
  | "DOUBLE" | "FLOAT8" | "DOUBLE PRECISION" => some .double
  | "VARCHAR" | "TEXT" | "STRING" => some .varchar
  | "BLOB" | "BYTEA" => some .blob
  | "UUID" => some .uuid
  | "DATE" => some .date
  | "TIME" => some .time
  | "TIMESTAMP" => some .timestamp
  | "TIMESTAMPTZ" | "TIMESTAMP WITH TIME ZONE" => some .timestamptz
  | "INTERVAL" => some .interval
  | _ =>
    if s.startsWith "DECIMAL(" && s.endsWith ")" then
      parseDecimalArgs ((s.drop 8).dropRight 1)
    else if s.startsWith "NUMERIC(" && s.endsWith ")" then
      parseDecimalArgs ((s.drop 8).dropRight 1)
    else
      none

/-! ### Verified Integer and Decimal Bounds Properties -/

theorem intBounds?_valid {t : PrimitiveType} {lo hi : Int}
    (h : t.intBounds? = some (lo, hi)) : lo ≤ hi := by
  cases t <;> simp [PrimitiveType.intBounds?] at h
  all_goals rcases h with ⟨rfl, rfl⟩; decide

theorem intBounds?_iff_isIntegral (t : PrimitiveType) :
    t.intBounds?.isSome = t.isIntegral := by
  cases t <;> rfl

theorem intBounds?_some_of_isIntegral {t : PrimitiveType} (h : t.isIntegral = true) :
    ∃ lo hi, t.intBounds? = some (lo, hi) := by
  have hs : t.intBounds?.isSome = true := by rw [intBounds?_iff_isIntegral]; exact h
  cases hEq : t.intBounds? with
  | none => simp [hEq] at hs
  | some p => exact ⟨p.1, p.2, rfl⟩

theorem decimalBounds?_valid {t : PrimitiveType} {lo hi : Int} {s : Nat}
    (h : t.decimalBounds? = some (lo, hi, s)) : lo ≤ hi := by
  cases t with
  | decimal w sc =>
    simp only [PrimitiveType.decimalBounds?] at h
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hpow : ∀ n : Nat, (1 : Int) ≤ (10 : Int) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Int.pow_succ]
          omega
      have := hpow w
      omega
    · cases h
  | _ => simp [PrimitiveType.decimalBounds?] at h

/-! ### Lossless Cast Bounds Containment -/

/-- If `a` can be losslessly cast to `b` and both are integral types with bounds
    `[lo1, hi1]` and `[lo2, hi2]`, then `[lo1, hi1] ⊆ [lo2, hi2]`. -/
theorem isLosslessCast_intBounds {a b : PrimitiveType} {lo1 hi1 lo2 hi2 : Int}
    (ha : a.intBounds? = some (lo1, hi1))
    (hb : b.intBounds? = some (lo2, hi2))
    (hcast : a.isLosslessCast b = true) :
    lo2 ≤ lo1 ∧ hi1 ≤ hi2 := by
  unfold PrimitiveType.isLosslessCast at hcast
  by_cases hab : (a == b) = true
  · have heq : a = b := eq_of_beq hab
    subst heq
    rw [ha] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  · have hnull : (a == .sqlNull) = false := by
      cases a <;> simp [PrimitiveType.intBounds?] at ha ⊢
    simp only [hab, Bool.false_eq_true, ↓reduceIte, hnull, ha, hb, decide_eq_true_eq] at hcast
    exact hcast

/-- Conversely, for two integral types, range containment implies a lossless cast. -/
theorem isLosslessCast_of_intBounds {a b : PrimitiveType} {lo1 hi1 lo2 hi2 : Int}
    (ha : a.intBounds? = some (lo1, hi1))
    (hb : b.intBounds? = some (lo2, hi2))
    (hle : lo2 ≤ lo1 ∧ hi1 ≤ hi2) :
    a.isLosslessCast b = true := by
  unfold PrimitiveType.isLosslessCast
  by_cases hab : (a == b) = true
  · simp [hab]
  · have hnull : (a == .sqlNull) = false := by
      cases a <;> simp [PrimitiveType.intBounds?] at ha ⊢
    simp [hab, hnull, ha, hb, hle]

/-- Lossless casts between integral types are transitive. -/
theorem isLosslessCast_int_trans {a b c : PrimitiveType}
    (ha : a.isIntegral = true) (hb : b.isIntegral = true) (hc : c.isIntegral = true)
    (hab : a.isLosslessCast b = true) (hbc : b.isLosslessCast c = true) :
    a.isLosslessCast c = true := by
  obtain ⟨lo1, hi1, ha'⟩ := intBounds?_some_of_isIntegral ha
  obtain ⟨lo2, hi2, hb'⟩ := intBounds?_some_of_isIntegral hb
  obtain ⟨lo3, hi3, hc'⟩ := intBounds?_some_of_isIntegral hc
  obtain ⟨h1lo, h1hi⟩ := isLosslessCast_intBounds ha' hb' hab
  obtain ⟨h2lo, h2hi⟩ := isLosslessCast_intBounds hb' hc' hbc
  exact isLosslessCast_of_intBounds ha' hc' ⟨Int.le_trans h2lo h1lo, Int.le_trans h1hi h2hi⟩

/-! ### Constant-Range Contradiction Helper -/

/-- Predicate asserting that an integer `x` is a valid representable value of `t`
    (for integral types, `lo ≤ x ≤ hi`; vacuously `True` for non-integral types). -/
def validIntValue (t : PrimitiveType) (x : Int) : Prop :=
  match t.intBounds? with
  | some (lo, hi) => lo ≤ x ∧ x ≤ hi
  | none => True

/-- Returns `true` when `t` is an integral type and constant `v` lies strictly outside
    the representable range `[lo, hi]` of `t`. -/
def intOutsideBounds (t : PrimitiveType) (v : Int) : Bool :=
  match t.intBounds? with
  | some (lo, hi) => decide (v < lo ∨ hi < v)
  | none => false

/-- Soundness of `intOutsideBounds`: if `t.intOutsideBounds v = true`, then no valid
    value of `t` can equal `v`. -/
theorem intOutsideBounds_sound {t : PrimitiveType} {v : Int}
    (h : t.intOutsideBounds v = true) :
    ∀ x : Int, t.validIntValue x → x ≠ v := by
  intro x hx hxv
  subst hxv
  unfold intOutsideBounds at h
  unfold validIntValue at hx
  cases hEq : t.intBounds? with
  | none => simp [hEq] at h
  | some bounds =>
    rcases bounds with ⟨lo, hi⟩
    simp only [hEq, decide_eq_true_eq] at h
    simp only [hEq] at hx
    omega

theorem not_validIntValue_of_intOutsideBounds {t : PrimitiveType} {v : Int}
    (h : t.intOutsideBounds v = true) :
    ¬ t.validIntValue v :=
  fun hv => intOutsideBounds_sound h v hv rfl

theorem intOutsideBounds_iff_not_validIntValue {t : PrimitiveType}
    (hi : t.isIntegral = true) (v : Int) :
    t.intOutsideBounds v = true ↔ ¬ t.validIntValue v := by
  obtain ⟨lo, hiB, hEq⟩ := intBounds?_some_of_isIntegral hi
  simp only [intOutsideBounds, validIntValue, hEq, decide_eq_true_eq]
  omega

/-- Every valid integer value of `a` remains a valid integer value of `b` under a
    lossless integral cast. -/
theorem validIntValue_of_isLosslessCast {a b : PrimitiveType}
    (ha : a.isIntegral = true) (hb : b.isIntegral = true)
    (hcast : a.isLosslessCast b = true) {x : Int} (hx : a.validIntValue x) :
    b.validIntValue x := by
  obtain ⟨lo1, hi1, ha'⟩ := intBounds?_some_of_isIntegral ha
  obtain ⟨lo2, hi2, hb'⟩ := intBounds?_some_of_isIntegral hb
  obtain ⟨hlo, hhi⟩ := isLosslessCast_intBounds ha' hb' hcast
  simp only [validIntValue, ha'] at hx
  simp only [validIntValue, hb']
  omega

end SummonDB.PrimitiveType
