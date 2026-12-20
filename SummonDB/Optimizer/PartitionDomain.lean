import SummonDB.IR
import SummonDB.Storage.Partition
import SummonDB.Storage.Pruning
import SummonDB.Metadata.Properties
import SummonDB.Rules.Predicate.Implication

namespace SummonDB.Rules.Storage.PartitionDomain

open SummonDB
open SummonDB.Storage

/-!
# Partition & Domain Reasoning (#1–#8)

Certified partition pruning and domain reasoning reusing `SummonDB.IR`,
`SummonDB.Storage.{Partition,Pruning}`, `SummonDB.Metadata.Properties`, and
`SummonDB.Rules.Predicate.*`:

1. Transform-aware predicate inference (identity, bucketing, truncation, date extraction,
   hashing, affine/monotonic transforms)
2. Heterogeneous partition reasoning (independent per-partition schemes)
3. Partition exclusion (contradicting constraints, range/zone-map/domain emptiness)
4. Partition-specific residual simplification (eliminating guaranteed-true/false subpredicates)
5. Partition-specific plan specialization (empty / fullScan / pointLookup / residualScan)
6. Hierarchical pruning (recursive partitions → segments → blocks)
7. Domain intersection and subtraction (exact/conservative interval+null set algebra)
8. Correlated domain reasoning (multi-column order, equality, offset, and transform relations)
   plus `DAG.Property` integration for constraint propagation.
-/

/-! ## Helper Ordering & Predicate Lemmas -/

private theorem cellLe_num_iff (a b : ℚ) :
    cellLe (.num a) (.num b) = true ↔ a ≤ b := by
  unfold cellLe Cell.num Cell.compare?
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, le_of_lt h]
  · simp [lt_irrefl]
  · have h1 : ¬ a < b := not_lt_of_gt h
    have h2 : a ≠ b := ne_of_gt h
    have h3 : ¬ a ≤ b := not_le_of_gt h
    simp [h1, h2, h3]

private theorem cellGt_num_iff (a b : ℚ) :
    cellGt (.num a) (.num b) = true ↔ b < a := by
  unfold cellGt Cell.num Cell.compare?
  rcases lt_trichotomy a b with h | rfl | h
  · have h1 : ¬ b < a := not_lt_of_gt h
    simp [h, h1]
  · simp [lt_irrefl]
  · have h1 : ¬ a < b := not_lt_of_gt h
    have h2 : a ≠ b := ne_of_gt h
    simp [h1, h2, h]

private theorem cellLe_of_cellGt {x y : Cell} (h : cellGt x y = true) :
    cellLe y x = true := by
  unfold cellGt at h
  have hcmp : x.compare? y = some .gt := eq_of_beq h
  exact cellLe_of_compare?_gt hcmp

private theorem cellGt_trans' {x y z : Cell}
    (hxy : cellGt x y = true) (hyz : cellGt y z = true) :
    cellGt x z = true :=
  cellGt_of_cellLe_of_cellGt (cellLe_of_cellGt hxy) hyz

private theorem test_neg_gt_of_cellLe {r : Row} {a b : Expr}
    (h : cellLe (a.eval r) (b.eval r) = true) :
    test (.neg (.gt a b)) r = true :=
  test_neg_of_eval_false (eval_gt_eq_some_false_of_cellLe h)

private theorem cellGt_of_test_gt {r : Row} {a b : Expr}
    (h : test (.gt a b) r = true) :
    cellGt (a.eval r) (b.eval r) = true := by
  rwa [← test_gt]

private theorem test_gt_of_cellGt {r : Row} {a b : Expr}
    (h : cellGt (a.eval r) (b.eval r) = true) :
    test (.gt a b) r = true := by
  rwa [test_gt]

private theorem cellLe_total_of_comparable {x y : Cell}
    (hc : cellComparable x y = true) :
    cellLe x y = true ∨ cellGt x y = true := by
  unfold cellComparable at hc
  cases h : x.compare? y with
  | none => rw [h] at hc; cases hc
  | some o =>
    cases o with
    | lt => exact Or.inl (by unfold cellLe; rw [h]; rfl)
    | eq => exact Or.inl (by unfold cellLe; rw [h]; rfl)
    | gt => exact Or.inr (by unfold cellGt; rw [h]; rfl)

private theorem cellLe_swap_of_comparable {x y : Cell}
    (hc : cellComparable x y = true) (hng : cellGt x y = false) :
    cellLe x y = true := by
  rcases cellLe_total_of_comparable hc with hle | hgt
  · exact hle
  · rw [hgt] at hng; cases hng

private theorem cellGt_swap_of_not_cellLe {x y : Cell}
    (hc : cellComparable x y = true) (hnle : cellLe x y = false) :
    cellGt x y = true := by
  rcases cellLe_total_of_comparable hc with hle | hgt
  · rw [hle] at hnle; cases hnle
  · exact hgt

private theorem cellGt_iff_cellLt_swap (x y : Cell) :
    cellGt x y = true ↔ cellLt y x = true := by
  unfold cellGt cellLt
  rw [cell_compare?_swap x y]
  cases x.compare? y with
  | none => simp
  | some o => cases o <;> simp

private theorem cell_num_ne_null (q : ℚ) : Cell.num q ≠ Cell.null := by
  intro h; cases h

/-! ## 1. Transform-Aware Predicate Inference -/

/-- Calendar/epoch truncation units for date and timestamp partition extraction. -/
inductive DateUnit where
  | day
  | week
  | monthApprox
  | yearApprox
  | custom (span : Nat)
  deriving Repr, DecidableEq, Hashable

/-- Positive bucket span associated with a `DateUnit`. -/
def DateUnit.span : DateUnit → Nat
  | .day => 1
  | .week => 7
  | .monthApprox => 30
  | .yearApprox => 365
  | .custom n => n

/-- Partition and column transforms supported for transform-aware predicate inference. -/
inductive Transform where
  | identity
  | bucket (modulus : Nat)
  | truncate (span : Nat)
  | dateExtract (unit : DateUnit)
  | hash (seed : Nat)
  | affine (slope intercept : ℚ)
  deriving Repr, DecidableEq, Hashable

/-- Monotonicity classification of a `Transform`. -/
inductive Monotonicity where
  | strictInc
  | strictDec
  | nonDec
  | nonInc
  | equalityOnly
  deriving Repr, DecidableEq, Hashable

/-- Deterministic evaluation of a `Transform` on a `Cell`.
`truncate` and `dateExtract` reuse `Builtin.dateBucket`; `affine` reuses `Builtin.affine`. -/
def Transform.eval : Transform → Cell → Cell
  | .identity, x => x
  | .bucket m, x =>
    if m = 0 || x == .null then .null
    else .num (((Hashable.hash x).toNat % m : Nat) : ℚ)
  | .truncate span, x => Builtin.eval (.dateBucket span) x .null
  | .dateExtract u, x => Builtin.eval (.dateBucket u.span) x .null
  | .hash seed, x =>
    if x == .null then .null
    else .num ((Hashable.hash (seed, x)).toNat : ℚ)
  | .affine slope intercept, x => Builtin.eval (.affine slope intercept) x .null

/-- Certified monotonicity classification of a `Transform`. -/
def Transform.monotonicity : Transform → Monotonicity
  | .identity => .strictInc
  | .bucket _ => .equalityOnly
  | .truncate span => if span > 0 then .nonDec else .equalityOnly
  | .dateExtract u => if u.span > 0 then .nonDec else .equalityOnly
  | .hash _ => .equalityOnly
  | .affine slope _ =>
    if 0 < slope then .strictInc
    else if slope < 0 then .strictDec
    else .nonDec

theorem Transform.truncate_eq_dateBucket (span : Nat) (x : Cell) :
    (Transform.truncate span).eval x = Builtin.eval (.dateBucket span) x .null := rfl

theorem Transform.affine_eq_builtin (m c : ℚ) (x : Cell) :
    (Transform.affine m c).eval x = Builtin.eval (.affine m c) x .null := rfl

private theorem checked_number_num (q : ℚ) :
    DataType.checked .number (.num q) = .num q := by
  simp [DataType.checked, DataType.accepts, DataType.number, ScalarType.accepts, Atom.kind, Cell.num]

private theorem checked_number_null :
    DataType.checked .number .null = .null := by
  simp [DataType.checked, DataType.accepts, DataType.number, Cell.null]

private theorem intCast_le_rat {a b : Int} (h : a ≤ b) : (a : ℚ) ≤ (b : ℚ) := by
  rw [Rat.le_iff]
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_one, mul_one]
  exact h

private theorem dateBucket_eval_date (span : Nat) (hpos : span > 0) (d : Int) :
    Builtin.eval (.dateBucket span) (.scalar (.date d)) .null =
      .num ((d / (span : Int) : Int) : ℚ) := by
  have hne : span ≠ 0 := Nat.ne_of_gt hpos
  simp [Builtin.eval, Builtin.result, Builtin.raw, hne, checked_number_num]

private theorem dateBucket_eval_timestamp (span : Nat) (hpos : span > 0) (d : Int) :
    Builtin.eval (.dateBucket span) (.scalar (.timestamp d)) .null =
      .num ((d / (span : Int) : Int) : ℚ) := by
  have hne : span ≠ 0 := Nat.ne_of_gt hpos
  simp [Builtin.eval, Builtin.result, Builtin.raw, hne, checked_number_num]

private theorem affine_eval_num (m c q : ℚ) :
    Builtin.eval (.affine m c) (.num q) .null = .num (q * m + c) := by
  unfold Builtin.eval Builtin.result Builtin.raw
  simp only [Cell.arith, Cell.number?, Cell.num]
  exact checked_number_num (q * m + c)

private theorem dateBucket_monotone_nonDec (span : Nat) (hpos : span > 0) {x y : Cell}
    (hle : cellLe x y = true)
    (hx : Builtin.eval (.dateBucket span) x .null ≠ .null) :
    cellLe (Builtin.eval (.dateBucket span) x .null)
           (Builtin.eval (.dateBucket span) y .null) = true := by
  cases x with
  | array _ | record _ | map _ =>
    simp [Builtin.eval, Builtin.result, Builtin.raw, checked_number_null] at hx
  | scalar ax =>
    cases ax with
    | date dx =>
      cases y with
      | scalar ay =>
        cases ay with
        | date dy =>
          rw [dateBucket_eval_date span hpos dx, dateBucket_eval_date span hpos dy, cellLe_num_iff]
          have hleInt : dx ≤ dy := by
            unfold cellLe Cell.compare? at hle
            simp only [compare, compareOfLessAndEq] at hle
            split at hle
            · next hlt => exact Int.le_of_lt hlt
            · split at hle
              · next heq => exact Int.le_of_eq heq
              · cases hle
          have hdiv : dx / (span : Int) ≤ dy / (span : Int) :=
            Int.ediv_le_ediv (Int.ofNat_pos.mpr hpos) hleInt
          exact intCast_le_rat hdiv
        | _ => simp [cellLe, Cell.compare?] at hle
      | _ => simp [cellLe, Cell.compare?] at hle
    | timestamp dx =>
      cases y with
      | scalar ay =>
        cases ay with
        | timestamp dy =>
          rw [dateBucket_eval_timestamp span hpos dx, dateBucket_eval_timestamp span hpos dy,
            cellLe_num_iff]
          have hleInt : dx ≤ dy := by
            unfold cellLe Cell.compare? at hle
            simp only [compare, compareOfLessAndEq] at hle
            split at hle
            · next hlt => exact Int.le_of_lt hlt
            · split at hle
              · next heq => exact Int.le_of_eq heq
              · cases hle
          have hdiv : dx / (span : Int) ≤ dy / (span : Int) :=
            Int.ediv_le_ediv (Int.ofNat_pos.mpr hpos) hleInt
          exact intCast_le_rat hdiv
        | _ => simp [cellLe, Cell.compare?] at hle
      | _ => simp [cellLe, Cell.compare?] at hle
    | _ =>
      simp [Builtin.eval, Builtin.result, Builtin.raw, checked_number_null] at hx

private theorem affine_eval_ne_null_num {m c : ℚ} {x : Cell}
    (hx : Builtin.eval (.affine m c) x .null ≠ .null) :
    ∃ q : ℚ, x = .num q := by
  cases x with
  | scalar ax =>
    cases ax with
    | num q => exact ⟨q, rfl⟩
    | _ =>
      exfalso; apply hx
      simp only [Builtin.eval, Builtin.result, Builtin.raw, Cell.arith, Cell.number?]
      exact checked_number_null
  | _ =>
    exfalso; apply hx
    simp only [Builtin.eval, Builtin.result, Builtin.raw, Cell.arith, Cell.number?]
    exact checked_number_null

private theorem cellLe_of_num_left {q : ℚ} {y : Cell} (hle : cellLe (.num q) y = true) :
    ∃ qy : ℚ, y = .num qy ∧ q ≤ qy := by
  cases y with
  | scalar ay =>
    cases ay with
    | num qy => exact ⟨qy, rfl, (cellLe_num_iff q qy).mp hle⟩
    | _ => simp [cellLe, Cell.num, Cell.compare?] at hle
  | _ => simp [cellLe, Cell.num, Cell.compare?] at hle

private theorem cellGt_of_num_left {q : ℚ} {y : Cell} (hgt : cellGt (.num q) y = true) :
    ∃ qy : ℚ, y = .num qy ∧ qy < q := by
  cases y with
  | scalar ay =>
    cases ay with
    | num qy => exact ⟨qy, rfl, (cellGt_num_iff q qy).mp hgt⟩
    | _ => simp [cellGt, Cell.num, Cell.compare?] at hgt
  | _ => simp [cellGt, Cell.num, Cell.compare?] at hgt

private theorem cellGt_of_num_right {x : Cell} {q : ℚ} (hgt : cellGt x (.num q) = true) :
    ∃ qx : ℚ, x = .num qx ∧ q < qx := by
  cases x with
  | scalar ax =>
    cases ax with
    | num qx => exact ⟨qx, rfl, (cellGt_num_iff qx q).mp hgt⟩
    | _ => simp [cellGt, Cell.num, Cell.compare?] at hgt
  | _ => simp [cellGt, Cell.num, Cell.compare?] at hgt

theorem Transform.strictInc_sound (t : Transform) (hm : t.monotonicity = .strictInc)
    {x y : Cell} (hgt : cellGt x y = true) (hy : t.eval y ≠ .null) :
    cellGt (t.eval x) (t.eval y) = true := by
  cases t with
  | identity => exact hgt
  | bucket _ => cases hm
  | truncate span => simp [monotonicity] at hm; split at hm <;> cases hm
  | dateExtract u => simp [monotonicity] at hm; split at hm <;> cases hm
  | hash _ => cases hm
  | affine slope intercept =>
    simp only [monotonicity] at hm
    split at hm
    · next hpos =>
      obtain ⟨qy, rfl⟩ := affine_eval_ne_null_num hy
      obtain ⟨qx, rfl, hlt⟩ := cellGt_of_num_right hgt
      simp only [Transform.eval, affine_eval_num, cellGt_num_iff]
      exact add_lt_add_right (mul_lt_mul_of_pos_right hlt hpos) intercept
    · split at hm <;> cases hm

theorem Transform.strictDec_sound (t : Transform) (hm : t.monotonicity = .strictDec)
    {x y : Cell} (hgt : cellGt x y = true) (hy : t.eval y ≠ .null) :
    cellGt (t.eval y) (t.eval x) = true := by
  cases t with
  | identity => cases hm
  | bucket _ => cases hm
  | truncate span => simp [monotonicity] at hm; split at hm <;> cases hm
  | dateExtract u => simp [monotonicity] at hm; split at hm <;> cases hm
  | hash _ => cases hm
  | affine slope intercept =>
    simp only [monotonicity] at hm
    split at hm
    · cases hm
    · split at hm
      · next hneg =>
        obtain ⟨qy, rfl⟩ := affine_eval_ne_null_num hy
        obtain ⟨qx, rfl, hlt⟩ := cellGt_of_num_right hgt
        simp only [Transform.eval, affine_eval_num, cellGt_num_iff]
        exact add_lt_add_right (mul_lt_mul_of_neg_right hlt hneg) intercept
      · cases hm

theorem Transform.nonDec_sound (t : Transform) (hm : t.monotonicity = .nonDec)
    {x y : Cell} (hle : cellLe x y = true) (hx : t.eval x ≠ .null) :
    cellLe (t.eval x) (t.eval y) = true := by
  cases t with
  | identity => cases hm
  | bucket _ => cases hm
  | truncate span =>
    simp only [monotonicity] at hm
    split at hm
    · next hpos => exact dateBucket_monotone_nonDec span hpos hle hx
    · cases hm
  | dateExtract u =>
    simp only [monotonicity] at hm
    split at hm
    · next hpos => exact dateBucket_monotone_nonDec u.span hpos hle hx
    · cases hm
  | hash _ => cases hm
  | affine slope intercept =>
    simp only [monotonicity] at hm
    split at hm
    · cases hm
    · split at hm
      · cases hm
      · next hnotpos hnotneg =>
        have hzero : slope = 0 := le_antisymm (not_lt.mp hnotpos) (not_lt.mp hnotneg)
        obtain ⟨qx, rfl⟩ := affine_eval_ne_null_num hx
        obtain ⟨qy, rfl, _⟩ := cellLe_of_num_left hle
        simp [Transform.eval, affine_eval_num, cellLe_num_iff, hzero]

private theorem dateBucket_monotone_nonDec_right (span : Nat) (hpos : span > 0) {x y : Cell}
    (hle : cellLe x y = true)
    (hy : Builtin.eval (.dateBucket span) y .null ≠ .null) :
    cellLe (Builtin.eval (.dateBucket span) x .null)
           (Builtin.eval (.dateBucket span) y .null) = true := by
  have hx : Builtin.eval (.dateBucket span) x .null ≠ .null := by
    cases y with
    | array _ | record _ | map _ =>
      simp [Builtin.eval, Builtin.result, Builtin.raw, checked_number_null] at hy
    | scalar ay =>
      cases ay with
      | date dy =>
        cases x with
        | scalar ax =>
          cases ax with
          | date dx => rw [dateBucket_eval_date span hpos dx]; exact cell_num_ne_null _
          | _ => simp [cellLe, Cell.compare?] at hle
        | _ => simp [cellLe, Cell.compare?] at hle
      | timestamp dy =>
        cases x with
        | scalar ax =>
          cases ax with
          | timestamp dx => rw [dateBucket_eval_timestamp span hpos dx]; exact cell_num_ne_null _
          | _ => simp [cellLe, Cell.compare?] at hle
        | _ => simp [cellLe, Cell.compare?] at hle
      | _ => simp [Builtin.eval, Builtin.result, Builtin.raw, checked_number_null] at hy
  exact dateBucket_monotone_nonDec span hpos hle hx

theorem Transform.nonDec_sound_right (t : Transform) (hm : t.monotonicity = .nonDec)
    {x y : Cell} (hle : cellLe x y = true) (hy : t.eval y ≠ .null) :
    cellLe (t.eval x) (t.eval y) = true := by
  cases t with
  | identity => cases hm
  | bucket _ => cases hm
  | truncate span =>
    simp only [monotonicity] at hm
    split at hm
    · next hpos => exact dateBucket_monotone_nonDec_right span hpos hle hy
    · cases hm
  | dateExtract u =>
    simp only [monotonicity] at hm
    split at hm
    · next hpos => exact dateBucket_monotone_nonDec_right u.span hpos hle hy
    · cases hm
  | hash _ => cases hm
  | affine slope intercept =>
    simp only [monotonicity] at hm
    split at hm
    · cases hm
    · split at hm
      · cases hm
      · next hnotpos hnotneg =>
        have hzero : slope = 0 := le_antisymm (not_lt.mp hnotpos) (not_lt.mp hnotneg)
        obtain ⟨qy, rfl⟩ := affine_eval_ne_null_num hy
        cases x with
        | scalar ax =>
          cases ax with
          | num qx =>
            change cellLe (Builtin.eval (.affine slope intercept) (.num qx) .null)
              (Builtin.eval (.affine slope intercept) (.num qy) .null) = true
            simp [affine_eval_num, cellLe_num_iff, hzero]
          | _ => simp [cellLe, Cell.num, Cell.compare?] at hle
        | _ => simp [cellLe, Cell.num, Cell.compare?] at hle

/-- Infer a derived predicate on `dstCol = t(srcCol)` from a predicate `p` on `srcCol`.
Supports:
- Equality (`eq`, `notDistinct`, `isNull`) for all deterministic transforms (bucketing,
  hashing, truncation, date extraction, affine, identity).
- Strict and non-strict range bounds (`gt`) for monotonic transforms.
- Recursive propagation over `and` and `or`. -/
def inferTransformedPred (t : Transform) (srcCol dstCol : Nat) : Pred → Pred
  | .and a b => .and (inferTransformedPred t srcCol dstCol a) (inferTransformedPred t srcCol dstCol b)
  | .or a b => .or (inferTransformedPred t srcCol dstCol a) (inferTransformedPred t srcCol dstCol b)
  | .gt (.col c) (.lit v) =>
    if c == srcCol then
      let tv := t.eval v
      if tv == .null then .const true
      else match t.monotonicity with
        | .strictInc => .gt (.col dstCol) (.lit tv)
        | .strictDec => .gt (.lit tv) (.col dstCol)
        | .nonDec => .neg (.gt (.lit tv) (.col dstCol))
        | .nonInc => .neg (.gt (.col dstCol) (.lit tv))
        | .equalityOnly => .const true
    else .const true
  | .gt (.lit v) (.col c) =>
    if c == srcCol then
      let tv := t.eval v
      if tv == .null then .const true
      else match t.monotonicity with
        | .strictInc => .gt (.lit tv) (.col dstCol)
        | .strictDec => .gt (.col dstCol) (.lit tv)
        | .nonDec => .neg (.gt (.col dstCol) (.lit tv))
        | .nonInc => .neg (.gt (.lit tv) (.col dstCol))
        | .equalityOnly => .const true
    else .const true
  | p =>
    match p.eqLit? with
    | some (.col c, v) =>
      if c == srcCol then
        let tv := t.eval v
        if tv == .null then .notDistinct (.col dstCol) (.lit .null)
        else .eq (.col dstCol) (.lit tv)
      else .const true
    | _ => .const true

private theorem inferEqLit_sound (t : Transform) (srcCol dstCol : Nat) (p : Pred) (r : Row)
    (hbind : Row.atCol r dstCol = t.eval (Row.atCol r srcCol))
    (hp : test p r = true) :
    test (match p.eqLit? with
      | some (.col c, v) =>
        if c == srcCol then
          let tv := t.eval v
          if tv == .null then .notDistinct (.col dstCol) (.lit .null)
          else .eq (.col dstCol) (.lit tv)
        else .const true
      | _ => .const true) r = true := by
  cases heq : p.eqLit? with
  | none => rfl
  | some cv =>
    rcases cv with ⟨e, v⟩
    cases e with
    | col c =>
      dsimp only
      by_cases hc : c = srcCol
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte]
        have hsrc : Row.atCol r c = v := Pred.eqLit?_sound heq hp
        have hdst : Row.atCol r dstCol = t.eval v := by rw [hbind, hsrc]
        by_cases hnull : t.eval v = .null
        · simp only [beq_iff_eq, hnull, ↓reduceIte]
          rw [test_notDistinct_iff]
          exact hdst.trans hnull
        · simp only [beq_iff_eq, hnull, ↓reduceIte]
          rw [testTrue_iff, Pred.eq_spec]
          exact ⟨by rw [Expr.eval, hdst]; exact hnull, hdst⟩
      · simp [hc]; rfl
    | _ => rfl

theorem inferTransformedPred_sound (t : Transform) (srcCol dstCol : Nat) (p : Pred) (r : Row)
    (hbind : Row.atCol r dstCol = t.eval (Row.atCol r srcCol))
    (hp : test p r = true) :
    test (inferTransformedPred t srcCol dstCol p) r = true := by
  induction p with
  | and a b iha ihb =>
    rw [test_and, Bool.and_eq_true] at hp
    simp only [inferTransformedPred, test_and, Bool.and_eq_true]
    exact ⟨iha hp.1, ihb hp.2⟩
  | or a b iha ihb =>
    rw [test_or, Bool.or_eq_true] at hp
    simp only [inferTransformedPred, test_or, Bool.or_eq_true]
    rcases hp with ha | hb
    · exact Or.inl (iha ha)
    · exact Or.inr (ihb hb)
  | gt a b =>
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [inferTransformedPred]
        by_cases hc : c = srcCol
        · subst hc
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases htv : t.eval v = .null
          · simp [htv]; rfl
          · simp only [beq_iff_eq, htv, ↓reduceIte]
            have hgt : cellGt (Row.atCol r c) v = true := cellGt_of_test_gt hp
            cases hm : t.monotonicity with
            | strictInc =>
              apply test_gt_of_cellGt
              simp only [Expr.eval, hbind]
              exact Transform.strictInc_sound t hm hgt htv
            | strictDec =>
              apply test_gt_of_cellGt
              simp only [Expr.eval, hbind]
              exact Transform.strictDec_sound t hm hgt htv
            | nonDec =>
              apply test_neg_gt_of_cellLe
              simp only [Expr.eval, hbind]
              exact Transform.nonDec_sound t hm (cellLe_of_cellGt hgt) htv
            | nonInc =>
              cases t with
              | identity => cases hm
              | bucket _ => cases hm
              | truncate _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
              | dateExtract _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
              | hash _ => cases hm
              | affine _ _ =>
                simp [Transform.monotonicity] at hm
                split at hm
                · cases hm
                · split at hm <;> cases hm
            | equalityOnly => rfl
        · simp [hc]; rfl
      | _ => exact inferEqLit_sound t srcCol dstCol _ r hbind hp
    | lit v =>
      cases b with
      | col c =>
        simp only [inferTransformedPred]
        by_cases hc : c = srcCol
        · subst hc
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases htv : t.eval v = .null
          · simp [htv]; rfl
          · simp only [beq_iff_eq, htv, ↓reduceIte]
            have hgt : cellGt v (Row.atCol r c) = true := cellGt_of_test_gt hp
            cases hm : t.monotonicity with
            | strictInc =>
              apply test_gt_of_cellGt
              simp only [Expr.eval, hbind]
              have hxne : t.eval (Row.atCol r c) ≠ .null := by
                cases t with
                | identity => exact ne_null_of_cellLe_left (cellLe_of_cellGt hgt)
                | bucket _ => cases hm
                | truncate _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
                | dateExtract _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
                | hash _ => cases hm
                | affine slope intercept =>
                  obtain ⟨qv, rfl⟩ := affine_eval_ne_null_num htv
                  obtain ⟨qx, hx, _⟩ := cellGt_of_num_left hgt
                  simp only [Transform.eval, hx, affine_eval_num]
                  exact cell_num_ne_null _
              exact Transform.strictInc_sound t hm hgt hxne
            | strictDec =>
              apply test_gt_of_cellGt
              simp only [Expr.eval, hbind]
              have hxne : t.eval (Row.atCol r c) ≠ .null := by
                cases t with
                | identity => cases hm
                | bucket _ => cases hm
                | truncate _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
                | dateExtract _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
                | hash _ => cases hm
                | affine slope intercept =>
                  obtain ⟨qv, rfl⟩ := affine_eval_ne_null_num htv
                  obtain ⟨qx, hx, _⟩ := cellGt_of_num_left hgt
                  simp only [Transform.eval, hx, affine_eval_num]
                  exact cell_num_ne_null _
              exact Transform.strictDec_sound t hm hgt hxne
            | nonDec =>
              apply test_neg_gt_of_cellLe
              simp only [Expr.eval, hbind]
              exact Transform.nonDec_sound_right t hm (cellLe_of_cellGt hgt) htv
            | nonInc =>
              cases t with
              | identity => cases hm
              | bucket _ => cases hm
              | truncate _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
              | dateExtract _ => simp [Transform.monotonicity] at hm; split at hm <;> cases hm
              | hash _ => cases hm
              | affine _ _ =>
                simp [Transform.monotonicity] at hm
                split at hm
                · cases hm
                · split at hm <;> cases hm
            | equalityOnly => rfl
        · simp [hc]; rfl
      | _ => exact inferEqLit_sound t srcCol dstCol _ r hbind hp
    | _ => exact inferEqLit_sound t srcCol dstCol _ r hbind hp
  | _ => exact inferEqLit_sound t srcCol dstCol _ r hbind hp

theorem filter_conjoin_inferred (t : Transform) (srcCol dstCol : Nat) (p : Pred) (rows : Table)
    (hbind : ∀ r ∈ rows, Row.atCol r dstCol = t.eval (Row.atCol r srcCol)) :
    rows.filter (test (.and p (inferTransformedPred t srcCol dstCol p))) =
      rows.filter (test p) := by
  apply List.filter_congr
  intro r hr
  rw [test_and]
  cases hp : test p r with
  | false => rfl
  | true =>
    simp [inferTransformedPred_sound t srcCol dstCol p r (hbind r hr) hp]

/-! ## 7. Domain Intersection and Subtraction (Exact/Conservative Set Algebra) -/

/-- Endpoint bound for a 1D ordered cell interval. -/
structure Bound where
  val : Cell
  inclusive : Bool
  deriving Repr, DecidableEq, Hashable

/-- Check whether `v` satisfies a lower bound `b`. -/
def Bound.containsLower (b : Bound) (v : Cell) : Bool :=
  if b.inclusive then cellLe b.val v else cellGt v b.val

/-- Check whether `v` satisfies an upper bound `b`. -/
def Bound.containsUpper (b : Bound) (v : Cell) : Bool :=
  if b.inclusive then cellLe v b.val else cellGt b.val v

/-- Choose the tighter (larger) of two comparable lower bounds. Returns `none` if incomparable. -/
def Bound.maxLower (a b : Bound) : Option Bound :=
  match a.val.compare? b.val with
  | none => none
  | some .lt => some b
  | some .gt => some a
  | some .eq => some ⟨a.val, a.inclusive && b.inclusive⟩

/-- Choose the tighter (smaller) of two comparable upper bounds. Returns `none` if incomparable. -/
def Bound.minUpper (a b : Bound) : Option Bound :=
  match a.val.compare? b.val with
  | none => none
  | some .lt => some a
  | some .gt => some b
  | some .eq => some ⟨a.val, a.inclusive && b.inclusive⟩

private theorem Bound.maxLower_contains {a b m : Bound} {v : Cell}
    (hm : Bound.maxLower a b = some m)
    (ha : a.containsLower v = true) (hb : b.containsLower v = true) :
    m.containsLower v = true := by
  unfold maxLower at hm
  cases hcmp : a.val.compare? b.val with
  | none => rw [hcmp] at hm; cases hm
  | some o =>
    rw [hcmp] at hm
    cases o with
    | lt => cases hm; exact hb
    | gt => cases hm; exact ha
    | eq =>
      cases hm
      have heq : a.val = b.val := Cell.compare?_eq_imp_eq hcmp
      unfold containsLower at ha hb ⊢
      cases hai : a.inclusive <;> cases hbi : b.inclusive <;>
        simp [hai, hbi] at ha hb ⊢
      · exact ha
      · exact ha
      · rw [heq]; exact hb
      · exact ha

private theorem Bound.maxLower_exact {a b m : Bound} {v : Cell}
    (hm : Bound.maxLower a b = some m) :
    m.containsLower v = (a.containsLower v && b.containsLower v) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hmv
    rw [Bool.and_eq_true]
    unfold maxLower at hm
    cases hcmp : a.val.compare? b.val with
    | none => rw [hcmp] at hm; cases hm
    | some o =>
      rw [hcmp] at hm
      cases o with
      | lt =>
        cases hm
        refine ⟨?_, hmv⟩
        have hlt : cellGt b.val a.val = true := by
          rw [cellGt_iff_cellLt_swap]; unfold cellLt; rw [hcmp]; rfl
        unfold containsLower at hmv ⊢
        cases hbi : b.inclusive <;> simp [hbi] at hmv
        · cases hai : a.inclusive <;> simp [hai]
          · exact cellGt_trans' hmv hlt
          · exact cellLe_of_cellGt (cellGt_trans' hmv hlt)
        · cases hai : a.inclusive <;> simp [hai]
          · exact cellGt_of_cellLe_of_cellGt hmv hlt
          · exact cellLe_trans (cellLe_of_cellGt hlt) hmv
      | gt =>
        cases hm
        refine ⟨hmv, ?_⟩
        have hgt : cellGt a.val b.val = true := by unfold cellGt; rw [hcmp]; rfl
        unfold containsLower at hmv ⊢
        cases hai : a.inclusive <;> simp [hai] at hmv
        · cases hbi : b.inclusive <;> simp [hbi]
          · exact cellGt_trans' hmv hgt
          · exact cellLe_of_cellGt (cellGt_trans' hmv hgt)
        · cases hbi : b.inclusive <;> simp [hbi]
          · exact cellGt_of_cellLe_of_cellGt hmv hgt
          · exact cellLe_trans (cellLe_of_cellGt hgt) hmv
      | eq =>
        cases hm
        have heq : a.val = b.val := Cell.compare?_eq_imp_eq hcmp
        unfold containsLower at hmv ⊢
        cases hai : a.inclusive <;> cases hbi : b.inclusive <;>
          simp only [hai, hbi, heq, Bool.false_and, Bool.and_false, Bool.true_and,
            Bool.false_eq_true, ↓reduceIte] at hmv ⊢
        · exact ⟨hmv, hmv⟩
        · exact ⟨hmv, cellLe_of_cellGt hmv⟩
        · exact ⟨cellLe_of_cellGt hmv, hmv⟩
        · exact ⟨hmv, hmv⟩
  · intro hab
    rw [Bool.and_eq_true] at hab
    exact Bound.maxLower_contains hm hab.1 hab.2

private theorem Bound.minUpper_contains {a b m : Bound} {v : Cell}
    (hm : Bound.minUpper a b = some m)
    (ha : a.containsUpper v = true) (hb : b.containsUpper v = true) :
    m.containsUpper v = true := by
  unfold minUpper at hm
  cases hcmp : a.val.compare? b.val with
  | none => rw [hcmp] at hm; cases hm
  | some o =>
    rw [hcmp] at hm
    cases o with
    | lt => cases hm; exact ha
    | gt => cases hm; exact hb
    | eq =>
      cases hm
      have heq : a.val = b.val := Cell.compare?_eq_imp_eq hcmp
      unfold containsUpper at ha hb ⊢
      cases hai : a.inclusive <;> cases hbi : b.inclusive <;>
        simp [hai, hbi] at ha hb ⊢
      · exact ha
      · exact ha
      · rw [heq]; exact hb
      · exact ha

private theorem Bound.minUpper_exact {a b m : Bound} {v : Cell}
    (hm : Bound.minUpper a b = some m) :
    m.containsUpper v = (a.containsUpper v && b.containsUpper v) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hmv
    rw [Bool.and_eq_true]
    unfold minUpper at hm
    cases hcmp : a.val.compare? b.val with
    | none => rw [hcmp] at hm; cases hm
    | some o =>
      rw [hcmp] at hm
      cases o with
      | lt =>
        cases hm
        refine ⟨hmv, ?_⟩
        have hlt : cellGt b.val a.val = true := by
          rw [cellGt_iff_cellLt_swap]; unfold cellLt; rw [hcmp]; rfl
        unfold containsUpper at hmv ⊢
        cases hai : a.inclusive <;> simp [hai] at hmv
        · cases hbi : b.inclusive <;> simp [hbi]
          · exact cellGt_trans' hlt hmv
          · exact cellLe_of_cellGt (cellGt_trans' hlt hmv)
        · cases hbi : b.inclusive <;> simp [hbi]
          · exact cellGt_of_cellGt_of_cellLe hlt hmv
          · exact cellLe_trans hmv (cellLe_of_cellGt hlt)
      | gt =>
        cases hm
        refine ⟨?_, hmv⟩
        have hgt : cellGt a.val b.val = true := by unfold cellGt; rw [hcmp]; rfl
        unfold containsUpper at hmv ⊢
        cases hbi : b.inclusive <;> simp [hbi] at hmv
        · cases hai : a.inclusive <;> simp [hai]
          · exact cellGt_trans' hgt hmv
          · exact cellLe_of_cellGt (cellGt_trans' hgt hmv)
        · cases hai : a.inclusive <;> simp [hai]
          · exact cellGt_of_cellGt_of_cellLe hgt hmv
          · exact cellLe_trans hmv (cellLe_of_cellGt hgt)
      | eq =>
        cases hm
        have heq : a.val = b.val := Cell.compare?_eq_imp_eq hcmp
        unfold containsUpper at hmv ⊢
        cases hai : a.inclusive <;> cases hbi : b.inclusive <;>
          simp only [hai, hbi, heq, Bool.false_and, Bool.and_false, Bool.true_and,
            Bool.false_eq_true, ↓reduceIte] at hmv ⊢
        · exact ⟨hmv, hmv⟩
        · exact ⟨hmv, cellLe_of_cellGt hmv⟩
        · exact ⟨cellLe_of_cellGt hmv, hmv⟩
        · exact ⟨hmv, hmv⟩
  · intro hab
    rw [Bool.and_eq_true] at hab
    exact Bound.minUpper_contains hm hab.1 hab.2

/-- A 1D ordered interval over non-NULL `Cell` values. -/
structure Interval where
  lower : Option Bound := none
  upper : Option Bound := none
  deriving Repr, DecidableEq, Hashable

/-- Exact membership predicate for a non-NULL `Cell` in an `Interval`. -/
def Interval.contains (iv : Interval) (v : Cell) : Bool :=
  (v != .null) &&
  (match iv.lower with | none => true | some l => l.containsLower v) &&
  (match iv.upper with | none => true | some u => u.containsUpper v)

/-- Certified emptiness test for an `Interval`. -/
def Interval.isEmpty (iv : Interval) : Bool :=
  match iv.lower, iv.upper with
  | some l, some u =>
    if !cellComparable l.val u.val then true
    else cellGt l.val u.val || (l.val == u.val && !(l.inclusive && u.inclusive))
  | _, _ => false

theorem Interval.isEmpty_sound (iv : Interval) (he : iv.isEmpty = true) (v : Cell) :
    iv.contains v = false := by
  by_contra hne
  have hmem : iv.contains v = true := Bool.eq_true_of_not_eq_false hne
  unfold isEmpty at he
  cases hl : iv.lower with
  | none => rw [hl] at he; cases he
  | some l =>
    cases hu : iv.upper with
    | none => rw [hl, hu] at he; cases he
    | some u =>
      rw [hl, hu] at he
      unfold contains at hmem
      rw [hl, hu] at hmem
      simp only [Bool.and_eq_true, bne_iff_ne] at hmem
      rcases hmem with ⟨⟨_, hlv⟩, huv⟩
      have hlv_le : cellLe l.val v = true := by
        unfold Bound.containsLower at hlv
        cases hli : l.inclusive <;> simp [hli] at hlv
        · exact cellLe_of_cellGt hlv
        · exact hlv
      have huv_le : cellLe v u.val = true := by
        unfold Bound.containsUpper at huv
        cases hui : u.inclusive <;> simp [hui] at huv
        · exact cellLe_of_cellGt huv
        · exact huv
      have hlu_le : cellLe l.val u.val = true := cellLe_trans hlv_le huv_le
      have hcomp : cellComparable l.val u.val = true := cellComparable_of_cellLe hlu_le
      simp only [hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at he
      rcases he with hgt | ⟨heq, hnotboth⟩
      · have := cellGt_of_cellLe_of_cellGt hlu_le hgt
        exact ne_of_cellGt this rfl
      · unfold Bound.containsLower at hlv
        unfold Bound.containsUpper at huv
        rw [heq] at hlv
        cases hli : l.inclusive <;> cases hui : u.inclusive <;>
          simp [hli, hui] at hnotboth hlv huv
        · exact ne_of_cellGt (cellGt_trans' huv hlv) rfl
        · exact ne_of_cellGt (cellGt_of_cellGt_of_cellLe hlv huv) rfl
        · exact ne_of_cellGt (cellGt_of_cellLe_of_cellGt hlv huv) rfl

/-- Exact intersection of two `Interval`s. Returns `none` when provably empty
(including incomparable bound types). -/
def Interval.intersect (a b : Interval) : Option Interval :=
  let lo : Option (Option Bound) := match a.lower, b.lower with
    | none, x | x, none => some x
    | some l1, some l2 => (Bound.maxLower l1 l2).map some
  let hi : Option (Option Bound) := match a.upper, b.upper with
    | none, x | x, none => some x
    | some u1, some u2 => (Bound.minUpper u1 u2).map some
  match lo, hi with
  | some l, some u =>
    let iv : Interval := ⟨l, u⟩
    if iv.isEmpty then none else some iv
  | _, _ => none

theorem Interval.intersect_sound (a b : Interval) (v : Cell)
    (ha : a.contains v = true) (hb : b.contains v = true) :
    ∃ iv, a.intersect b = some iv ∧ iv.contains v = true := by
  unfold contains at ha hb
  simp only [Bool.and_eq_true, bne_iff_ne] at ha hb
  rcases ha with ⟨⟨hvnn, hla⟩, hua⟩
  rcases hb with ⟨⟨_, hlb⟩, hub⟩
  have hlo : ∃ l : Option Bound,
      (match a.lower, b.lower with
        | none, x | x, none => some x
        | some l1, some l2 => (Bound.maxLower l1 l2).map some) = some l ∧
      (match l with | none => true | some b => b.containsLower v) = true := by
    cases haL : a.lower with
    | none => exact ⟨b.lower, by cases b.lower <;> rfl, by rw [haL] at hla; exact hlb⟩
    | some l1 =>
      cases hbL : b.lower with
      | none => exact ⟨some l1, rfl, by rw [haL] at hla; exact hla⟩
      | some l2 =>
        rw [haL] at hla; rw [hbL] at hlb
        have hc1 : cellComparable l1.val v = true := by
          unfold Bound.containsLower at hla
          cases hi : l1.inclusive <;> simp [hi] at hla
          · exact cellComparable_of_cellLe (cellLe_of_cellGt hla)
          · exact cellComparable_of_cellLe hla
        have hc2 : cellComparable l2.val v = true := by
          unfold Bound.containsLower at hlb
          cases hi : l2.inclusive <;> simp [hi] at hlb
          · exact cellComparable_of_cellLe (cellLe_of_cellGt hlb)
          · exact cellComparable_of_cellLe hlb
        have hcomp : cellComparable l1.val l2.val = true :=
          cellComparable_trans hc1 (cellComparable_symm hc2)
        unfold cellComparable at hcomp
        cases hcmp : l1.val.compare? l2.val with
        | none => rw [hcmp] at hcomp; cases hcomp
        | some o =>
          have hm : ∃ m, Bound.maxLower l1 l2 = some m := by
            unfold Bound.maxLower; rw [hcmp]; cases o <;> exact ⟨_, rfl⟩
          rcases hm with ⟨m, hm⟩
          exact ⟨some m, by simp [hm], Bound.maxLower_contains hm hla hlb⟩
  have hhi : ∃ u : Option Bound,
      (match a.upper, b.upper with
        | none, x | x, none => some x
        | some u1, some u2 => (Bound.minUpper u1 u2).map some) = some u ∧
      (match u with | none => true | some b => b.containsUpper v) = true := by
    cases haU : a.upper with
    | none => exact ⟨b.upper, by cases b.upper <;> rfl, by rw [haU] at hua; exact hub⟩
    | some u1 =>
      cases hbU : b.upper with
      | none => exact ⟨some u1, rfl, by rw [haU] at hua; exact hua⟩
      | some u2 =>
        rw [haU] at hua; rw [hbU] at hub
        have hc1 : cellComparable v u1.val = true := by
          unfold Bound.containsUpper at hua
          cases hi : u1.inclusive <;> simp [hi] at hua
          · exact cellComparable_of_cellLe (cellLe_of_cellGt hua)
          · exact cellComparable_of_cellLe hua
        have hc2 : cellComparable v u2.val = true := by
          unfold Bound.containsUpper at hub
          cases hi : u2.inclusive <;> simp [hi] at hub
          · exact cellComparable_of_cellLe (cellLe_of_cellGt hub)
          · exact cellComparable_of_cellLe hub
        have hcomp : cellComparable u1.val u2.val = true :=
          cellComparable_trans (cellComparable_symm hc1) hc2
        unfold cellComparable at hcomp
        cases hcmp : u1.val.compare? u2.val with
        | none => rw [hcmp] at hcomp; cases hcomp
        | some o =>
          have hm : ∃ m, Bound.minUpper u1 u2 = some m := by
            unfold Bound.minUpper; rw [hcmp]; cases o <;> exact ⟨_, rfl⟩
          rcases hm with ⟨m, hm⟩
          exact ⟨some m, by simp [hm], Bound.minUpper_contains hm hua hub⟩
  rcases hlo with ⟨l, hloEq, hlv⟩
  rcases hhi with ⟨u, hhiEq, huv⟩
  refine ⟨⟨l, u⟩, ?_, ?_⟩
  · unfold intersect
    dsimp only
    rw [hloEq, hhiEq]
    dsimp only
    have hcont : ({ lower := l, upper := u } : Interval).contains v = true := by
      unfold contains
      simp [hvnn, hlv, huv]
    cases hemp : ({ lower := l, upper := u } : Interval).isEmpty with
    | true =>
      have := Interval.isEmpty_sound ⟨l, u⟩ hemp v
      rw [hcont] at this; cases this
    | false => rfl
  · unfold contains
    simp [hvnn, hlv, huv]

theorem Interval.intersect_exact {a b iv : Interval} (h : a.intersect b = some iv) (v : Cell) :
    iv.contains v = (a.contains v && b.contains v) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hiv
    unfold intersect at h
    dsimp only at h
    split at h
    · next l u hlo hhi =>
      split at h
      · cases h
      · injection h with heq; subst heq
        unfold contains at hiv ⊢
        simp only [Bool.and_eq_true, bne_iff_ne] at hiv ⊢
        rcases hiv with ⟨⟨hvnn, hlv⟩, huv⟩
        have hloSplit :
            (match a.lower with | none => true | some x => x.containsLower v) = true ∧
            (match b.lower with | none => true | some x => x.containsLower v) = true := by
          cases haL : a.lower with
          | none =>
            cases hbL : b.lower with
            | none => exact ⟨rfl, rfl⟩
            | some l2 =>
              rw [haL, hbL] at hlo; injection hlo with hl; subst hl
              exact ⟨rfl, hlv⟩
          | some l1 =>
            cases hbL : b.lower with
            | none =>
              rw [haL, hbL] at hlo; injection hlo with hl; subst hl
              exact ⟨hlv, rfl⟩
            | some l2 =>
              rw [haL, hbL] at hlo
              dsimp only at hlo
              cases hm : Bound.maxLower l1 l2 with
              | none => rw [hm] at hlo; cases hlo
              | some m =>
                rw [hm] at hlo; injection hlo with hl; subst hl
                dsimp only at hlv
                have hex := Bound.maxLower_exact (v := v) hm
                rw [hlv] at hex
                exact Bool.and_eq_true _ _ |>.mp hex.symm
        have hhiSplit :
            (match a.upper with | none => true | some x => x.containsUpper v) = true ∧
            (match b.upper with | none => true | some x => x.containsUpper v) = true := by
          cases haU : a.upper with
          | none =>
            cases hbU : b.upper with
            | none => exact ⟨rfl, rfl⟩
            | some u2 =>
              rw [haU, hbU] at hhi; injection hhi with hu; subst hu
              exact ⟨rfl, huv⟩
          | some u1 =>
            cases hbU : b.upper with
            | none =>
              rw [haU, hbU] at hhi; injection hhi with hu; subst hu
              exact ⟨huv, rfl⟩
            | some u2 =>
              rw [haU, hbU] at hhi
              dsimp only at hhi
              cases hm : Bound.minUpper u1 u2 with
              | none => rw [hm] at hhi; cases hhi
              | some m =>
                rw [hm] at hhi; injection hhi with hu; subst hu
                dsimp only at huv
                have hex := Bound.minUpper_exact (v := v) hm
                rw [huv] at hex
                exact Bool.and_eq_true _ _ |>.mp hex.symm
        exact ⟨⟨⟨hvnn, hloSplit.1⟩, hhiSplit.1⟩, ⟨⟨hvnn, hloSplit.2⟩, hhiSplit.2⟩⟩
    · cases h
  · intro hab
    rw [Bool.and_eq_true] at hab
    obtain ⟨iv', h', hmem⟩ := Interval.intersect_sound a b v hab.1 hab.2
    rw [h] at h'; injection h' with heq; subst heq
    exact hmem

/-- Complement of a single `Interval` over cells comparable to its finite endpoints. -/
def Interval.complement (iv : Interval) : List Interval :=
  let leftPart : List Interval := match iv.lower with
    | none => []
    | some l => [⟨none, some ⟨l.val, !l.inclusive⟩⟩]
  let rightPart : List Interval := match iv.upper with
    | none => []
    | some u => [⟨some ⟨u.val, !u.inclusive⟩, none⟩]
  leftPart ++ rightPart

/-- Check whether `iv` carries at least one finite bound comparable to `x`. -/
def Interval.comparableWith (iv : Interval) (x : Cell) : Bool :=
  (match iv.lower with | some l => cellComparable l.val x | none => false) ||
  (match iv.upper with | some u => cellComparable u.val x | none => false)

private theorem Interval.comparableWith_sound {iv : Interval} {x v : Cell}
    (hc : iv.comparableWith x = true) (hmem : iv.contains v = true) :
    cellComparable v x = true := by
  unfold comparableWith at hc
  unfold contains at hmem
  simp only [Bool.or_eq_true] at hc
  simp only [Bool.and_eq_true] at hmem
  rcases hc with hl | hu
  · cases haL : iv.lower with
    | none => rw [haL] at hl; cases hl
    | some l =>
      rw [haL] at hl hmem
      have hlv : cellComparable v l.val = true := by
        unfold Bound.containsLower at hmem
        cases hi : l.inclusive <;> simp [hi] at hmem
        · exact cellComparable_symm (cellComparable_of_cellLe (cellLe_of_cellGt hmem.1.2))
        · exact cellComparable_symm (cellComparable_of_cellLe hmem.1.2)
      exact cellComparable_trans hlv hl
  · cases haU : iv.upper with
    | none => rw [haU] at hu; cases hu
    | some u =>
      rw [haU] at hu hmem
      have huv : cellComparable v u.val = true := by
        unfold Bound.containsUpper at hmem
        cases hi : u.inclusive <;> simp [hi] at hmem
        · exact cellComparable_of_cellLe (cellLe_of_cellGt hmem.2)
        · exact cellComparable_of_cellLe hmem.2
      exact cellComparable_trans huv hu

/-- Subtract interval `sub` from `iv`: exact when `iv` is comparable to `sub`'s finite
bounds, and conservatively retains `iv` otherwise so soundness holds unconditionally. -/
def Interval.subtract (iv sub : Interval) : List Interval :=
  let loOk := match sub.lower with | none => true | some l => iv.comparableWith l.val
  let hiOk := match sub.upper with | none => true | some u => iv.comparableWith u.val
  if loOk && hiOk then
    sub.complement.filterMap (iv.intersect ·)
  else
    [iv]

theorem Interval.subtract_sound (iv sub : Interval) (v : Cell)
    (h1 : iv.contains v = true) (h2 : sub.contains v = false) :
    (iv.subtract sub).any (·.contains v) = true := by
  unfold subtract
  dsimp only
  by_cases hok :
      ((match sub.lower with | none => true | some l => iv.comparableWith l.val) &&
       (match sub.upper with | none => true | some u => iv.comparableWith u.val)) = true
  · rw [if_pos hok]
    rw [Bool.and_eq_true] at hok
    have hvnn : v ≠ .null := by
      unfold contains at h1
      simp only [Bool.and_eq_true, bne_iff_ne] at h1
      exact h1.1.1
    have hcomp : sub.complement.any (·.contains v) = true := by
      unfold contains at h2
      have hne : (v != .null) = true := by simp [hvnn]
      rw [hne, Bool.true_and] at h2
      rw [Bool.and_eq_false_iff] at h2
      rcases h2 with hloFail | hhiFail
      · cases hsubL : sub.lower with
        | none => rw [hsubL] at hloFail; cases hloFail
        | some l =>
          rw [hsubL] at hloFail hok
          have hvc : cellComparable v l.val = true := Interval.comparableWith_sound hok.1 h1
          have hcv : cellComparable l.val v = true := cellComparable_symm hvc
          have hinLeft : ({ lower := none, upper := some ⟨l.val, !l.inclusive⟩ } : Interval).contains v = true := by
            unfold contains Bound.containsUpper
            unfold Bound.containsLower at hloFail
            cases hli : l.inclusive <;> simp [hli, hvnn] at hloFail ⊢
            · exact cellLe_swap_of_comparable hvc hloFail
            · exact cellGt_swap_of_not_cellLe hcv hloFail
          simp only [complement, hsubL, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, hinLeft, Bool.true_or]
      · cases hsubU : sub.upper with
        | none => rw [hsubU] at hhiFail; cases hhiFail
        | some u =>
          rw [hsubU] at hhiFail hok
          have hvc : cellComparable v u.val = true := Interval.comparableWith_sound hok.2 h1
          have hcv : cellComparable u.val v = true := cellComparable_symm hvc
          have hinRight : ({ lower := some ⟨u.val, !u.inclusive⟩, upper := none } : Interval).contains v = true := by
            unfold contains Bound.containsLower
            unfold Bound.containsUpper at hhiFail
            cases hui : u.inclusive <;> simp [hui, hvnn] at hhiFail ⊢
            · exact cellLe_swap_of_comparable hcv hhiFail
            · exact cellGt_swap_of_not_cellLe hvc hhiFail
          simp only [complement, hsubU, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, hinRight, Bool.or_true]
    rw [List.any_eq_true] at hcomp ⊢
    rcases hcomp with ⟨c, hcm, hcv⟩
    obtain ⟨res, hres, hmem⟩ := Interval.intersect_sound iv c v h1 hcv
    exact ⟨res, List.mem_filterMap.mpr ⟨c, hcm, hres⟩, hmem⟩
  · rw [if_neg hok]
    simp [h1]

/-- Single-column value domain represented as a finite union of ordered intervals plus nullability. -/
structure ValueDomain where
  intervals : List Interval
  allowsNull : Bool
  deriving Repr, DecidableEq, Hashable

/-- Empty value domain (contains no cells, not even NULL). -/
def ValueDomain.empty : ValueDomain := ⟨[], false⟩

/-- Universal value domain (contains all non-NULL cells and NULL). -/
def ValueDomain.universal : ValueDomain := ⟨[⟨none, none⟩], true⟩

/-- Singleton domain containing a single cell `v` (exact point interval for comparable
scalars, conservatively non-null universal for non-comparable composite cells). -/
def ValueDomain.singleton (v : Cell) : ValueDomain :=
  if v == .null then ⟨[], true⟩
  else if cellLe v v then ⟨[⟨some ⟨v, true⟩, some ⟨v, true⟩⟩], false⟩
  else ⟨[⟨none, none⟩], false⟩

/-- Convert a certified `ColZoneMap` into a sound `ValueDomain`. -/
def ValueDomain.ofZoneMap (zm : ColZoneMap) : ValueDomain :=
  match zm.bounds with
  | none => ⟨[], zm.hasNull⟩
  | some (lo, hi) => ⟨[⟨some ⟨lo, true⟩, some ⟨hi, true⟩⟩], zm.hasNull⟩

/-- Exact cell membership in a `ValueDomain`. -/
def ValueDomain.contains (d : ValueDomain) (v : Cell) : Bool :=
  if v == .null then d.allowsNull
  else d.intervals.any (·.contains v)

/-- Certified emptiness test for a `ValueDomain`. -/
def ValueDomain.isEmpty (d : ValueDomain) : Bool :=
  !d.allowsNull && d.intervals.all Interval.isEmpty

theorem ValueDomain.singleton_contains_self (v : Cell) :
    (ValueDomain.singleton v).contains v = true := by
  unfold singleton contains
  by_cases hv : v = .null
  · simp [hv]
  · simp only [beq_iff_eq, hv, ↓reduceIte]
    cases hle : cellLe v v <;>
      simp [hle, Interval.contains, Bound.containsLower, Bound.containsUpper, hv]

theorem ValueDomain.isEmpty_sound (d : ValueDomain) (he : d.isEmpty = true) (v : Cell) :
    d.contains v = false := by
  unfold isEmpty at he
  rw [Bool.and_eq_true] at he
  have hnn : d.allowsNull = false := by
    cases h : d.allowsNull
    · rfl
    · simp [h] at he
  unfold contains
  by_cases hv : v = .null
  · simp [hv, hnn]
  · simp only [beq_iff_eq, hv, ↓reduceIte]
    cases h : d.intervals.any (·.contains v) with
    | false => rfl
    | true =>
      rw [List.any_eq_true] at h
      rcases h with ⟨iv, hiv, hmem⟩
      have hall := List.all_eq_true.mp he.2 iv hiv
      rw [Interval.isEmpty_sound iv hall v] at hmem
      cases hmem

theorem ValueDomain.ofZoneMap_sound {col : Nat} {zm : ColZoneMap} {rows : Table}
    (hvalid : zm.Valid col rows) :
    ∀ r ∈ rows, (ValueDomain.ofZoneMap zm).contains (Row.atCol r col) = true := by
  intro r hr
  have hrow := hvalid r hr
  unfold ofZoneMap contains
  by_cases hnull : Row.atCol r col = .null
  · simp only [hnull, ↓reduceIte] at hrow
    cases zm.bounds <;> simp [hnull, hrow]
  · simp only [hnull, ↓reduceIte] at hrow
    rcases hrow with ⟨⟨lo, hi⟩, hb, hlo, hhi⟩
    simp [hb, hnull, Interval.contains, Bound.containsLower, Bound.containsUpper, hlo, hhi]

/-- Exact/conservative intersection of two `ValueDomain`s. -/
def ValueDomain.intersect (a b : ValueDomain) : ValueDomain :=
  let ivs := a.intervals.flatMap fun iv1 => b.intervals.filterMap (iv1.intersect ·)
  ⟨ivs, a.allowsNull && b.allowsNull⟩

theorem ValueDomain.intersect_sound (a b : ValueDomain) (v : Cell)
    (ha : a.contains v = true) (hb : b.contains v = true) :
    (a.intersect b).contains v = true := by
  unfold intersect contains at *
  by_cases hv : v = .null
  · simp [hv] at ha hb ⊢; exact ⟨ha, hb⟩
  · simp only [beq_iff_eq, hv, ↓reduceIte] at ha hb ⊢
    rw [List.any_eq_true] at ha hb ⊢
    rcases ha with ⟨iv1, h1, h1v⟩
    rcases hb with ⟨iv2, h2, h2v⟩
    obtain ⟨iv, hiv, hmem⟩ := Interval.intersect_sound iv1 iv2 v h1v h2v
    exact ⟨iv, List.mem_flatMap.mpr ⟨iv1, h1, List.mem_filterMap.mpr ⟨iv2, h2, hiv⟩⟩, hmem⟩

theorem ValueDomain.intersect_exact (a b : ValueDomain) (v : Cell) :
    (a.intersect b).contains v = (a.contains v && b.contains v) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hab
    rw [Bool.and_eq_true]
    unfold ValueDomain.intersect ValueDomain.contains at hab
    unfold ValueDomain.contains
    by_cases hv : v = .null
    · simp [hv] at hab ⊢; exact hab
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hab ⊢
      rw [List.any_eq_true] at hab
      rcases hab with ⟨iv, hiv, hmem⟩
      rw [List.mem_flatMap] at hiv
      rcases hiv with ⟨iv1, h1, hiv2⟩
      rw [List.mem_filterMap] at hiv2
      rcases hiv2 with ⟨iv2, h2, hinter⟩
      have hex := Interval.intersect_exact hinter v
      rw [hmem] at hex
      have ⟨h1v, h2v⟩ := Bool.and_eq_true _ _ |>.mp hex.symm
      exact ⟨List.any_eq_true.mpr ⟨iv1, h1, h1v⟩, List.any_eq_true.mpr ⟨iv2, h2, h2v⟩⟩
  · intro h
    rw [Bool.and_eq_true] at h
    exact ValueDomain.intersect_sound a b v h.1 h.2

/-- Conservative subtraction `a \ b` of `ValueDomain`s. -/
def ValueDomain.subtract (a b : ValueDomain) : ValueDomain :=
  let ivs := b.intervals.foldl
    (fun acc sub => acc.flatMap (fun iv => iv.subtract sub))
    a.intervals
  ⟨ivs, a.allowsNull && !b.allowsNull⟩

theorem ValueDomain.subtract_sound (a b : ValueDomain) (v : Cell)
    (ha : a.contains v = true) (hb : b.contains v = false) :
    (a.subtract b).contains v = true := by
  unfold subtract contains at *
  by_cases hv : v = .null
  · simp [hv] at ha hb ⊢; exact ⟨ha, hb⟩
  · simp only [beq_iff_eq, hv, ↓reduceIte] at ha hb ⊢
    have hnone : ∀ sub ∈ b.intervals, sub.contains v = false := by
      intro sub hsub
      cases hc : sub.contains v with
      | false => rfl
      | true =>
        have : b.intervals.any (·.contains v) = true := List.any_eq_true.mpr ⟨sub, hsub, hc⟩
        rw [this] at hb; cases hb
    have hstep : ∀ (subs acc : List Interval),
        (∀ sub ∈ subs, sub.contains v = false) →
        acc.any (·.contains v) = true →
        (subs.foldl (fun cur sub => cur.flatMap (fun iv => iv.subtract sub)) acc).any
          (·.contains v) = true := by
      intro subs
      induction subs with
      | nil => intro acc _ hacc; exact hacc
      | cons sub rest ih =>
        intro acc hsubs hacc
        simp only [List.foldl_cons]
        apply ih
        · intro s hs; exact hsubs s (List.mem_cons_of_mem _ hs)
        · rw [List.any_eq_true] at hacc ⊢
          rcases hacc with ⟨iv, hiv, hmem⟩
          have hsub := Interval.subtract_sound iv sub v hmem (hsubs sub (List.mem_cons_self ..))
          rw [List.any_eq_true] at hsub
          rcases hsub with ⟨iv', hiv', hmem'⟩
          exact ⟨iv', List.mem_flatMap.mpr ⟨iv, hiv, hiv'⟩, hmem'⟩
    exact hstep b.intervals a.intervals hnone ha

/-- Domain complement `¬ d` over cells comparable to `d`'s bounds (via De Morgan intersection
of per-interval complements). -/
def ValueDomain.complement (d : ValueDomain) : ValueDomain :=
  d.intervals.foldl
    (fun acc iv => acc.intersect ⟨iv.complement, true⟩)
    ⟨[⟨none, none⟩], !d.allowsNull⟩

theorem ValueDomain.complement_sound_of_comparable (d : ValueDomain) (v : Cell)
    (hnot : d.contains v = false)
    (hcomp : ∀ iv ∈ d.intervals,
      (match iv.lower with | none => true | some l => cellComparable v l.val) = true ∧
      (match iv.upper with | none => true | some u => cellComparable v u.val) = true) :
    d.complement.contains v = true := by
  unfold complement
  have hfold : ∀ (ivs : List Interval) (acc : ValueDomain),
      acc.contains v = true →
      (∀ iv ∈ ivs, iv.contains v = false) →
      (∀ iv ∈ ivs,
        (match iv.lower with | none => true | some l => cellComparable v l.val) = true ∧
        (match iv.upper with | none => true | some u => cellComparable v u.val) = true) →
      (ivs.foldl (fun a iv => a.intersect ⟨iv.complement, true⟩) acc).contains v = true := by
    intro ivs
    induction ivs with
    | nil => intro acc hacc _ _; exact hacc
    | cons iv rest ih =>
      intro acc hacc hfalse hc
      simp only [List.foldl_cons]
      apply ih
      · apply ValueDomain.intersect_sound acc ⟨iv.complement, true⟩ v hacc
        unfold contains
        by_cases hv : v = .null
        · simp [hv]
        · simp only [beq_iff_eq, hv, ↓reduceIte]
          have hf := hfalse iv (List.mem_cons_self ..)
          have hci := hc iv (List.mem_cons_self ..)
          unfold Interval.contains at hf
          have hne : (v != .null) = true := by simp [hv]
          rw [hne, Bool.true_and, Bool.and_eq_false_iff] at hf
          rcases hf with hlo | hhi
          · cases hL : iv.lower with
            | none => rw [hL] at hlo; cases hlo
            | some l =>
              rw [hL] at hlo hci
              have hvc : cellComparable v l.val = true := hci.1
              have hcv : cellComparable l.val v = true := cellComparable_symm hvc
              have hin : ({ lower := none, upper := some ⟨l.val, !l.inclusive⟩ } : Interval).contains v = true := by
                unfold Interval.contains Bound.containsUpper
                unfold Bound.containsLower at hlo
                cases hli : l.inclusive <;> simp [hli, hv] at hlo ⊢
                · exact cellLe_swap_of_comparable hvc hlo
                · exact cellGt_swap_of_not_cellLe hcv hlo
              simp only [Interval.complement, hL, List.any_append, List.any_cons, List.any_nil,
                Bool.or_false, hin, Bool.true_or]
          · cases hU : iv.upper with
            | none => rw [hU] at hhi; cases hhi
            | some u =>
              rw [hU] at hhi hci
              have hvc : cellComparable v u.val = true := hci.2
              have hcv : cellComparable u.val v = true := cellComparable_symm hvc
              have hin : ({ lower := some ⟨u.val, !u.inclusive⟩, upper := none } : Interval).contains v = true := by
                unfold Interval.contains Bound.containsLower
                unfold Bound.containsUpper at hhi
                cases hui : u.inclusive <;> simp [hui, hv] at hhi ⊢
                · exact cellLe_swap_of_comparable hcv hhi
                · exact cellGt_swap_of_not_cellLe hvc hhi
              simp only [Interval.complement, hU, List.any_append, List.any_cons, List.any_nil,
                Bool.or_false, hin, Bool.or_true]
      · intro x hx; exact hfalse x (List.mem_cons_of_mem _ hx)
      · intro x hx; exact hc x (List.mem_cons_of_mem _ hx)
  apply hfold d.intervals ⟨[⟨none, none⟩], !d.allowsNull⟩
  · unfold contains at hnot ⊢
    by_cases hv : v = .null
    · simp [hv] at hnot ⊢; exact hnot
    · simp [hv, Interval.contains]
  · intro iv hiv
    unfold contains at hnot
    by_cases hv : v = .null
    · simp [Interval.contains, hv]
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hnot
      cases hc : iv.contains v with
      | false => rfl
      | true =>
        have : d.intervals.any (·.contains v) = true := List.any_eq_true.mpr ⟨iv, hiv, hc⟩
        rw [this] at hnot; cases hnot
  · exact hcomp

/-- Extract a sound `ValueDomain` for column `col` implied by predicate `p`. -/
def extractColDomain (col : Nat) : Pred → ValueDomain
  | .and a b => (extractColDomain col a).intersect (extractColDomain col b)
  | .isNull (.col c) => if c == col then ⟨[], true⟩ else ValueDomain.universal
  | .neg (.isNull (.col c)) => if c == col then ⟨[⟨none, none⟩], false⟩ else ValueDomain.universal
  | .eq (.col c) (.lit v) | .eq (.lit v) (.col c) =>
    if c == col then
      if v == .null then ValueDomain.empty
      else ValueDomain.singleton v
    else ValueDomain.universal
  | .notDistinct (.col c) (.lit v) | .notDistinct (.lit v) (.col c) =>
    if c == col then ValueDomain.singleton v else ValueDomain.universal
  | .gt (.col c) (.lit v) =>
    if c == col then
      if v == .null then ValueDomain.empty
      else ⟨[⟨some ⟨v, false⟩, none⟩], false⟩
    else ValueDomain.universal
  | .gt (.lit v) (.col c) =>
    if c == col then
      if v == .null then ValueDomain.empty
      else ⟨[⟨none, some ⟨v, false⟩⟩], false⟩
    else ValueDomain.universal
  | _ => ValueDomain.universal

private theorem universal_contains (v : Cell) : ValueDomain.universal.contains v = true := by
  unfold ValueDomain.universal ValueDomain.contains
  by_cases hv : v = .null <;> simp [hv, Interval.contains]

theorem extractColDomain_sound (col : Nat) (p : Pred) (r : Row)
    (hp : test p r = true) :
    (extractColDomain col p).contains (Row.atCol r col) = true := by
  induction p with
  | and a b iha ihb =>
    rw [test_and, Bool.and_eq_true] at hp
    exact ValueDomain.intersect_sound _ _ _ (iha hp.1) (ihb hp.2)
  | isNull e =>
    cases e with
    | col c =>
      simp only [extractColDomain]
      by_cases hc : c = col
      · subst hc
        have hnull : Row.atCol r c = .null := by
          have hp' := (testTrue_iff _ r).mp hp
          rw [Pred.eval] at hp'
          exact of_decide_eq_true (Option.some.inj hp')
        simp [ValueDomain.contains, hnull]
      · simp [hc, universal_contains]
    | _ => exact universal_contains _
  | neg q =>
    cases q with
    | isNull e =>
      cases e with
      | col c =>
        simp only [extractColDomain]
        by_cases hc : c = col
        · subst hc
          have hnn : Row.atCol r c ≠ .null := by
            intro hnull
            simp [test, Pred.eval, Expr.eval, hnull, Truth.neg, Truth.accept] at hp
          simp [ValueDomain.contains, Interval.contains, hnn]
        · simp [hc, universal_contains]
      | _ => exact universal_contains _
    | _ => exact universal_contains _
  | eq a b =>
    have ⟨hna, hab⟩ := (Pred.eq_spec r a b).mp ((testTrue_iff _ r).mp hp)
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [extractColDomain]
        by_cases hc : c = col
        · subst hc
          have hcv : Row.atCol r c = v := hab
          have hvnn : v ≠ .null := by rw [← hcv]; exact hna
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hvnn]
          rw [hcv]
          exact ValueDomain.singleton_contains_self v
        · simp [hc, universal_contains]
      | _ => exact universal_contains _
    | lit v =>
      cases b with
      | col c =>
        simp only [extractColDomain]
        by_cases hc : c = col
        · subst hc
          have hcv : Row.atCol r c = v := hab.symm
          have hvnn : v ≠ .null := hna
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hvnn]
          rw [hcv]
          exact ValueDomain.singleton_contains_self v
        · simp [hc, universal_contains]
      | _ => exact universal_contains _
    | _ => exact universal_contains _
  | notDistinct a b =>
    have hab : a.eval r = b.eval r := (test_notDistinct_iff r a b).mp hp
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [extractColDomain]
        by_cases hc : c = col
        · subst hc
          simp only [beq_self_eq_true, ↓reduceIte]
          have hcv : Row.atCol r c = v := hab
          rw [hcv]
          exact ValueDomain.singleton_contains_self v
        · simp [hc, universal_contains]
      | _ => exact universal_contains _
    | lit v =>
      cases b with
      | col c =>
        simp only [extractColDomain]
        by_cases hc : c = col
        · subst hc
          simp only [beq_self_eq_true, ↓reduceIte]
          have hcv : Row.atCol r c = v := hab.symm
          rw [hcv]
          exact ValueDomain.singleton_contains_self v
        · simp [hc, universal_contains]
      | _ => exact universal_contains _
    | _ => exact universal_contains _
  | gt a b =>
    have hgt : cellGt (a.eval r) (b.eval r) = true := cellGt_of_test_gt hp
    cases a with
    | col c =>
      cases b with
      | lit v =>
        simp only [extractColDomain]
        by_cases hc : c = col
        · subst hc
          simp only [Expr.eval] at hgt
          have hle : cellLe v (Row.atCol r c) = true := cellLe_of_cellGt hgt
          have hvnn : v ≠ .null := ne_null_of_cellLe_left hle
          have hcnn : Row.atCol r c ≠ .null := ne_null_of_cellLe_right hle
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hvnn]
          simp [ValueDomain.contains, Interval.contains, Bound.containsLower, hcnn, hgt]
        · simp [hc, universal_contains]
      | _ => exact universal_contains _
    | lit v =>
      cases b with
      | col c =>
        simp only [extractColDomain]
        by_cases hc : c = col
        · subst hc
          simp only [Expr.eval] at hgt
          have hle : cellLe (Row.atCol r c) v = true := cellLe_of_cellGt hgt
          have hcnn : Row.atCol r c ≠ .null := ne_null_of_cellLe_left hle
          have hvnn : v ≠ .null := ne_null_of_cellLe_right hle
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hvnn]
          simp [ValueDomain.contains, Interval.contains, Bound.containsUpper, hcnn, hgt]
        · simp [hc, universal_contains]
      | _ => exact universal_contains _
    | _ => exact universal_contains _
  | _ => exact universal_contains _

/-! ## 3. Partition Exclusion (Contradicting Constraints & Domain Emptiness) -/

/-- Check whether `seg` can be excluded for predicate `p` via domain intersection emptiness
against any of `seg`'s recorded column zone maps. -/
def excludeByDomain (seg : Segment) (p : Pred) : Bool :=
  seg.zones.any fun entry =>
    ((ValueDomain.ofZoneMap entry.2).intersect (extractColDomain entry.1 p)).isEmpty

theorem excludeByDomain_sound (seg : Segment) (hvalid : seg.Valid) (p : Pred)
    (hex : excludeByDomain seg p = true) :
    ∀ r ∈ seg.rows, test p r = false := by
  unfold excludeByDomain at hex
  rw [List.any_eq_true] at hex
  rcases hex with ⟨⟨col, zm⟩, hmem, hemp⟩
  intro r hr
  by_contra hne
  have hp : test p r = true := Bool.eq_true_of_not_eq_false hne
  have hzm : zm.Valid col seg.rows := hvalid (col, zm) hmem
  have h1 : (ValueDomain.ofZoneMap zm).contains (Row.atCol r col) = true :=
    ValueDomain.ofZoneMap_sound hzm r hr
  have h2 : (extractColDomain col p).contains (Row.atCol r col) = true :=
    extractColDomain_sound col p r hp
  have h3 := ValueDomain.intersect_sound _ _ _ h1 h2
  rw [ValueDomain.isEmpty_sound _ hemp] at h3
  cases h3

/-- Combined certified partition exclusion check:
returns `true` if `constraint ∧ p` is contradictory (via `Pred.isContradiction` or
`Pred.rangeContradiction`), or `decideSegment seg p == .skip`, or `excludeByDomain seg p`. -/
def excludePartition (constraint : Pred) (seg : Segment) (p : Pred) : Bool :=
  let combined := Pred.and constraint p
  combined.isContradiction ||
  Pred.rangeContradiction combined.conjuncts ||
  (decideSegment seg p == .skip) ||
  excludeByDomain seg p

theorem excludePartition_sound (constraint : Pred) (seg : Segment) (p : Pred)
    (hvalid : seg.Valid)
    (hconstr : ∀ r ∈ seg.rows, test constraint r = true)
    (hex : excludePartition constraint seg p = true) :
    ∀ r ∈ seg.rows, test p r = false := by
  unfold excludePartition at hex
  simp only [Bool.or_eq_true, beq_iff_eq] at hex
  rcases hex with ((hcontra | hrange) | hskip) | hdom
  · intro r hr
    have hc := Pred.isContradiction_sound (.and constraint p) r hcontra
    rw [test_and, hconstr r hr, Bool.true_and] at hc
    exact hc
  · intro r hr
    by_contra hne
    have hp : test p r = true := Bool.eq_true_of_not_eq_false hne
    have hcomb : test (.and constraint p) r = true := by
      rw [test_and, hconstr r hr, hp]; rfl
    rw [← Pred.test_conjuncts] at hcomb
    exact Pred.rangeContradiction_sound _ r (List.all_eq_true.mp hcomb) hrange
  · have hsound := decideSegment_sound seg hvalid p
    rw [hskip] at hsound
    exact hsound
  · exact excludeByDomain_sound seg hvalid p hdom

theorem filter_eq_nil_of_excludePartition (constraint : Pred) (seg : Segment) (p : Pred)
    (hvalid : seg.Valid)
    (hconstr : ∀ r ∈ seg.rows, test constraint r = true)
    (hex : excludePartition constraint seg p = true) :
    seg.rows.filter (test p) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr
  simp [excludePartition_sound constraint seg p hvalid hconstr hex r hr]

/-! ## 4. Partition-Specific Residual Simplification -/

/-- Simplify predicate `p` specifically for a partition satisfying `constraint` and
valid summary `seg`, removing guaranteed-true conjuncts (via `Pred.implies` and
`decideSegment == .acceptAll`) and short-circuiting guaranteed-false subpredicates. -/
def simplifyForPartition (constraint : Pred) (seg : Segment) : Pred → Pred
  | .and a b =>
    let p := Pred.and a b
    if constraint.implies p || (decideSegment seg p == .acceptAll) then
      .const true
    else if excludePartition constraint seg p then
      .const false
    else
      let a' := simplifyForPartition constraint seg a
      let b' := simplifyForPartition constraint seg b
      if a' == .const false || b' == .const false then .const false
      else if a' == .const true then b'
      else if b' == .const true then a'
      else .and a' b'
  | .or a b =>
    let p := Pred.or a b
    if constraint.implies p || (decideSegment seg p == .acceptAll) then
      .const true
    else if excludePartition constraint seg p then
      .const false
    else
      let a' := simplifyForPartition constraint seg a
      let b' := simplifyForPartition constraint seg b
      if a' == .const true || b' == .const true then .const true
      else if a' == .const false then b'
      else if b' == .const false then a'
      else .or a' b'
  | p =>
    if constraint.implies p || (decideSegment seg p == .acceptAll) then
      .const true
    else if excludePartition constraint seg p then
      .const false
    else p

theorem simplifyForPartition_sound (constraint : Pred) (seg : Segment) (p : Pred)
    (hvalid : seg.Valid)
    (hconstr : ∀ r ∈ seg.rows, test constraint r = true) :
    ∀ r ∈ seg.rows, test (simplifyForPartition constraint seg p) r = test p r := by
  induction p with
  | and a b iha ihb =>
    intro r hr
    unfold simplifyForPartition
    dsimp only
    split
    · next ht =>
      rw [Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with himp | hacc
      · symm; exact Pred.implies_sound constraint (.and a b) r himp (hconstr r hr)
      · have hs := decideSegment_sound seg hvalid (.and a b)
        rw [hacc] at hs
        symm; exact hs r hr
    · split
      · next hex =>
        symm; exact excludePartition_sound constraint seg (.and a b) hvalid hconstr hex r hr
      · have ha := iha r hr
        have hb := ihb r hr
        split
        · next hf =>
          rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hf
          rcases hf with hfa | hfb
          · rw [hfa] at ha; rw [test_and, ← ha]; rfl
          · rw [hfb] at hb; rw [test_and, ← hb]; simp [test, Pred.eval, Truth.accept]
        · split
          · next hta =>
            have hta' : simplifyForPartition constraint seg a = .const true := eq_of_beq hta
            rw [hta'] at ha; rw [test_and, ← ha, hb]; simp [test, Pred.eval, Truth.accept]
          · split
            · next htb =>
              have htb' : simplifyForPartition constraint seg b = .const true := eq_of_beq htb
              rw [htb'] at hb; rw [test_and, ← hb, ha]; simp [test, Pred.eval, Truth.accept]
            · rw [test_and, test_and, ha, hb]
  | or a b iha ihb =>
    intro r hr
    unfold simplifyForPartition
    dsimp only
    split
    · next ht =>
      rw [Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with himp | hacc
      · symm; exact Pred.implies_sound constraint (.or a b) r himp (hconstr r hr)
      · have hs := decideSegment_sound seg hvalid (.or a b)
        rw [hacc] at hs
        symm; exact hs r hr
    · split
      · next hex =>
        symm; exact excludePartition_sound constraint seg (.or a b) hvalid hconstr hex r hr
      · have ha := iha r hr
        have hb := ihb r hr
        split
        · next ht =>
          rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at ht
          rcases ht with hta | htb
          · rw [hta] at ha; rw [test_or, ← ha]; rfl
          · rw [htb] at hb; rw [test_or, ← hb]; simp [test, Pred.eval, Truth.accept]
        · split
          · next hfa =>
            have hfa' : simplifyForPartition constraint seg a = .const false := eq_of_beq hfa
            rw [hfa'] at ha; rw [test_or, ← ha, hb]; simp [test, Pred.eval, Truth.accept]
          · split
            · next hfb =>
              have hfb' : simplifyForPartition constraint seg b = .const false := eq_of_beq hfb
              rw [hfb'] at hb; rw [test_or, ← hb, ha]; simp [test, Pred.eval, Truth.accept]
            · rw [test_or, test_or, ha, hb]
  | const _ | unknown | isNull _ | notDistinct _ _ | gt _ _ | eq _ _ | neg _ =>
    intro r hr
    unfold simplifyForPartition
    split
    · next ht =>
      rw [Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with himp | hacc
      · symm; exact Pred.implies_sound constraint _ r himp (hconstr r hr)
      · symm; exact (hacc ▸ decideSegment_sound seg hvalid _) r hr
    · split
      · next hex =>
        symm; exact excludePartition_sound constraint seg _ hvalid hconstr hex r hr
      · rfl

theorem filter_simplifyForPartition (constraint : Pred) (seg : Segment) (p : Pred)
    (hvalid : seg.Valid)
    (hconstr : ∀ r ∈ seg.rows, test constraint r = true) :
    seg.rows.filter (test (simplifyForPartition constraint seg p)) =
      seg.rows.filter (test p) :=
  List.filter_congr (simplifyForPartition_sound constraint seg p hvalid hconstr)

/-! ## 2. Heterogeneous Partition Reasoning -/

/-- Binding recording that column `dstCol` stores `transform(srcCol)` within a partition. -/
structure TransformBinding where
  srcCol : Nat
  dstCol : Nat
  transform : Transform
  deriving Repr, DecidableEq, Hashable

/-- Per-partition partitioning scheme (independent across partitions of the same table). -/
structure PartitionScheme where
  bindings : List TransformBinding := []
  constraint : Pred := .const true
  deriving Repr, DecidableEq, Hashable

/-- A storage partition paired with its own independent `PartitionScheme` and validity proofs. -/
structure HeterogeneousPartition where
  part : Partition
  scheme : PartitionScheme
  bindingsValid : ∀ b ∈ scheme.bindings, ∀ r ∈ part.summary.rows,
    Row.atCol r b.dstCol = b.transform.eval (Row.atCol r b.srcCol)
  constraintValid : ∀ r ∈ part.summary.rows, test scheme.constraint r = true

/-- Enrich query predicate `p` with all transform-inferred predicates for `scheme`. -/
def PartitionScheme.enrichPred (scheme : PartitionScheme) (p : Pred) : Pred :=
  scheme.bindings.foldl
    (fun acc b => .and acc (inferTransformedPred b.transform b.srcCol b.dstCol p))
    p

theorem HeterogeneousPartition.enrichPred_sound (hp : HeterogeneousPartition) (p : Pred) :
    ∀ r ∈ hp.part.summary.rows, test (hp.scheme.enrichPred p) r = test p r := by
  intro r hr
  have hfold : ∀ (bs : List TransformBinding) (acc : Pred),
      (∀ b ∈ bs, Row.atCol r b.dstCol = b.transform.eval (Row.atCol r b.srcCol)) →
      (test p r = true → test acc r = true) →
      (test acc r = true → test p r = true) →
      test (bs.foldl (fun a b => .and a (inferTransformedPred b.transform b.srcCol b.dstCol p)) acc) r =
        test p r := by
    intro bs
    induction bs with
    | nil =>
      intro acc _ h1 h2
      apply Bool.eq_iff_iff.mpr
      exact ⟨h2, h1⟩
    | cons b rest ih =>
      intro acc hbs h1 h2
      simp only [List.foldl_cons]
      apply ih
      · intro b' hb'; exact hbs b' (List.mem_cons_of_mem _ hb')
      · intro hpr
        rw [test_and, h1 hpr, Bool.true_and]
        exact inferTransformedPred_sound b.transform b.srcCol b.dstCol p r
          (hbs b (List.mem_cons_self ..)) hpr
      · intro hand
        rw [test_and, Bool.and_eq_true] at hand
        exact h2 hand.1
  exact hfold hp.scheme.bindings p
    (fun b hb => hp.bindingsValid b hb r hr) id id

/-- Check whether heterogeneous partition `hp` is excluded for query predicate `p`
under its own independent scheme. -/
def HeterogeneousPartition.isExcluded (hp : HeterogeneousPartition) (p : Pred) : Bool :=
  let enriched := hp.scheme.enrichPred p
  excludePartition hp.scheme.constraint hp.part.summary enriched

theorem HeterogeneousPartition.isExcluded_sound (hp : HeterogeneousPartition) (p : Pred)
    (hex : hp.isExcluded p = true) :
    ∀ r ∈ hp.part.summary.rows, test p r = false := by
  intro r hr
  have h1 := excludePartition_sound hp.scheme.constraint hp.part.summary
    (hp.scheme.enrichPred p) hp.part.valid hp.constraintValid hex r hr
  rwa [hp.enrichPred_sound p r hr] at h1

/-- Logical table formed by concatenating heterogeneous partitions. -/
def concatHeterogeneous (parts : List HeterogeneousPartition) : Table :=
  parts.flatMap (fun hp => hp.part.summary.rows)

/-- Prune excluded partitions from a heterogeneous partition list. -/
def prunePartitions (parts : List HeterogeneousPartition) (p : Pred) :
    List HeterogeneousPartition :=
  parts.filter (fun hp => !hp.isExcluded p)

theorem prunePartitions_sound (parts : List HeterogeneousPartition) (p : Pred) :
    (concatHeterogeneous (prunePartitions parts p)).filter (test p) =
      (concatHeterogeneous parts).filter (test p) := by
  induction parts with
  | nil => rfl
  | cons hp rest ih =>
    unfold prunePartitions concatHeterogeneous at ih ⊢
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    cases hex : hp.isExcluded p with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.flatMap_cons, List.filter_append]
      rw [ih]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnil : hp.part.summary.rows.filter (test p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        simp [hp.isExcluded_sound p hex r hr]
      rw [hnil, List.nil_append, ih]

/-! ## 5. Partition-Specific Plan Specialization -/

/-- Specialized per-partition physical execution plan. -/
inductive PartitionPlan where
  | empty
  | fullScan
  | pointLookup (pred : Pred)
  | residualScan (pred : Pred)
  deriving Repr, DecidableEq, Hashable

/-- Specialize the execution plan for a single heterogeneous partition `hp` and query `p`:
- `.empty` when excluded or simplified to `false`
- `.fullScan` when simplified to `true` (all rows guaranteed to match)
- `.pointLookup q` when `hp.part.suffixIndex` can answer the simplified residual `q`
- `.residualScan q` otherwise. -/
def specializePartitionPlan (hp : HeterogeneousPartition) (p : Pred) : PartitionPlan :=
  let enriched := hp.scheme.enrichPred p
  if excludePartition hp.scheme.constraint hp.part.summary enriched then
    .empty
  else
    let q := simplifyForPartition hp.scheme.constraint hp.part.summary p
    if q == .const false then .empty
    else if q == .const true then .fullScan
    else if (hp.part.probe q).isSome then .pointLookup q
    else .residualScan q

/-- Execute a specialized `PartitionPlan` on partition `hp`. -/
def PartitionPlan.exec (hp : HeterogeneousPartition) : PartitionPlan → Table
  | .empty => []
  | .fullScan => hp.part.summary.rows
  | .pointLookup q =>
    match hp.part.probe q with
    | some hit => hit.val
    | none => hp.part.scan q
  | .residualScan q => hp.part.scan q

theorem specializePartitionPlan_sound (hp : HeterogeneousPartition) (p : Pred) :
    (specializePartitionPlan hp p).exec hp = hp.part.summary.rows.filter (test p) := by
  unfold specializePartitionPlan
  dsimp only
  split
  · next hex =>
    simp only [PartitionPlan.exec]
    symm
    rw [List.filter_eq_nil_iff]
    intro r hr
    have h1 := excludePartition_sound hp.scheme.constraint hp.part.summary
      (hp.scheme.enrichPred p) hp.part.valid hp.constraintValid hex r hr
    rw [hp.enrichPred_sound p r hr] at h1
    simp [h1]
  · have hsimp := filter_simplifyForPartition hp.scheme.constraint hp.part.summary p
      hp.part.valid hp.constraintValid
    split
    · next hf =>
      have hfq : simplifyForPartition hp.scheme.constraint hp.part.summary p = .const false :=
        eq_of_beq hf
      simp only [PartitionPlan.exec]
      rw [← hsimp, hfq]
      symm
      rw [List.filter_eq_nil_iff]
      intro _ _; simp [test, Pred.eval, Truth.accept]
    · split
      · next ht =>
        have htq : simplifyForPartition hp.scheme.constraint hp.part.summary p = .const true :=
          eq_of_beq ht
        simp only [PartitionPlan.exec]
        rw [← hsimp, htq]
        symm
        exact List.filter_eq_self.mpr (fun _ _ => rfl)
      · split
        · simp only [PartitionPlan.exec]
          cases hpr : hp.part.probe (simplifyForPartition hp.scheme.constraint hp.part.summary p) with
          | none => dsimp only; rw [hp.part.scan_correct, hsimp]
          | some hit => dsimp only; rw [hit.property, hsimp]
        · simp only [PartitionPlan.exec]
          rw [hp.part.scan_correct, hsimp]

/-- Scan a heterogeneous partition using its specialized plan. -/
def HeterogeneousPartition.scan (hp : HeterogeneousPartition) (p : Pred) : Table :=
  (specializePartitionPlan hp p).exec hp

theorem HeterogeneousPartition.scan_correct (hp : HeterogeneousPartition) (p : Pred) :
    hp.scan p = hp.part.summary.rows.filter (test p) :=
  specializePartitionPlan_sound hp p

/-- A multi-partition specialized plan pairing each partition with its own subplan. -/
abbrev SpecializedPlan := List (HeterogeneousPartition × PartitionPlan)

/-- Specialize plans independently for every partition in `parts`. -/
def specializeAll (parts : List HeterogeneousPartition) (p : Pred) : SpecializedPlan :=
  parts.map fun hp => (hp, specializePartitionPlan hp p)

/-- Execute a multi-partition specialized plan. -/
def SpecializedPlan.exec (plan : SpecializedPlan) : Table :=
  plan.flatMap fun entry => entry.2.exec entry.1

theorem specializeAll_sound (parts : List HeterogeneousPartition) (p : Pred) :
    (specializeAll parts p).exec = (concatHeterogeneous parts).filter (test p) := by
  unfold specializeAll SpecializedPlan.exec concatHeterogeneous
  rw [List.flatMap_map, List.filter_flatMap]
  exact ListCompat.flatMap_congr fun hp _ => specializePartitionPlan_sound hp p

/-- Scan a list of heterogeneous partitions independently and concatenate results. -/
def scanHeterogeneous (parts : List HeterogeneousPartition) (p : Pred) : Table :=
  (specializeAll parts p).exec

theorem scanHeterogeneous_eq_filter (parts : List HeterogeneousPartition) (p : Pred) :
    scanHeterogeneous parts p = (concatHeterogeneous parts).filter (test p) :=
  specializeAll_sound parts p

/-! ## 6. Hierarchical Pruning (Recursive Partitions → Segments → Blocks) -/

/-- Recursive multi-level storage hierarchy (e.g., table → partitions → segments → blocks). -/
inductive StorageTree where
  | block (seg : Segment)
  | node (summary : Segment) (constraint : Pred) (children : List StorageTree)

/-- Flattened logical table represented by a `StorageTree`. -/
def StorageTree.rows : StorageTree → Table
  | .block seg => seg.rows
  | .node _ _ children => children.flatMap StorageTree.rows

/-- Recursive validity invariant for a `StorageTree`. -/
def StorageTree.Valid : StorageTree → Prop
  | .block seg => seg.Valid
  | .node summary constraint children =>
    summary.Valid ∧
    summary.rows = children.flatMap StorageTree.rows ∧
    (∀ r ∈ summary.rows, test constraint r = true) ∧
    (∀ c ∈ children, c.Valid)

/-- Recursive hierarchical pruning scan: at each level, attempts exclusion, residual
simplification, and full-subtree acceptance before descending to children. -/
def StorageTree.pruneScan : StorageTree → Pred → Table
  | .block seg, p => scanSegment p seg
  | .node summary constraint children, p =>
    if excludePartition constraint summary p then
      []
    else
      let q := simplifyForPartition constraint summary p
      if q == .const false then []
      else if q == .const true then summary.rows
      else children.flatMap (fun c => c.pruneScan q)

theorem StorageTree.pruneScan_eq_filter :
    ∀ (t : StorageTree), t.Valid → ∀ (p : Pred), t.pruneScan p = t.rows.filter (test p)
  | .block seg, hvalid, p => by
    simp only [StorageTree.Valid, StorageTree.pruneScan, StorageTree.rows] at hvalid ⊢
    exact scanSegment_eq_filter p seg hvalid
  | .node summary constraint children, hvalid, p => by
    simp only [StorageTree.Valid] at hvalid
    rcases hvalid with ⟨hsumValid, hrowsEq, hconstr, hchildValid⟩
    simp only [StorageTree.pruneScan, StorageTree.rows]
    split
    · next hex =>
      symm
      rw [← hrowsEq]
      exact filter_eq_nil_of_excludePartition constraint summary p hsumValid hconstr hex
    · have hsimp := filter_simplifyForPartition constraint summary p hsumValid hconstr
      split
      · next hf =>
        have hfq : simplifyForPartition constraint summary p = .const false := eq_of_beq hf
        rw [← hrowsEq, ← hsimp, hfq]
        symm
        rw [List.filter_eq_nil_iff]
        intro _ _; simp [test, Pred.eval, Truth.accept]
      · split
        · next ht =>
          have htq : simplifyForPartition constraint summary p = .const true := eq_of_beq ht
          rw [← hrowsEq, ← hsimp, htq]
          symm
          exact List.filter_eq_self.mpr (fun _ _ => rfl)
        · rw [← hrowsEq, ← hsimp, hrowsEq, List.filter_flatMap]
          exact ListCompat.flatMap_congr fun c hc =>
            StorageTree.pruneScan_eq_filter c (hchildValid c hc) _
termination_by t => sizeOf t
decreasing_by
  have hlt : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

/-- Construct a 2-level `StorageTree` (partition → groups/blocks) from a `Storage.Partition`. -/
def StorageTree.ofPartition (part : Partition) (constraint : Pred := .const true) : StorageTree :=
  .node part.summary constraint (part.groups.map StorageTree.block)

theorem StorageTree.ofPartition_valid (part : Partition) (constraint : Pred)
    (hconstr : ∀ r ∈ part.summary.rows, test constraint r = true) :
    (StorageTree.ofPartition part constraint).Valid := by
  simp only [StorageTree.ofPartition, StorageTree.Valid]
  refine ⟨part.valid, ?_, hconstr, ?_⟩
  · simp only [List.flatMap_map, StorageTree.rows]
    exact part.grouped.symm
  · intro c hc
    rcases List.mem_map.mp hc with ⟨g, hg, rfl⟩
    simp only [StorageTree.Valid]
    exact part.certified g hg

/-- Telemetry counters for hierarchical pruning across tree levels. -/
structure HierarchicalStats where
  nodesPruned : Nat := 0
  nodesAcceptedAll : Nat := 0
  nodesDescended : Nat := 0
  blocksScanned : Nat := 0
  deriving Repr, DecidableEq, Hashable

def HierarchicalStats.add (a b : HierarchicalStats) : HierarchicalStats :=
  { nodesPruned := a.nodesPruned + b.nodesPruned
    nodesAcceptedAll := a.nodesAcceptedAll + b.nodesAcceptedAll
    nodesDescended := a.nodesDescended + b.nodesDescended
    blocksScanned := a.blocksScanned + b.blocksScanned }

/-- Hierarchical pruning scan that also collects per-level pruning telemetry. -/
def StorageTree.pruneScanWithStats : StorageTree → Pred → Table × HierarchicalStats
  | .block seg, p =>
    (scanSegment p seg, { blocksScanned := 1 })
  | .node summary constraint children, p =>
    if excludePartition constraint summary p then
      ([], { nodesPruned := 1 })
    else
      let q := simplifyForPartition constraint summary p
      if q == .const false then
        ([], { nodesPruned := 1 })
      else if q == .const true then
        (summary.rows, { nodesAcceptedAll := 1 })
      else
        let rec go : List StorageTree → Table × HierarchicalStats
          | [] => ([], { nodesDescended := 1 })
          | c :: cs =>
            let (outC, stC) := c.pruneScanWithStats q
            let (outRest, stRest) := go cs
            (outC ++ outRest, stC.add stRest)
        go children

private theorem go_fst_eq (children : List StorageTree) (q : Pred) :
    (StorageTree.pruneScanWithStats.go q children).1 =
      children.flatMap (fun c => (c.pruneScanWithStats q).1) := by
  induction children with
  | nil => rfl
  | cons c cs ih =>
    simp only [StorageTree.pruneScanWithStats.go, List.flatMap_cons, ih]

theorem StorageTree.pruneScanWithStats_fst :
    ∀ (t : StorageTree) (p : Pred), (t.pruneScanWithStats p).1 = t.pruneScan p
  | .block _, _ => by simp [StorageTree.pruneScanWithStats, StorageTree.pruneScan]
  | .node summary constraint children, p => by
    simp only [StorageTree.pruneScanWithStats, StorageTree.pruneScan]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [go_fst_eq]
          exact ListCompat.flatMap_congr fun c hc =>
            StorageTree.pruneScanWithStats_fst c _
termination_by t _ => sizeOf t
decreasing_by
  have hlt : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

theorem StorageTree.pruneScanWithStats_eq_filter (t : StorageTree) (hvalid : t.Valid) (p : Pred) :
    (t.pruneScanWithStats p).1 = t.rows.filter (test p) := by
  rw [t.pruneScanWithStats_fst p]
  exact t.pruneScan_eq_filter hvalid p

/-! ## 8. Correlated Domain Reasoning & `DAG.Property` Integration -/

/-- Multi-column correlation invariants used to derive pruning predicates across columns. -/
inductive ColumnCorrelation where
  /-- Order correlation: `col c1 ≤ col c2` (non-null comparable cells) for every row. -/
  | le (c1 c2 : Nat)
  /-- Strict order correlation: `col c1 < col c2` for every row. -/
  | lt (c1 c2 : Nat)
  /-- Equality correlation: `col c1 = col c2` (identical cell) for every row. -/
  | eq (c1 c2 : Nat)
  /-- Bounded numeric offset correlation: `c1 + lo ≤ c2 ≤ c1 + hi` for every row. -/
  | offsetBounds (c1 c2 : Nat) (lo hi : ℚ)
  /-- Functional/transform correlation: `col c2 = t(col c1)` for every row. -/
  | transform (c1 c2 : Nat) (t : Transform)
  deriving Repr, DecidableEq, Hashable

/-- Semantic validity of a `ColumnCorrelation` on a table `rows`. -/
def ColumnCorrelation.Holds (corr : ColumnCorrelation) (rows : Table) : Prop :=
  match corr with
  | .le c1 c2 => ∀ r ∈ rows, cellLe (Row.atCol r c1) (Row.atCol r c2) = true
  | .lt c1 c2 => ∀ r ∈ rows, cellGt (Row.atCol r c2) (Row.atCol r c1) = true
  | .eq c1 c2 => ∀ r ∈ rows, Row.atCol r c1 = Row.atCol r c2
  | .offsetBounds c1 c2 lo hi =>
    ∀ r ∈ rows, ∃ q1 q2 : ℚ,
      Row.atCol r c1 = .num q1 ∧ Row.atCol r c2 = .num q2 ∧ q1 + lo ≤ q2 ∧ q2 ≤ q1 + hi
  | .transform c1 c2 t =>
    ∀ r ∈ rows, Row.atCol r c2 = t.eval (Row.atCol r c1)

private def ColumnCorrelation.inferPredLeaf (corr : ColumnCorrelation) (p : Pred) : Pred :=
  match corr with
  | .transform c1 c2 t => inferTransformedPred t c1 c2 p
  | .le c1 c2 =>
    match p with
    | .gt (.col c) (.lit v) => if c == c1 then .gt (.col c2) (.lit v) else .const true
    | .gt (.lit v) (.col c) => if c == c2 then .gt (.lit v) (.col c1) else .const true
    | _ =>
      match p.eqLit? with
      | some (.col c, v) =>
        if v == .null then .const true
        else if c == c1 then .neg (.gt (.lit v) (.col c2))
        else if c == c2 then .neg (.gt (.col c1) (.lit v))
        else .const true
      | _ => .const true
  | .lt c1 c2 =>
    match p with
    | .gt (.col c) (.lit v) => if c == c1 then .gt (.col c2) (.lit v) else .const true
    | .gt (.lit v) (.col c) => if c == c2 then .gt (.lit v) (.col c1) else .const true
    | _ =>
      match p.eqLit? with
      | some (.col c, v) =>
        if v == .null then .const true
        else if c == c1 then .gt (.col c2) (.lit v)
        else if c == c2 then .gt (.lit v) (.col c1)
        else .const true
      | _ => .const true
  | .eq c1 c2 =>
    match p with
    | .gt (.col c) (.lit v) =>
      if c == c1 then .gt (.col c2) (.lit v)
      else if c == c2 then .gt (.col c1) (.lit v)
      else .const true
    | .gt (.lit v) (.col c) =>
      if c == c1 then .gt (.lit v) (.col c2)
      else if c == c2 then .gt (.lit v) (.col c1)
      else .const true
    | .isNull (.col c) =>
      if c == c1 then .isNull (.col c2)
      else if c == c2 then .isNull (.col c1)
      else .const true
    | _ =>
      match p.eqLit? with
      | some (.col c, v) =>
        if c == c1 then .notDistinct (.col c2) (.lit v)
        else if c == c2 then .notDistinct (.col c1) (.lit v)
        else .const true
      | _ => .const true
  | .offsetBounds c1 c2 lo hi =>
    match p with
    | .gt (.col c) (.lit (.scalar (.num v))) =>
      if c == c1 then .gt (.col c2) (.lit (.num (v + lo)))
      else if c == c2 then .gt (.col c1) (.lit (.num (v - hi)))
      else .const true
    | .gt (.lit (.scalar (.num v))) (.col c) =>
      if c == c2 then .gt (.lit (.num (v - lo))) (.col c1)
      else if c == c1 then .gt (.lit (.num (v + hi))) (.col c2)
      else .const true
    | _ =>
      match p.eqLit? with
      | some (.col c, .scalar (.num v)) =>
        if c == c1 then
          .and (.neg (.gt (.lit (.num (v + lo))) (.col c2)))
               (.neg (.gt (.col c2) (.lit (.num (v + hi)))))
        else if c == c2 then
          .and (.neg (.gt (.lit (.num (v - hi))) (.col c1)))
               (.neg (.gt (.col c1) (.lit (.num (v - lo)))))
        else .const true
      | _ => .const true

/-- Derive a cross-column pruning predicate from a `ColumnCorrelation` and query predicate `p`. -/
def ColumnCorrelation.inferPred (corr : ColumnCorrelation) : Pred → Pred
  | .and a b => .and (corr.inferPred a) (corr.inferPred b)
  | .or a b => .or (corr.inferPred a) (corr.inferPred b)
  | p => corr.inferPredLeaf p

private theorem inferEqLit_le_sound {c1 c2 : Nat} {p : Pred} {r : Row}
    (hle : cellLe (Row.atCol r c1) (Row.atCol r c2) = true)
    (hp : test p r = true) :
    test (match p.eqLit? with
      | some (.col c, v) =>
        if v == .null then .const true
        else if c == c1 then .neg (.gt (.lit v) (.col c2))
        else if c == c2 then .neg (.gt (.col c1) (.lit v))
        else .const true
      | _ => .const true) r = true := by
  cases heq : p.eqLit? with
  | none => rfl
  | some cv =>
    rcases cv with ⟨e, v⟩
    cases e with
    | col c =>
      dsimp only
      by_cases hv : v = .null
      · simp [hv]; rfl
      · simp only [beq_iff_eq, hv, ↓reduceIte]
        by_cases h1 : c = c1
        · subst h1
          simp only [↓reduceIte]
          have hsrc : Row.atCol r c = v := Pred.eqLit?_sound heq hp
          apply test_neg_gt_of_cellLe
          simp only [Expr.eval, ← hsrc]
          exact hle
        · simp only [h1, ↓reduceIte]
          by_cases h2 : c = c2
          · subst h2
            simp only [↓reduceIte]
            have hsrc : Row.atCol r c = v := Pred.eqLit?_sound heq hp
            apply test_neg_gt_of_cellLe
            simp only [Expr.eval, ← hsrc]
            exact hle
          · simp [h2]; rfl
    | _ => rfl

private theorem inferEqLit_lt_sound {c1 c2 : Nat} {p : Pred} {r : Row}
    (hlt : cellGt (Row.atCol r c2) (Row.atCol r c1) = true)
    (hp : test p r = true) :
    test (match p.eqLit? with
      | some (.col c, v) =>
        if v == .null then .const true
        else if c == c1 then .gt (.col c2) (.lit v)
        else if c == c2 then .gt (.lit v) (.col c1)
        else .const true
      | _ => .const true) r = true := by
  cases heq : p.eqLit? with
  | none => rfl
  | some cv =>
    rcases cv with ⟨e, v⟩
    cases e with
    | col c =>
      dsimp only
      by_cases hv : v = .null
      · simp [hv]; rfl
      · simp only [beq_iff_eq, hv, ↓reduceIte]
        by_cases h1 : c = c1
        · subst h1
          simp only [↓reduceIte]
          have hsrc : Row.atCol r c = v := Pred.eqLit?_sound heq hp
          apply test_gt_of_cellGt
          simp only [Expr.eval, ← hsrc]
          exact hlt
        · simp only [h1, ↓reduceIte]
          by_cases h2 : c = c2
          · subst h2
            simp only [↓reduceIte]
            have hsrc : Row.atCol r c = v := Pred.eqLit?_sound heq hp
            apply test_gt_of_cellGt
            simp only [Expr.eval, ← hsrc]
            exact hlt
          · simp [h2]; rfl
    | _ => rfl

private theorem inferEqLit_eq_sound {c1 c2 : Nat} {p : Pred} {r : Row}
    (heqc : Row.atCol r c1 = Row.atCol r c2)
    (hp : test p r = true) :
    test (match p.eqLit? with
      | some (.col c, v) =>
        if c == c1 then .notDistinct (.col c2) (.lit v)
        else if c == c2 then .notDistinct (.col c1) (.lit v)
        else .const true
      | _ => .const true) r = true := by
  cases heq : p.eqLit? with
  | none => rfl
  | some cv =>
    rcases cv with ⟨e, v⟩
    cases e with
    | col c =>
      dsimp only
      by_cases h1 : c = c1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [test_notDistinct_iff]
        exact heqc.symm.trans (Pred.eqLit?_sound heq hp)
      · simp only [beq_iff_eq, h1, ↓reduceIte]
        by_cases h2 : c = c2
        · subst h2
          simp only [↓reduceIte]
          rw [test_notDistinct_iff]
          exact heqc.trans (Pred.eqLit?_sound heq hp)
        · simp [h2]; rfl
    | _ => rfl

private theorem inferEqLit_offset_sound {c1 c2 : Nat} {lo hi : ℚ} {p : Pred} {r : Row}
    {q1 q2 : ℚ}
    (h1eq : Row.atCol r c1 = .num q1) (h2eq : Row.atCol r c2 = .num q2)
    (hlo : q1 + lo ≤ q2) (hhi : q2 ≤ q1 + hi)
    (hp : test p r = true) :
    test (match p.eqLit? with
      | some (.col c, .scalar (.num v)) =>
        if c == c1 then
          .and (.neg (.gt (.lit (.num (v + lo))) (.col c2)))
               (.neg (.gt (.col c2) (.lit (.num (v + hi)))))
        else if c == c2 then
          .and (.neg (.gt (.lit (.num (v - hi))) (.col c1)))
               (.neg (.gt (.col c1) (.lit (.num (v - lo)))))
        else .const true
      | _ => .const true) r = true := by
  cases heq : p.eqLit? with
  | none => rfl
  | some cv =>
    rcases cv with ⟨e, v⟩
    cases e with
    | col c =>
      cases v with
      | scalar av =>
        cases av with
        | num qv =>
          dsimp only
          by_cases h1 : c = c1
          · subst h1
            simp only [beq_self_eq_true, ↓reduceIte]
            have hsrc : Row.atCol r c = .num qv := Pred.eqLit?_sound heq hp
            rw [h1eq] at hsrc
            have hq : q1 = qv := by injection hsrc with hs; injection hs
            subst hq
            rw [test_and, Bool.and_eq_true]
            constructor
            · apply test_neg_gt_of_cellLe
              simp only [Expr.eval, h2eq, cellLe_num_iff]
              exact hlo
            · apply test_neg_gt_of_cellLe
              simp only [Expr.eval, h2eq, cellLe_num_iff]
              exact hhi
          · simp only [beq_iff_eq, h1, ↓reduceIte]
            by_cases h2 : c = c2
            · subst h2
              simp only [↓reduceIte]
              have hsrc : Row.atCol r c = .num qv := Pred.eqLit?_sound heq hp
              rw [h2eq] at hsrc
              have hq : q2 = qv := by injection hsrc with hs; injection hs
              subst hq
              rw [test_and, Bool.and_eq_true]
              constructor
              · apply test_neg_gt_of_cellLe
                simp only [Expr.eval, h1eq, cellLe_num_iff]
                exact sub_le_iff_le_add.mpr hhi
              · apply test_neg_gt_of_cellLe
                simp only [Expr.eval, h1eq, cellLe_num_iff]
                exact le_sub_iff_add_le.mpr hlo
            · simp [h2]; rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

private theorem inferAtom_corr_sound (corr : ColumnCorrelation) (p : Pred) (r : Row)
    (hcorr : corr.Holds [r]) (hp : test p r = true) :
    test (corr.inferPred p) r = true := by
  induction p with
  | and a b iha ihb =>
    rw [test_and, Bool.and_eq_true] at hp
    simp only [ColumnCorrelation.inferPred, test_and, Bool.and_eq_true]
    exact ⟨iha hp.1, ihb hp.2⟩
  | or a b iha ihb =>
    rw [test_or, Bool.or_eq_true] at hp
    simp only [ColumnCorrelation.inferPred, test_or, Bool.or_eq_true]
    rcases hp with ha | hb
    · exact Or.inl (iha ha)
    · exact Or.inr (ihb hb)
  | gt a b =>
    cases corr with
    | transform c1 c2 t =>
      exact inferTransformedPred_sound t c1 c2 _ r (hcorr r (List.mem_cons_self ..)) hp
    | le c1 c2 =>
      have hle := hcorr r (List.mem_cons_self ..)
      have hgt : cellGt (a.eval r) (b.eval r) = true := cellGt_of_test_gt hp
      cases a with
      | col c =>
        cases b with
        | lit v =>
          simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
          by_cases hc : c = c1
          · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
            exact test_gt_of_cellGt (cellGt_of_cellLe_of_cellGt hle hgt)
          · simp [hc]; rfl
        | _ => exact inferEqLit_le_sound hle hp
      | lit v =>
        cases b with
        | col c =>
          simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
          by_cases hc : c = c2
          · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
            exact test_gt_of_cellGt (cellGt_of_cellGt_of_cellLe hgt hle)
          · simp [hc]; rfl
        | _ => exact inferEqLit_le_sound hle hp
      | _ => exact inferEqLit_le_sound hle hp
    | lt c1 c2 =>
      have hlt := hcorr r (List.mem_cons_self ..)
      have hgt : cellGt (a.eval r) (b.eval r) = true := cellGt_of_test_gt hp
      cases a with
      | col c =>
        cases b with
        | lit v =>
          simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
          by_cases hc : c = c1
          · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
            exact test_gt_of_cellGt (cellGt_trans' hlt hgt)
          · simp [hc]; rfl
        | _ => exact inferEqLit_lt_sound hlt hp
      | lit v =>
        cases b with
        | col c =>
          simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
          by_cases hc : c = c2
          · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
            exact test_gt_of_cellGt (cellGt_trans' hgt hlt)
          · simp [hc]; rfl
        | _ => exact inferEqLit_lt_sound hlt hp
      | _ => exact inferEqLit_lt_sound hlt hp
    | eq c1 c2 =>
      have heqc := hcorr r (List.mem_cons_self ..)
      have hgt : cellGt (a.eval r) (b.eval r) = true := cellGt_of_test_gt hp
      cases a with
      | col c =>
        cases b with
        | lit v =>
          simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
          by_cases h1 : c = c1
          · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
            apply test_gt_of_cellGt; simp only [Expr.eval, ← heqc]; exact hgt
          · simp only [beq_iff_eq, h1, ↓reduceIte]
            by_cases h2 : c = c2
            · subst h2; simp only [↓reduceIte]
              apply test_gt_of_cellGt; simp only [Expr.eval, heqc]; exact hgt
            · simp [h2]; rfl
        | _ => exact inferEqLit_eq_sound heqc hp
      | lit v =>
        cases b with
        | col c =>
          simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
          by_cases h1 : c = c1
          · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
            apply test_gt_of_cellGt; simp only [Expr.eval, ← heqc]; exact hgt
          · simp only [beq_iff_eq, h1, ↓reduceIte]
            by_cases h2 : c = c2
            · subst h2; simp only [↓reduceIte]
              apply test_gt_of_cellGt; simp only [Expr.eval, heqc]; exact hgt
            · simp [h2]; rfl
        | _ => exact inferEqLit_eq_sound heqc hp
      | _ => exact inferEqLit_eq_sound heqc hp
    | offsetBounds c1 c2 lo hi =>
      obtain ⟨q1, q2, h1eq, h2eq, hlo, hhi⟩ := hcorr r (List.mem_cons_self ..)
      have hgt : cellGt (a.eval r) (b.eval r) = true := cellGt_of_test_gt hp
      cases a with
      | col c =>
        cases b with
        | lit v =>
          cases v with
          | scalar av =>
            cases av with
            | num qv =>
              simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
              by_cases h1 : c = c1
              · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
                apply test_gt_of_cellGt
                simp only [Expr.eval, h1eq] at hgt
                have hlt : qv < q1 := (cellGt_num_iff q1 qv).mp hgt
                simp only [Expr.eval, h2eq, cellGt_num_iff]
                exact lt_of_lt_of_le (add_lt_add_right hlt lo) hlo
              · simp only [beq_iff_eq, h1, ↓reduceIte]
                by_cases h2 : c = c2
                · subst h2; simp only [↓reduceIte]
                  apply test_gt_of_cellGt
                  simp only [Expr.eval, h2eq] at hgt
                  have hlt : qv < q2 := (cellGt_num_iff q2 qv).mp hgt
                  simp only [Expr.eval, h1eq, cellGt_num_iff]
                  exact sub_lt_iff_lt_add.mpr (lt_of_lt_of_le hlt hhi)
                · simp [h2]; rfl
            | _ => exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp
          | _ => exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp
        | _ => exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp
      | lit v =>
        cases b with
        | col c =>
          cases v with
          | scalar av =>
            cases av with
            | num qv =>
              simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
              by_cases h2 : c = c2
              · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
                apply test_gt_of_cellGt
                simp only [Expr.eval, h2eq] at hgt
                have hlt : q2 < qv := (cellGt_num_iff qv q2).mp hgt
                simp only [Expr.eval, h1eq, cellGt_num_iff]
                exact lt_sub_iff_add_lt.mpr (lt_of_le_of_lt hlo hlt)
              · simp only [beq_iff_eq, h2, ↓reduceIte]
                by_cases h1 : c = c1
                · subst h1; simp only [↓reduceIte]
                  apply test_gt_of_cellGt
                  simp only [Expr.eval, h1eq] at hgt
                  have hlt : q1 < qv := (cellGt_num_iff qv q1).mp hgt
                  simp only [Expr.eval, h2eq, cellGt_num_iff]
                  exact lt_of_le_of_lt hhi (add_lt_add_right hlt hi)
                · simp [h1]; rfl
            | _ => exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp
          | _ => exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp
        | _ =>
          cases v with
          | scalar av =>
            cases av with
            | num _ => simp [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf, Pred.eqLit?]; rfl
            | _ => simp [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf, Pred.eqLit?]; rfl
          | _ => simp [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf, Pred.eqLit?]; rfl
      | _ => exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp
  | isNull e =>
    cases corr with
    | transform c1 c2 t =>
      exact inferTransformedPred_sound t c1 c2 _ r (hcorr r (List.mem_cons_self ..)) hp
    | le c1 c2 => exact inferEqLit_le_sound (hcorr r (List.mem_cons_self ..)) hp
    | lt c1 c2 => exact inferEqLit_lt_sound (hcorr r (List.mem_cons_self ..)) hp
    | eq c1 c2 =>
      have heqc := hcorr r (List.mem_cons_self ..)
      cases e with
      | col c =>
        simp only [ColumnCorrelation.inferPred, ColumnCorrelation.inferPredLeaf]
        have hnull : Row.atCol r c = .null := by
          have hp' := (testTrue_iff _ r).mp hp
          rw [Pred.eval] at hp'
          exact of_decide_eq_true (Option.some.inj hp')
        by_cases h1 : c = c1
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
          simp [test, Pred.eval, Expr.eval, ← heqc, hnull, Truth.accept]
        · simp only [beq_iff_eq, h1, ↓reduceIte]
          by_cases h2 : c = c2
          · subst h2; simp only [↓reduceIte]
            simp [test, Pred.eval, Expr.eval, heqc, hnull, Truth.accept]
          · simp [h2]; rfl
      | _ => exact inferEqLit_eq_sound heqc hp
    | offsetBounds c1 c2 lo hi =>
      obtain ⟨q1, q2, h1eq, h2eq, hlo, hhi⟩ := hcorr r (List.mem_cons_self ..)
      exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp
  | const _ | unknown | notDistinct _ _ | eq _ _ | neg _ =>
    cases corr with
    | transform c1 c2 t =>
      exact inferTransformedPred_sound t c1 c2 _ r (hcorr r (List.mem_cons_self ..)) hp
    | le c1 c2 => exact inferEqLit_le_sound (hcorr r (List.mem_cons_self ..)) hp
    | lt c1 c2 => exact inferEqLit_lt_sound (hcorr r (List.mem_cons_self ..)) hp
    | eq c1 c2 => exact inferEqLit_eq_sound (hcorr r (List.mem_cons_self ..)) hp
    | offsetBounds c1 c2 lo hi =>
      obtain ⟨q1, q2, h1eq, h2eq, hlo, hhi⟩ := hcorr r (List.mem_cons_self ..)
      exact inferEqLit_offset_sound h1eq h2eq hlo hhi hp

theorem ColumnCorrelation.inferPred_sound (corr : ColumnCorrelation) (rows : Table) (p : Pred)
    (hcorr : corr.Holds rows) :
    ∀ r ∈ rows, test p r = true → test (corr.inferPred p) r = true := by
  intro r hr hp
  have hsingle : corr.Holds [r] := by
    cases corr with
    | le _ _ | lt _ _ | eq _ _ | offsetBounds _ _ _ _ | transform _ _ _ =>
      intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact hcorr x hr
  exact inferAtom_corr_sound corr p r hsingle hp

/-- Conjoin all predicates inferred from a list of multi-column correlations. -/
def inferCorrelatedPreds (corrs : List ColumnCorrelation) (p : Pred) : Pred :=
  corrs.foldl (fun acc c => .and acc (c.inferPred p)) (.const true)

theorem inferCorrelatedPreds_sound (corrs : List ColumnCorrelation) (rows : Table) (p : Pred)
    (hcorrs : ∀ c ∈ corrs, c.Holds rows) :
    ∀ r ∈ rows, test p r = true → test (inferCorrelatedPreds corrs p) r = true := by
  intro r hr hp
  have hfold : ∀ (cs : List ColumnCorrelation) (acc : Pred),
      (∀ c ∈ cs, c.Holds rows) →
      test acc r = true →
      test (cs.foldl (fun a c => .and a (c.inferPred p)) acc) r = true := by
    intro cs
    induction cs with
    | nil => intro acc _ hacc; exact hacc
    | cons c rest ih =>
      intro acc hcs hacc
      simp only [List.foldl_cons]
      apply ih (.and acc (c.inferPred p)) (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      rw [test_and, hacc, Bool.true_and]
      exact c.inferPred_sound rows p (hcs c (List.mem_cons_self ..)) r hr hp
  exact hfold corrs (.const true) hcorrs rfl

/-- Correlated segment pruning decision: skips `seg` if any correlated inferred predicate
is provably false on `seg` (via zone maps or domain intersection), otherwise delegates
to `decideSegment seg p`. -/
def decideCorrelated (corrs : List ColumnCorrelation) (seg : Segment) (p : Pred) :
    SegmentDecision :=
  let inferred := inferCorrelatedPreds corrs p
  if decideSegment seg inferred == .skip || excludeByDomain seg inferred then
    .skip
  else
    decideSegment seg p

theorem decideCorrelated_sound (corrs : List ColumnCorrelation) (seg : Segment) (p : Pred)
    (hvalid : seg.Valid) (hcorrs : ∀ c ∈ corrs, c.Holds seg.rows) :
    (decideCorrelated corrs seg p).Sound seg.rows p := by
  unfold decideCorrelated
  dsimp only
  split
  · next hskip =>
    intro r hr
    by_contra hne
    have hp : test p r = true := Bool.eq_true_of_not_eq_false hne
    have hinf := inferCorrelatedPreds_sound corrs seg.rows p hcorrs r hr hp
    rw [Bool.or_eq_true, beq_iff_eq] at hskip
    rcases hskip with hs | hd
    · have hsound := decideSegment_sound seg hvalid (inferCorrelatedPreds corrs p)
      rw [hs] at hsound
      rw [hsound r hr] at hinf; cases hinf
    · have hsound := excludeByDomain_sound seg hvalid (inferCorrelatedPreds corrs p) hd r hr
      rw [hsound] at hinf; cases hinf
  · exact decideSegment_sound seg hvalid p

/-- Scan a segment using correlated domain pruning. -/
def scanCorrelated (corrs : List ColumnCorrelation) (seg : Segment) (p : Pred) : Table :=
  evalDecision seg.rows (decideCorrelated corrs seg p)

theorem scanCorrelated_eq_filter (corrs : List ColumnCorrelation) (seg : Segment) (p : Pred)
    (hvalid : seg.Valid) (hcorrs : ∀ c ∈ corrs, c.Holds seg.rows) :
    scanCorrelated corrs seg p = seg.rows.filter (test p) :=
  evalDecision_eq_filter (decideCorrelated_sound corrs seg p hvalid hcorrs)

/-! ### `SummonDB.Metadata.Properties` Integration -/

instance : Inhabited Pred := ⟨.const true⟩

private theorem mem_of_limitRows {fetch : Option Nat} {xs : Table} {r : Row}
    (h : r ∈ limitRows fetch xs) : r ∈ xs := by
  cases fetch with
  | none => exact h
  | some n => exact List.mem_of_mem_take h

/-- `DAG.Property` propagating table-level partition/domain constraint predicates across
relational DAG nodes (`scan`, `filter`, `sort`, `exchange`, `tableSpool`, `sortExchange`). -/
def domainConstraintProperty (dbConstraint : String → Pred) : DAG.Property Pred where
  derive a n := match n with
    | .scan s => dbConstraint s
    | .filter p i => .and (a i) p
    | .sort _ _ _ i | .exchange _ i | .tableSpool i | .sortExchange _ _ i => a i
    | _ => .const true
  requires db := ∀ s, ∀ r ∈ db s, test (dbConstraint s) r = true
  holds c t := ∀ r ∈ t, test c r = true
  empty := fun _ hr => by cases hr
  sound db hreq a b hab n := by
    cases n with
    | scan s => exact hreq s
    | filter p i =>
      intro r hr
      rcases List.mem_filter.mp hr with ⟨hm, hp⟩
      rw [test_and, hab i r hm, hp]; rfl
    | sort keys offset fetch i =>
      intro r hr
      have h1 := mem_of_limitRows hr
      have h2 := List.mem_of_mem_drop h1
      have h3 := (orderRows_perm keys (b i)).mem_iff.mp h2
      exact hab i r h3
    | exchange _ i => exact hab i
    | tableSpool i => exact hab i
    | sortExchange _ keys i =>
      intro r hr
      exact hab i r ((orderRows_perm keys (b i)).mem_iff.mp hr)
    | _ => intro _ _; rfl

end SummonDB.Rules.Storage.PartitionDomain
