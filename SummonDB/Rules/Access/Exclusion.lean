import SummonDB.Rewrite.Registry.Core
import SummonDB.Semantics.CellOrder
import SummonDB.Semantics.Refinement.Sets

namespace SummonDB.DAG

/-!
## Certified Constraint Exclusion (`access.constraint-exclusion`)

Uses certified per-column min/max and null-presence bounds derived from `VALUES`
relations and propagated through `UNION` / `FILTER` / `TABLE_SPOOL` / `EXCHANGE`
nodes to statically eliminate impossible `VALUES` children or `UNION` branches
without executing the full filter on surviving branches.

Complements `valuesFilterFoldRule` (`access.values-filter`):
- `valuesFilterFoldRule` evaluates `rows.filter (test p)` row-by-row on an immediate
  `VALUES` child.
- `constraintExclusionRule` (`ExclusionTopicRule`) never evaluates `test p` row-by-row;
  instead it certifies min/max constraints and performs composite branch pruning over
  `VALUES` and nested `UNION` trees of `VALUES`.
-/

/-- Partial order `x ≤ y` induced by `Cell.compare?` (`x = y` or `y > x`). -/
def CellLe (x y : Cell) : Prop :=
  x = y ∨ y.compare? x = some .gt

/-- Computable decision procedure for `CellLe`. -/
def cellLeBool (x y : Cell) : Bool :=
  x == y || y.compare? x == some .gt

theorem cellLeBool_eq_true_iff {x y : Cell} :
    cellLeBool x y = true ↔ CellLe x y := by
  simp [cellLeBool, CellLe]

theorem CellLe.refl (x : Cell) : CellLe x x :=
  Or.inl rfl

theorem CellLe.trans {x y z : Cell} (hxy : CellLe x y) (hyz : CellLe y z) : CellLe x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (Cell.compare?_trans_gt hyz hxy)

theorem CellLe.trans_gt_right {x y z : Cell} (hxy : CellLe x y) (hyz : z.compare? y = some .gt) :
    z.compare? x = some .gt := by
  rcases hxy with rfl | hxy
  · exact hyz
  · exact Cell.compare?_trans_gt hyz hxy

theorem CellLe.trans_gt_left {x y z : Cell} (hxy : y.compare? x = some .gt) (hyz : CellLe y z) :
    z.compare? x = some .gt := by
  rcases hyz with rfl | hyz
  · exact hxy
  · exact Cell.compare?_trans_gt hyz hxy

theorem CellLe.not_gt {x y : Cell} (h : CellLe x y) : x.compare? y ≠ some .gt := by
  rcases h with rfl | hgt
  · exact Cell.compare?_self_ne_gt x
  · exact Cell.compare?_asymm_gt hgt

theorem CellLe.antisymm {x y : Cell} (hxy : CellLe x y) (hyx : CellLe y x) : x = y := by
  rcases hxy with rfl | h1
  · rfl
  · rcases hyx with rfl | h2
    · rfl
    · exact False.elim (Cell.compare?_asymm_gt h1 h2)

/-- Certified per-column value bounds for constraint exclusion:
- `empty`: the relation has no rows (`t = []`).
- `allNull`: every row has `Row.atCol r c = .null`.
- `bounded lo hi hasNull`: every non-null value `v` in column `c` satisfies
  `CellLe lo v ∧ CellLe v hi`; if `hasNull = false`, no row is `.null` in column `c`.
- `unknown`: no certified bound on column `c`. -/
inductive ColBounds where
  | empty
  | allNull
  | bounded (lo hi : Cell) (hasNull : Bool)
  | unknown
  deriving Repr, DecidableEq

/-- Semantic soundness of `ColBounds` on table `t` at column `c`. -/
def ColBounds.holds (t : Table) (c : Nat) : ColBounds → Prop
  | .empty => t = []
  | .allNull => ∀ r ∈ t, Row.atCol r c = .null
  | .bounded lo hi hasNull =>
      ∀ r ∈ t,
        if Row.atCol r c = .null then hasNull = true
        else CellLe lo (Row.atCol r c) ∧ CellLe (Row.atCol r c) hi
  | .unknown => True

theorem ColBounds.holds_of_subset {t₁ t₂ : Table} {c : Nat} {b : ColBounds}
    (hsub : ∀ r ∈ t₁, r ∈ t₂) (hb : b.holds t₂ c) : b.holds t₁ c := by
  cases b with
  | empty =>
    cases t₁ with
    | nil => rfl
    | cons r rs =>
      have hm := hsub r (List.mem_cons_self ..)
      rw [hb] at hm
      cases hm
  | allNull =>
    intro r hr
    exact hb r (hsub r hr)
  | bounded lo hi hasNull =>
    intro r hr
    exact hb r (hsub r hr)
  | unknown => trivial

/-- Compute the lower of two comparable cells. -/
def minCell? (a b : Cell) : Option Cell :=
  if cellLeBool a b then some a
  else if cellLeBool b a then some b
  else none

/-- Compute the upper of two comparable cells. -/
def maxCell? (a b : Cell) : Option Cell :=
  if cellLeBool b a then some a
  else if cellLeBool a b then some b
  else none

theorem minCell?_sound {a b m : Cell} (h : minCell? a b = some m) :
    CellLe m a ∧ CellLe m b := by
  unfold minCell? at h
  split at h
  · next hab =>
    simp only [Option.some.injEq] at h; subst h
    exact ⟨CellLe.refl a, cellLeBool_eq_true_iff.mp hab⟩
  · split at h
    · next hba =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨cellLeBool_eq_true_iff.mp hba, CellLe.refl b⟩
    · cases h

theorem maxCell?_sound {a b m : Cell} (h : maxCell? a b = some m) :
    CellLe a m ∧ CellLe b m := by
  unfold maxCell? at h
  split at h
  · next hba =>
    simp only [Option.some.injEq] at h; subst h
    exact ⟨CellLe.refl a, cellLeBool_eq_true_iff.mp hba⟩
  · split at h
    · next hab =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨cellLeBool_eq_true_iff.mp hab, CellLe.refl b⟩
    · cases h

/-- Merge certified column bounds across two union branches. -/
def ColBounds.merge : ColBounds → ColBounds → ColBounds
  | .empty, b => b
  | a, .empty => a
  | .allNull, .allNull => .allNull
  | .allNull, .bounded lo hi _ => .bounded lo hi true
  | .bounded lo hi _, .allNull => .bounded lo hi true
  | .bounded lo₁ hi₁ n₁, .bounded lo₂ hi₂ n₂ =>
      match minCell? lo₁ lo₂, maxCell? hi₁ hi₂ with
      | some lo, some hi => .bounded lo hi (n₁ || n₂)
      | _, _ => .unknown
  | _, _ => .unknown

theorem ColBounds.merge_holds {t₁ t₂ : Table} {c : Nat} {b₁ b₂ : ColBounds}
    (h₁ : b₁.holds t₁ c) (h₂ : b₂.holds t₂ c) :
    (ColBounds.merge b₁ b₂).holds (t₁ ++ t₂) c := by
  cases b₁ <;> cases b₂
  · rw [show t₁ = [] from h₁, show t₂ = [] from h₂]; rfl
  · rw [show t₁ = [] from h₁]; simpa [ColBounds.merge] using h₂
  · rw [show t₁ = [] from h₁]; simpa [ColBounds.merge] using h₂
  · simp [ColBounds.merge, ColBounds.holds]
  · rw [show t₂ = [] from h₂]; simpa [ColBounds.merge] using h₁
  · intro r hr
    rcases List.mem_append.mp hr with hr₁ | hr₂
    · exact h₁ r hr₁
    · exact h₂ r hr₂
  · intro r hr
    rcases List.mem_append.mp hr with hr₁ | hr₂
    · simp [h₁ r hr₁]
    · have h := h₂ r hr₂
      split at h <;> simp_all
  · simp [ColBounds.merge, ColBounds.holds]
  · rw [show t₂ = [] from h₂]; simpa [ColBounds.merge] using h₁
  · intro r hr
    rcases List.mem_append.mp hr with hr₁ | hr₂
    · have h := h₁ r hr₁
      split at h <;> simp_all
    · simp [h₂ r hr₂]
  · rename_i lo₁ hi₁ n₁ lo₂ hi₂ n₂
    dsimp only [ColBounds.merge]
    cases hmin : minCell? lo₁ lo₂ with
    | none => trivial
    | some lo =>
      cases hmax : maxCell? hi₁ hi₂ with
      | none => trivial
      | some hi =>
        obtain ⟨hlo₁, hlo₂⟩ := minCell?_sound hmin
        obtain ⟨hhi₁, hhi₂⟩ := maxCell?_sound hmax
        intro r hr
        rcases List.mem_append.mp hr with hr₁ | hr₂
        · have h := h₁ r hr₁
          split at h
          · next hnull => simp [hnull, h]
          · next hnn =>
            simp only [hnn, ↓reduceIte]
            exact ⟨CellLe.trans hlo₁ h.1, CellLe.trans h.2 hhi₁⟩
        · have h := h₂ r hr₂
          split at h
          · next hnull => simp [hnull, h]
          · next hnn =>
            simp only [hnn, ↓reduceIte]
            exact ⟨CellLe.trans hlo₂ h.1, CellLe.trans h.2 hhi₂⟩
  · simp [ColBounds.merge, ColBounds.holds]
  · simp [ColBounds.merge, ColBounds.holds]
  · simp [ColBounds.merge, ColBounds.holds]
  · simp [ColBounds.merge, ColBounds.holds]
  · simp [ColBounds.merge, ColBounds.holds]

/-- Absorb a single cell into running `ColBounds`. -/
def ColBounds.addCell (b : ColBounds) (v : Cell) : ColBounds :=
  if v == .null then
    match b with
    | .empty => .allNull
    | .allNull => .allNull
    | .bounded lo hi _ => .bounded lo hi true
    | .unknown => .unknown
  else
    match b with
    | .empty => .bounded v v false
    | .allNull => .bounded v v true
    | .bounded lo hi hasNull =>
        match minCell? lo v, maxCell? hi v with
        | some lo', some hi' => .bounded lo' hi' hasNull
        | _, _ => .unknown
    | .unknown => .unknown

theorem ColBounds.addCell_holds {r : Row} {rs : Table} {c : Nat} {b : ColBounds}
    (hb : b.holds rs c) : (b.addCell (Row.atCol r c)).holds (r :: rs) c := by
  unfold addCell
  by_cases hv : Row.atCol r c = .null
  · simp only [hv, beq_self_eq_true, ↓reduceIte]
    cases b with
    | empty =>
      subst hb
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx; exact hv
    | allNull =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hv
      · exact hb x hxs
    | bounded lo hi hasNull =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · simp [hv]
      · have h := hb x hxs
        split at h <;> simp_all
    | unknown => trivial
  · have hbeq : (Row.atCol r c == .null) = false := beq_false_of_ne hv
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases b with
    | empty =>
      subst hb
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      simp only [hv, ↓reduceIte]
      exact ⟨CellLe.refl _, CellLe.refl _⟩
    | allNull =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · simp only [hv, ↓reduceIte]
        exact ⟨CellLe.refl _, CellLe.refl _⟩
      · simp [hb x hxs]
    | bounded lo hi hasNull =>
      dsimp only
      cases hmin : minCell? lo (Row.atCol r c) with
      | none => trivial
      | some lo' =>
        cases hmax : maxCell? hi (Row.atCol r c) with
        | none => trivial
        | some hi' =>
          obtain ⟨hlo₁, hlo₂⟩ := minCell?_sound hmin
          obtain ⟨hhi₁, hhi₂⟩ := maxCell?_sound hmax
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxs
          · simp only [hv, ↓reduceIte]
            exact ⟨hlo₂, hhi₂⟩
          · have h := hb x hxs
            split at h
            · next hnull => simp [hnull, h]
            · next hnn =>
              simp only [hnn, ↓reduceIte]
              exact ⟨CellLe.trans hlo₁ h.1, CellLe.trans h.2 hhi₁⟩
    | unknown => trivial

/-- Compute certified min/max and null-presence bounds for column `c` of a constant table. -/
def tableColBounds : Table → Nat → ColBounds
  | [], _ => .empty
  | r :: rs, c => (tableColBounds rs c).addCell (Row.atCol r c)

theorem tableColBounds_holds (t : Table) (c : Nat) :
    (tableColBounds t c).holds t c := by
  induction t with
  | nil => rfl
  | cons r rs ih => exact ColBounds.addCell_holds ih

/-! ## Certified Predicate Exclusion Against `ColBounds` -/

/-- Check whether column bounds statically exclude `col c = v` (with non-null `v`). -/
def excludesEqLit (b : ColBounds) (v : Cell) : Bool :=
  if v == .null then true
  else
    match b with
    | .empty | .allNull => true
    | .bounded lo hi _ => lo.compare? v == some .gt || v.compare? hi == some .gt
    | .unknown => false

/-- Check whether column bounds statically exclude `col c IS NOT DISTINCT FROM v`. -/
def excludesNotDistinctLit (b : ColBounds) (v : Cell) : Bool :=
  if v == .null then
    match b with
    | .empty | .bounded _ _ false => true
    | _ => false
  else
    excludesEqLit b v

/-- Check whether column bounds statically exclude `col c > v`. -/
def excludesGtLit (b : ColBounds) (v : Cell) : Bool :=
  if v == .null then true
  else
    match b with
    | .empty | .allNull => true
    | .bounded _ hi _ => cellLeBool hi v
    | .unknown => false

/-- Check whether column bounds statically exclude `v > col c` (`col c < v`). -/
def excludesLtLit (b : ColBounds) (v : Cell) : Bool :=
  if v == .null then true
  else
    match b with
    | .empty | .allNull => true
    | .bounded lo _ _ => cellLeBool v lo
    | .unknown => false

/-- Check whether column bounds statically exclude `NOT (col c > v)` (`col c ≤ v`). -/
def excludesNegGtLit (b : ColBounds) (v : Cell) : Bool :=
  if v == .null then true
  else
    match b with
    | .empty | .allNull => true
    | .bounded lo _ _ => lo.compare? v == some .gt
    | .unknown => false

/-- Check whether column bounds statically exclude `NOT (v > col c)` (`col c ≥ v`). -/
def excludesNegLtLit (b : ColBounds) (v : Cell) : Bool :=
  if v == .null then true
  else
    match b with
    | .empty | .allNull => true
    | .bounded _ hi _ => v.compare? hi == some .gt
    | .unknown => false

/-- Check whether column bounds statically exclude `NOT (col c = v)`. -/
def excludesNegEqLit (b : ColBounds) (v : Cell) : Bool :=
  if v == .null then true
  else
    match b with
    | .empty | .allNull => true
    | .bounded lo hi _ => lo == v && hi == v
    | .unknown => false

/-- Check whether the literal-only predicate `l₁ = l₂` is statically false.
`col c = v` is handled by `excludesEqLit`; this covers constant CHECK constraints whose
`NULL`-free equality is decided literally (e.g. `WHERE 2021 = 2020`). -/
def excludesLitEq (a b : Cell) : Bool :=
  if a == .null || b == .null then true
  else decide (a ≠ b)

/-- Check whether `NOT (l₁ = l₂)` is statically false, i.e. a literal `NULL`-free equality. -/
def excludesNegLitEq (a b : Cell) : Bool :=
  if a == .null || b == .null then true
  else decide (a = b)

/-- Statically check whether `p` is unsatisfiable on every row satisfying `bounds`.
Extends per-column literal exclusion with literal-vs-literal contradiction (`l₁ op l₂`)
so a residual clause built from a CHECK constraint's constant and the query literal
(`WHERE y = 2021` against a table whose `CHECK (y = 2020)` is already recorded as bounds)
is excluded even when both sides are literals. -/
def predExcluded (bounds : Nat → ColBounds) : Pred → Bool
  | .const false | .unknown => true
  | .and a b => predExcluded bounds a || predExcluded bounds b
  | .or a b => predExcluded bounds a && predExcluded bounds b
  | .isNull (.col c) =>
      match bounds c with
      | .empty | .bounded _ _ false => true
      | _ => false
  | .eq (.col c) (.lit v) | .eq (.lit v) (.col c) => excludesEqLit (bounds c) v
  | .eq (.lit a) (.lit b) => excludesLitEq a b
  | .notDistinct (.col c) (.lit v) | .notDistinct (.lit v) (.col c) =>
      excludesNotDistinctLit (bounds c) v
  | .gt (.col c) (.lit v) => excludesGtLit (bounds c) v
  | .gt (.lit v) (.col c) => excludesLtLit (bounds c) v
  | .neg (.const true) | .neg .unknown => true
  | .neg (.isNull (.col c)) =>
      match bounds c with
      | .empty | .allNull => true
      | _ => false
  | .neg (.gt (.col c) (.lit v)) => excludesNegGtLit (bounds c) v
  | .neg (.gt (.lit v) (.col c)) => excludesNegLtLit (bounds c) v
  | .neg (.eq (.col c) (.lit v)) | .neg (.eq (.lit v) (.col c)) =>
      excludesNegEqLit (bounds c) v
  | .neg (.eq (.lit a) (.lit b)) => excludesNegLitEq a b
  | _ => false

/-- Soundness of `excludesLitEq`: two literals with a NULL or distinct values are never
`sqlEq`-true. -/
private theorem excludesLitEq_sound {a b : Cell} (h : excludesLitEq a b = true) :
    a.sqlEq b ≠ some true := by
  unfold excludesLitEq at h
  by_cases ha : a = .null
  · subst ha; simp [Cell.sqlEq]
  · by_cases hb : b = .null
    · subst hb; simp [Cell.sqlEq]
    · have hae : (a == .null) = false := beq_false_of_ne ha
      have hbe : (b == .null) = false := beq_false_of_ne hb
      simp only [hae, hbe, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
      have hne : a ≠ b := of_decide_eq_true h
      intro hsq
      simp only [Cell.sqlEq] at hsq
      rw [if_neg (by simp [ha, hb])] at hsq
      have : decide (a = b) = true := Option.some.inj hsq
      exact hne (of_decide_eq_true this)

/-- Soundness of `excludesNegLitEq`: `NOT (l₁ = l₂)` is false when a literal is NULL or
the two literals are equal. -/
private theorem excludesNegLitEq_sound {a b : Cell} (h : excludesNegLitEq a b = true) :
    (a.sqlEq b).neg ≠ some true := by
  unfold excludesNegLitEq at h
  by_cases ha : a = .null
  · subst ha; simp [Cell.sqlEq, Truth.neg]
  · by_cases hb : b = .null
    · subst hb; simp [Cell.sqlEq, Truth.neg]
    · have hae : (a == .null) = false := beq_false_of_ne ha
      have hbe : (b == .null) = false := beq_false_of_ne hb
      simp only [hae, hbe, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
      have hab : a = b := of_decide_eq_true h
      subst hab
      simp [Cell.sqlEq, Truth.neg, ha]

private theorem test_eq_false_of_eval_ne_true {p : Pred} {r : Row}
    (h : p.eval r ≠ some true) : test p r = false := by
  cases hp : p.eval r with
  | none => simp [test, Truth.accept, hp]
  | some b =>
    cases b with
    | false => simp [test, Truth.accept, hp]
    | true => exact False.elim (h hp)

private theorem excludesEqLit_ne {t : Table} {c : Nat} {b : ColBounds} {v : Cell}
    (hb : b.holds t c) (hv : v ≠ .null) (hex : excludesEqLit b v = true) :
    ∀ r ∈ t, Row.atCol r c ≠ v := by
  intro r hr heq
  unfold excludesEqLit at hex
  have hbeq : (v == .null) = false := beq_false_of_ne hv
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
  cases b with
  | empty => rw [hb] at hr; cases hr
  | allNull => exact hv (heq ▸ hb r hr)
  | unknown => cases hex
  | bounded lo hi hasNull =>
    have h := hb r hr
    rw [heq] at h
    simp only [hv, ↓reduceIte] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at hex
    rcases hex with hlt | hgt
    · exact h.1.not_gt hlt
    · exact h.2.not_gt hgt

private theorem excludesEqLit_sound {t : Table} {c : Nat} {b : ColBounds} {v : Cell}
    (hb : b.holds t c) (hex : excludesEqLit b v = true) :
    ∀ r ∈ t, (Row.atCol r c).sqlEq v ≠ some true ∧ v.sqlEq (Row.atCol r c) ≠ some true := by
  intro r hr
  by_cases hv : v = .null
  · subst hv
    simp [Cell.sqlEq]
  · have hne := excludesEqLit_ne hb hv hex r hr
    constructor <;> intro h
    · have := (Pred.eq_spec r (.col c) (.lit v)).mp h
      exact hne this.2
    · have := (Pred.eq_spec r (.lit v) (.col c)).mp h
      exact hne this.2.symm

private theorem excludesGtLit_sound {t : Table} {c : Nat} {b : ColBounds} {v : Cell}
    (hb : b.holds t c) (hex : excludesGtLit b v = true) :
    ∀ r ∈ t, (Row.atCol r c).sqlGt v ≠ some true := by
  intro r hr hgt
  have hcmp : (Row.atCol r c).compare? v = some .gt := Cell.sqlGt_eq_some_true.mp hgt
  obtain ⟨hnnr, hnnv⟩ := Cell.sqlGt_isSome_nonnull hgt
  unfold excludesGtLit at hex
  have hbeq : (v == .null) = false := beq_false_of_ne hnnv
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
  cases b with
  | empty => rw [hb] at hr; cases hr
  | allNull => exact hnnr (hb r hr)
  | unknown => cases hex
  | bounded lo hi hasNull =>
    have h := hb r hr
    simp only [hnnr, ↓reduceIte] at h
    have hle : CellLe (Row.atCol r c) v := CellLe.trans h.2 (cellLeBool_eq_true_iff.mp hex)
    exact hle.not_gt hcmp

private theorem excludesLtLit_sound {t : Table} {c : Nat} {b : ColBounds} {v : Cell}
    (hb : b.holds t c) (hex : excludesLtLit b v = true) :
    ∀ r ∈ t, v.sqlGt (Row.atCol r c) ≠ some true := by
  intro r hr hgt
  have hcmp : v.compare? (Row.atCol r c) = some .gt := Cell.sqlGt_eq_some_true.mp hgt
  obtain ⟨hnnv, hnnr⟩ := Cell.sqlGt_isSome_nonnull hgt
  unfold excludesLtLit at hex
  have hbeq : (v == .null) = false := beq_false_of_ne hnnv
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
  cases b with
  | empty => rw [hb] at hr; cases hr
  | allNull => exact hnnr (hb r hr)
  | unknown => cases hex
  | bounded lo hi hasNull =>
    have h := hb r hr
    simp only [hnnr, ↓reduceIte] at h
    have hle : CellLe v (Row.atCol r c) := CellLe.trans (cellLeBool_eq_true_iff.mp hex) h.1
    exact hle.not_gt hcmp

private theorem excludesNegGtLit_sound {t : Table} {c : Nat} {b : ColBounds} {v : Cell}
    (hb : b.holds t c) (hex : excludesNegGtLit b v = true) :
    ∀ r ∈ t, (Row.atCol r c).sqlGt v ≠ some false := by
  intro r hr hfalse
  obtain ⟨hnnr, hnnv⟩ := Cell.sqlGt_isSome_nonnull hfalse
  unfold excludesNegGtLit at hex
  have hbeq : (v == .null) = false := beq_false_of_ne hnnv
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
  cases b with
  | empty => rw [hb] at hr; cases hr
  | allNull => exact hnnr (hb r hr)
  | unknown => cases hex
  | bounded lo hi hasNull =>
    have h := hb r hr
    simp only [hnnr, ↓reduceIte] at h
    have hgt : (Row.atCol r c).compare? v = some .gt :=
      CellLe.trans_gt_left (beq_iff_eq.mp hex) h.1
    have htrue : (Row.atCol r c).sqlGt v = some true := Cell.sqlGt_eq_some_true.mpr hgt
    rw [htrue] at hfalse
    cases hfalse

private theorem excludesNegLtLit_sound {t : Table} {c : Nat} {b : ColBounds} {v : Cell}
    (hb : b.holds t c) (hex : excludesNegLtLit b v = true) :
    ∀ r ∈ t, v.sqlGt (Row.atCol r c) ≠ some false := by
  intro r hr hfalse
  obtain ⟨hnnv, hnnr⟩ := Cell.sqlGt_isSome_nonnull hfalse
  unfold excludesNegLtLit at hex
  have hbeq : (v == .null) = false := beq_false_of_ne hnnv
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
  cases b with
  | empty => rw [hb] at hr; cases hr
  | allNull => exact hnnr (hb r hr)
  | unknown => cases hex
  | bounded lo hi hasNull =>
    have h := hb r hr
    simp only [hnnr, ↓reduceIte] at h
    have hgt : v.compare? (Row.atCol r c) = some .gt :=
      CellLe.trans_gt_right h.2 (beq_iff_eq.mp hex)
    have htrue : v.sqlGt (Row.atCol r c) = some true := Cell.sqlGt_eq_some_true.mpr hgt
    rw [htrue] at hfalse
    cases hfalse

private theorem excludesNegEqLit_sound {t : Table} {c : Nat} {b : ColBounds} {v : Cell}
    (hb : b.holds t c) (hex : excludesNegEqLit b v = true) :
    ∀ r ∈ t, (Row.atCol r c).sqlEq v ≠ some false ∧ v.sqlEq (Row.atCol r c) ≠ some false := by
  intro r hr
  by_cases hv : v = .null
  · subst hv; simp [Cell.sqlEq]
  · unfold excludesNegEqLit at hex
    have hbeq : (v == .null) = false := beq_false_of_ne hv
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
    cases b with
    | empty => rw [hb] at hr; cases hr
    | allNull =>
      have hnull := hb r hr
      simp [Cell.sqlEq, hnull]
    | unknown => cases hex
    | bounded lo hi hasNull =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hex
      rcases hex with ⟨hlo, hhi⟩
      subst hlo; subst hhi
      by_cases hnull : Row.atCol r c = .null
      · simp [Cell.sqlEq, hnull]
      · have h := hb r hr
        simp only [hnull, ↓reduceIte] at h
        have heq : Row.atCol r c = hi := CellLe.antisymm h.2 h.1
        simp [Cell.sqlEq, hnull, hv, heq]

/-- Master soundness theorem for static constraint exclusion: if `predExcluded bounds p = true`
and `bounds` holds on `t`, then `test p r = false` for every row `r ∈ t`. -/
theorem predExcluded_sound {t : Table} {bounds : Nat → ColBounds} {p : Pred}
    (hb : ∀ c, (bounds c).holds t c) (hex : predExcluded bounds p = true) :
    ∀ r ∈ t, test p r = false := by
  induction p with
  | const b =>
    cases b with
    | false => intro _ _; rfl
    | true => cases hex
  | unknown => intro _ _; rfl
  | and a b iha ihb =>
    simp only [predExcluded, Bool.or_eq_true] at hex
    intro r hr
    rw [test_and]
    rcases hex with ha | hb'
    · simp [iha ha r hr]
    · simp [ihb hb' r hr]
  | or a b iha ihb =>
    simp only [predExcluded, Bool.and_eq_true] at hex
    intro r hr
    apply test_eq_false_of_eval_ne_true
    intro htrue
    rcases (Pred.or_spec r a b).mp htrue with ha | hb'
    · have := iha hex.1 r hr
      simp [test, Truth.accept, ha] at this
    · have := ihb hex.2 r hr
      simp [test, Truth.accept, hb'] at this
  | isNull e =>
    cases e with
    | col c =>
      intro r hr
      apply test_eq_false_of_eval_ne_true
      intro htrue
      simp only [Pred.eval, Expr.eval, Option.some.injEq, decide_eq_true_eq] at htrue
      dsimp only [predExcluded] at hex
      cases hbc : bounds c with
      | empty =>
        have h := hb c; rw [hbc] at h; rw [h] at hr; cases hr
      | bounded lo hi hasNull =>
        cases hasNull with
        | true => simp [hbc] at hex
        | false =>
          have h := hb c; rw [hbc] at h
          have hrow := h r hr
          simp [htrue] at hrow
      | allNull | unknown => simp [hbc] at hex
    | _ => cases hex
  | eq e₁ e₂ =>
    cases e₁ with
    | col c =>
      cases e₂ with
      | lit v =>
        intro r hr
        exact test_eq_false_of_eval_ne_true (excludesEqLit_sound (hb c) hex r hr).1
      | _ => cases hex
    | lit v =>
      cases e₂ with
      | col c =>
        intro r hr
        exact test_eq_false_of_eval_ne_true (excludesEqLit_sound (hb c) hex r hr).2
      | lit w =>
        intro r hr
        apply test_eq_false_of_eval_ne_true
        intro htrue
        have hex' : excludesLitEq v w = true := hex
        simp only [Pred.eval, Expr.eval] at htrue
        exact excludesLitEq_sound hex' htrue
      | _ => cases hex
    | _ => cases hex
  | notDistinct e₁ e₂ =>
    cases e₁ with
    | col c =>
      cases e₂ with
      | lit v =>
        intro r hr
        apply test_eq_false_of_eval_ne_true
        intro htrue
        simp only [Pred.eval, Expr.eval, Option.some.injEq, decide_eq_true_eq] at htrue
        dsimp only [predExcluded, excludesNotDistinctLit] at hex
        by_cases hv : v = .null
        · subst hv
          simp only [beq_self_eq_true, ↓reduceIte] at hex
          cases hbc : bounds c with
          | empty =>
            have h := hb c; rw [hbc] at h; rw [h] at hr; cases hr
          | bounded lo hi hasNull =>
            cases hasNull with
            | true => simp [hbc] at hex
            | false =>
              have h := hb c; rw [hbc] at h
              have hrow := h r hr
              simp [htrue] at hrow
          | allNull | unknown => simp [hbc] at hex
        · have hbeq : (v == .null) = false := beq_false_of_ne hv
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
          exact excludesEqLit_ne (hb c) hv hex r hr htrue
      | _ => cases hex
    | lit v =>
      cases e₂ with
      | col c =>
        intro r hr
        apply test_eq_false_of_eval_ne_true
        intro htrue
        simp only [Pred.eval, Expr.eval, Option.some.injEq, decide_eq_true_eq] at htrue
        dsimp only [predExcluded, excludesNotDistinctLit] at hex
        by_cases hv : v = .null
        · subst hv
          simp only [beq_self_eq_true, ↓reduceIte] at hex
          cases hbc : bounds c with
          | empty =>
            have h := hb c; rw [hbc] at h; rw [h] at hr; cases hr
          | bounded lo hi hasNull =>
            cases hasNull with
            | true => simp [hbc] at hex
            | false =>
              have h := hb c; rw [hbc] at h
              have hrow := h r hr
              simp [htrue.symm] at hrow
          | allNull | unknown => simp [hbc] at hex
        · have hbeq : (v == .null) = false := beq_false_of_ne hv
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
          exact excludesEqLit_ne (hb c) hv hex r hr htrue.symm
      | _ => cases hex
    | _ => cases hex
  | gt e₁ e₂ =>
    cases e₁ with
    | col c =>
      cases e₂ with
      | lit v =>
        intro r hr
        exact test_eq_false_of_eval_ne_true (excludesGtLit_sound (hb c) hex r hr)
      | _ => cases hex
    | lit v =>
      cases e₂ with
      | col c =>
        intro r hr
        exact test_eq_false_of_eval_ne_true (excludesLtLit_sound (hb c) hex r hr)
      | _ => cases hex
    | _ => cases hex
  | neg q _ =>
    cases q with
    | const b =>
      cases b with
      | true => intro _ _; rfl
      | false => cases hex
    | unknown => intro _ _; rfl
    | isNull e =>
      cases e with
      | col c =>
        intro r hr
        apply test_eq_false_of_eval_ne_true
        intro htrue
        have hfalse := (Pred.neg_spec r (.isNull (.col c))).mp htrue
        simp only [Pred.eval, Expr.eval, Option.some.injEq, decide_eq_false_iff_not] at hfalse
        dsimp only [predExcluded] at hex
        cases hbc : bounds c with
        | empty =>
          have h := hb c; rw [hbc] at h; rw [h] at hr; cases hr
        | allNull =>
          have h := hb c; rw [hbc] at h
          exact hfalse (h r hr)
        | bounded _ _ _ | unknown => simp [hbc] at hex
      | _ => cases hex
    | gt e₁ e₂ =>
      cases e₁ with
      | col c =>
        cases e₂ with
        | lit v =>
          intro r hr
          apply test_eq_false_of_eval_ne_true
          intro htrue
          exact excludesNegGtLit_sound (hb c) hex r hr
            ((Pred.neg_spec r (.gt (.col c) (.lit v))).mp htrue)
        | _ => cases hex
      | lit v =>
        cases e₂ with
        | col c =>
          intro r hr
          apply test_eq_false_of_eval_ne_true
          intro htrue
          exact excludesNegLtLit_sound (hb c) hex r hr
            ((Pred.neg_spec r (.gt (.lit v) (.col c))).mp htrue)
        | _ => cases hex
      | _ => cases hex
    | eq e₁ e₂ =>
      cases e₁ with
      | col c =>
        cases e₂ with
        | lit v =>
          intro r hr
          apply test_eq_false_of_eval_ne_true
          intro htrue
          exact (excludesNegEqLit_sound (hb c) hex r hr).1
            ((Pred.neg_spec r (.eq (.col c) (.lit v))).mp htrue)
        | _ => cases hex
      | lit v =>
        cases e₂ with
        | col c =>
          intro r hr
          apply test_eq_false_of_eval_ne_true
          intro htrue
          exact (excludesNegEqLit_sound (hb c) hex r hr).2
            ((Pred.neg_spec r (.eq (.lit v) (.col c))).mp htrue)
        | lit w =>
          intro r hr
          apply test_eq_false_of_eval_ne_true
          intro htrue
          have hex' : excludesNegLitEq v w = true := hex
          have he := (Pred.neg_spec r (.eq (.lit v) (.lit w))).mp htrue
          simp only [Pred.eval, Expr.eval] at he
          exact excludesNegLitEq_sound hex' (by rw [he]; rfl)
        | _ => cases hex
      | _ => cases hex
    | _ => cases hex

/-! ## DAG Propagation of Certified `ColBounds` and Composite Branch Pruning -/

private def projectedBounds (es : List Expr) (c : Nat) (input : Nat → ColBounds) : ColBounds :=
  match es[c]? with
  | some (.lit v) => ColBounds.empty.addCell v
  | some (.col j) => input j
  | _ => .unknown

private theorem projectedBounds_holds (es : List Expr) (c : Nat) (rows : Table)
    (input : Nat → ColBounds) (holds : ∀ j, (input j).holds rows j) :
    (projectedBounds es c input).holds (rows.map (SummonDB.project es)) c := by
  unfold projectedBounds
  split
  · next v hv =>
    have constant (r : Row) (hr : r ∈ rows.map (SummonDB.project es)) : Row.atCol r c = v := by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      simp [Row.atCol, SummonDB.project, List.getElem?_map, hv, Expr.eval]
    by_cases hn : v = .null
    · subst v
      exact constant
    · simp only [ColBounds.addCell, beq_iff_eq, hn, ↓reduceIte, ColBounds.holds]
      intro r hr
      rw [constant r hr, if_neg hn]
      exact ⟨CellLe.refl v, CellLe.refl v⟩
  · next j hj =>
    have same (a : Row) : Row.atCol (SummonDB.project es a) c = Row.atCol a j := by
      simp [Row.atCol, SummonDB.project, List.getElem?_map, hj, Expr.eval]
    have h := holds j
    cases hb : input j <;> rw [hb] at h
    · change rows = [] at h
      rw [h]
      rfl
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      rw [same]
      exact h a ha
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      rw [same]
      exact h a ha
    · trivial
  · trivial

/-- Derive certified `ColBounds` for node `i` in `g` with structural recursion fuel. -/
def nodeColBounds (g : Graph) : Nat → Nat → Nat → ColBounds
  | 0, _, _ => .unknown
  | fuel + 1, i, c =>
    match prior g i with
    | .values _ rows => tableColBounds rows c
    | .project es k | .calc _ es k =>
        projectedBounds es c (fun j => nodeColBounds g fuel k j)
    | .union _ l r =>
        ColBounds.merge (nodeColBounds g fuel l c) (nodeColBounds g fuel r c)
    | .filter _ k | .tableSpool k | .exchange _ k =>
        nodeColBounds g fuel k c
    | _ => .unknown

theorem nodeColBounds_holds (db : DB) (g : Graph) :
    ∀ (fuel i c : Nat), (nodeColBounds g fuel i c).holds (read (tables db g) i) c
  | 0, _, _ => trivial
  | fuel + 1, i, c => by
    unfold nodeColBounds
    have hexec := prior_exec db g i
    cases hp : prior g i with
    | values s rows =>
      rw [hp] at hexec
      have hread : read (tables db g) i = rows := hexec.symm
      rw [hread]
      exact tableColBounds_holds rows c
    | project es k =>
      rw [← hexec, hp, Node.exec]
      exact projectedBounds_holds es c _ _ (nodeColBounds_holds db g fuel k)
    | «calc» p es k =>
      rw [← hexec, hp, Node.exec]
      exact projectedBounds_holds es c _ _ (fun j =>
        ColBounds.holds_of_subset (fun _ hr => (List.mem_filter.mp hr).1)
          (nodeColBounds_holds db g fuel k j))
    | union all l r =>
      rw [hp] at hexec
      have hread : read (tables db g) i =
          setRows all (read (tables db g) l ++ read (tables db g) r) := hexec.symm
      rw [hread]
      have hm := ColBounds.merge_holds
        (nodeColBounds_holds db g fuel l c)
        (nodeColBounds_holds db g fuel r c)
      cases all with
      | true => simpa [setRows] using hm
      | false =>
        exact ColBounds.holds_of_subset (fun r hr => SetEq.mem_eraseDups.mp hr) hm
    | filter q k =>
      rw [hp] at hexec
      have hread : read (tables db g) i = (read (tables db g) k).filter (test q) := hexec.symm
      rw [hread]
      exact ColBounds.holds_of_subset (fun r hr => (List.mem_filter.mp hr).1)
        (nodeColBounds_holds db g fuel k c)
    | tableSpool k =>
      rw [hp] at hexec
      have hread : read (tables db g) i = read (tables db g) k := hexec.symm
      rw [hread]
      exact nodeColBounds_holds db g fuel k c
    | exchange _ k =>
      rw [hp] at hexec
      have hread : read (tables db g) i = read (tables db g) k := hexec.symm
      rw [hread]
      exact nodeColBounds_holds db g fuel k c
    | _ => trivial

/-- Recover the schema of a `VALUES`-backed node (or `UNION` tree of `VALUES`) for empty replacement. -/
def inferValuesSchema (g : Graph) : Nat → Nat → Option Schema
  | 0, _ => none
  | fuel + 1, i =>
    match prior g i with
    | .values s _ => some s
    | .union _ l r =>
        (inferValuesSchema g fuel l).orElse fun _ => inferValuesSchema g fuel r
    | .filter _ k | .tableSpool k | .exchange _ k =>
        inferValuesSchema g fuel k
    | _ => none

/-- Check whether `prior g i` is already an empty `.values _ []` node. -/
private def isEmptyValuesNode : Node → Bool
  | .values _ [] => true
  | _ => false

/-- Recursively prune statically excluded branches of a `UNION ALL` tree (or direct `VALUES` node).
Returns `(survivingBranches, prunedAny)`. -/
def pruneUnionAll (g : Graph) (p : Pred) : Nat → Nat → List Nat × Bool
  | 0, i => ([i], false)
  | fuel + 1, i =>
    if predExcluded (nodeColBounds g (fuel + 1) i) p then
      ([], true)
    else
      match prior g i with
      | .union true l r =>
          let (ls, pl) := pruneUnionAll g p fuel l
          let (rs, pr) := pruneUnionAll g p fuel r
          (ls ++ rs, pl || pr)
      | _ => ([i], false)

theorem pruneUnionAll_sound (db : DB) (g : Graph) (p : Pred) :
    ∀ (fuel i : Nat),
      ((pruneUnionAll g p fuel i).1.map (read (tables db g))).flatten.filter (test p) =
        (read (tables db g) i).filter (test p)
  | 0, i => by
    simp [pruneUnionAll]
  | fuel + 1, i => by
    unfold pruneUnionAll
    split
    · next hex =>
      have hall := predExcluded_sound (nodeColBounds_holds db g (fuel + 1) i) hex
      simp only [List.map_nil, List.flatten_nil, List.filter_nil]
      symm
      exact List.filter_eq_nil_iff.mpr (by simpa using hall)
    · have hexec := prior_exec db g i
      cases hp : prior g i with
      | union all l r =>
        cases all with
        | false => simp
        | true =>
          rw [hp] at hexec
          have hread : read (tables db g) i =
              read (tables db g) l ++ read (tables db g) r := by
            simpa [Node.exec, setRows] using hexec.symm
          dsimp only
          rw [List.map_append, List.flatten_append, List.filter_append,
              pruneUnionAll_sound db g p fuel l, pruneUnionAll_sound db g p fuel r,
              ← List.filter_append, ← hread]
      | _ => simp

/-- Build a right-nested `UNION ALL` chain over two or more branch indices into `g`. -/
def buildUnionAll : List Nat → Graph
  | [b₁, b₂] => [.union true b₁ b₂]
  | b :: b₂ :: rest =>
      let tail := buildUnionAll (b₂ :: rest)
      .union true (b + tail.length) 0 :: tail
  | _ => []

theorem buildUnionAll_eval (db : DB) (g : Graph) :
    ∀ (b₁ b₂ : Nat) (rest : List Nat),
      eval db (buildUnionAll (b₁ :: b₂ :: rest) ++ g) =
        ((b₁ :: b₂ :: rest).map (read (tables db g))).flatten
  | b₁, b₂, [] => by
    simp [buildUnionAll, eval, tables_cons, Node.exec, setRows, read]
  | b₁, b₂, b₃ :: rest => by
    have ih := buildUnionAll_eval db g b₂ b₃ rest
    dsimp only [buildUnionAll]
    set tail := buildUnionAll (b₂ :: b₃ :: rest)
    change read (tables db (tail ++ g)) (b₁ + tail.length) ++
        read (tables db (tail ++ g)) 0 =
      read (tables db g) b₁ ++ ((b₂ :: b₃ :: rest).map (read (tables db g))).flatten
    rw [read_append db tail g b₁]
    have h0 : read (tables db (tail ++ g)) 0 = eval db (tail ++ g) := by
      cases ht : tail ++ g <;> rfl
    rw [h0, ih]

private theorem filter_union_distinct_drop_left {xs ys : Table} {p : Pred}
    (h : ∀ r ∈ xs, test p r = false) :
    (([] ++ ys).eraseDups).filter (test p) = ((xs ++ ys).eraseDups).filter (test p) := by
  have hnil : xs.filter (test p) = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
  rw [FilterLaws.filter_eraseDups, FilterLaws.filter_eraseDups, List.filter_append,
      List.filter_append, hnil, List.filter_nil]

private theorem filter_union_distinct_drop_right {xs ys : Table} {p : Pred}
    (h : ∀ r ∈ ys, test p r = false) :
    ((xs ++ []).eraseDups).filter (test p) = ((xs ++ ys).eraseDups).filter (test p) := by
  have hnil : ys.filter (test p) = [] := List.filter_eq_nil_iff.mpr (by simpa using h)
  rw [FilterLaws.filter_eraseDups, FilterLaws.filter_eraseDups, List.filter_append,
      List.filter_append, hnil, List.filter_nil]

/-- Certified constraint-exclusion expansion (`access.constraint-exclusion`):
- Prunes statically impossible `VALUES` children and composite `UNION ALL` branch trees
  using certified min/max and null-presence bounds without executing the full filter.
- Also prunes statically impossible branches of `UNION DISTINCT` (`union false`). -/
def constraintExclusionRule : Expansion where
  apply g n := match n with
    | .filter p i =>
      let fuel := min g.length 6
      match prior g i with
      | .union false l r =>
        let exL := predExcluded (nodeColBounds g fuel l) p
        let exR := predExcluded (nodeColBounds g fuel r) p
        if exL && exR then
          match inferValuesSchema g fuel i with
          | some s => .keep (.values s [])
          | none => .keep n
        else if exL && !isEmptyValuesNode (prior g l) then
          match inferValuesSchema g fuel l with
          | some s => ⟨[.filter p 0, .union false 0 (r + 1), .values s []], 0⟩
          | none => .keep n
        else if exR && !isEmptyValuesNode (prior g r) then
          match inferValuesSchema g fuel r with
          | some s => ⟨[.filter p 0, .union false (l + 1) 0, .values s []], 0⟩
          | none => .keep n
        else .keep n
      | _ =>
        let (surviving, pruned) := pruneUnionAll g p fuel i
        if !pruned then .keep n
        else
          match surviving with
          | [] =>
            match inferValuesSchema g fuel i with
            | some s => .keep (.values s [])
            | none => .keep n
          | [b] => .keep (.filter p b)
          | b₁ :: b₂ :: rest =>
            ⟨.filter p 0 :: buildUnionAll (b₁ :: b₂ :: rest), 0⟩
    | n => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      dsimp only
      set fuel := min g.length 6
      have hpe := prior_exec db g i
      cases hp : prior g i with
      | union all l r =>
        cases all with
        | false =>
          rw [hp] at hpe
          have hread : read (tables db g) i =
              (read (tables db g) l ++ read (tables db g) r).eraseDups := by
            simpa [Node.exec, setRows] using hpe.symm
          dsimp only
          split
          · next hboth =>
            simp only [Bool.and_eq_true] at hboth
            cases hs : inferValuesSchema g fuel i with
            | none => rfl
            | some s =>
              have hL := predExcluded_sound (nodeColBounds_holds db g fuel l) hboth.1
              have hR := predExcluded_sound (nodeColBounds_holds db g fuel r) hboth.2
              change [] = (read (tables db g) i).filter (test p)
              rw [hread]
              symm
              apply List.filter_eq_nil_iff.mpr
              intro row hrow
              rcases List.mem_append.mp (SetEq.mem_eraseDups.mp hrow) with hl | hr
              · simp [hL row hl]
              · simp [hR row hr]
          · split
            · next hleft =>
              simp only [Bool.and_eq_true] at hleft
              cases hs : inferValuesSchema g fuel l with
              | none => rfl
              | some s =>
                have hL := predExcluded_sound (nodeColBounds_holds db g fuel l) hleft.1
                change (([] ++ read (tables db (.values s [] :: g)) (r + 1)).eraseDups).filter (test p) =
                  (read (tables db g) i).filter (test p)
                rw [hread]
                simpa [tables_cons, read] using filter_union_distinct_drop_left hL
            · split
              · next hright =>
                simp only [Bool.and_eq_true] at hright
                cases hs : inferValuesSchema g fuel r with
                | none => rfl
                | some s =>
                  have hR := predExcluded_sound (nodeColBounds_holds db g fuel r) hright.1
                  change ((read (tables db (.values s [] :: g)) (l + 1) ++ []).eraseDups).filter (test p) =
                    (read (tables db g) i).filter (test p)
                  rw [hread]
                  simpa [tables_cons, read] using filter_union_distinct_drop_right hR
              · rfl
        | true =>
          dsimp only
          have hprune := pruneUnionAll_sound db g p fuel i
          cases hpr : pruneUnionAll g p fuel i with
          | mk surviving pruned =>
            rw [hpr] at hprune
            dsimp only at hprune ⊢
            split
            · rfl
            · cases surviving with
              | nil =>
                cases hs : inferValuesSchema g fuel i with
                | none => rfl
                | some s =>
                  change [] = (read (tables db g) i).filter (test p)
                  simpa using hprune
              | cons b bs =>
                cases bs with
                | nil =>
                  change (read (tables db g) b).filter (test p) =
                    (read (tables db g) i).filter (test p)
                  simpa using hprune
                | cons b₂ rest =>
                  change (read (tables db (buildUnionAll (b :: b₂ :: rest) ++ g)) 0).filter (test p) =
                    (read (tables db g) i).filter (test p)
                  have h0 : read (tables db (buildUnionAll (b :: b₂ :: rest) ++ g)) 0 =
                      eval db (buildUnionAll (b :: b₂ :: rest) ++ g) := by
                    cases hbu : buildUnionAll (b :: b₂ :: rest) ++ g <;> rfl
                  rw [h0, buildUnionAll_eval, hprune]
      | _ =>
        dsimp only
        have hprune := pruneUnionAll_sound db g p fuel i
        cases hpr : pruneUnionAll g p fuel i with
        | mk surviving pruned =>
          rw [hpr] at hprune
          dsimp only at hprune ⊢
          split
          · rfl
          · cases surviving with
            | nil =>
              cases hs : inferValuesSchema g fuel i with
              | none => rfl
              | some s =>
                change [] = (read (tables db g) i).filter (test p)
                simpa using hprune
            | cons b bs =>
              cases bs with
              | nil =>
                change (read (tables db g) b).filter (test p) =
                  (read (tables db g) i).filter (test p)
                simpa using hprune
              | cons b₂ rest =>
                change (read (tables db (buildUnionAll (b :: b₂ :: rest) ++ g)) 0).filter (test p) =
                  (read (tables db g) i).filter (test p)
                have h0 : read (tables db (buildUnionAll (b :: b₂ :: rest) ++ g)) 0 =
                    eval db (buildUnionAll (b :: b₂ :: rest) ++ g) := by
                  cases hbu : buildUnionAll (b :: b₂ :: rest) ++ g <;> rfl
                rw [h0, buildUnionAll_eval, hprune]
    | _ => rfl

/-- Certified exploration-phase rule for `access.constraint-exclusion` (priority 45). -/
def ExclusionTopicRule : Rule :=
  .ofExpansion
    ⟨"access.constraint-exclusion", "access", [.explore], 45,
      fun | .filter .. => true | _ => false⟩
    constraintExclusionRule

end SummonDB.DAG

