import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Semantics.CellOrder
import SummonDB.Semantics.Evaluation

namespace SummonDB.Statistics

/-!
# Pure Zone-Map & Fragment Summaries (Statistics Layer)

Mirrors storage segment / column zone-map summaries inside the `Statistics` layer so that
`Statistics` and `Cost` have zero dependencies on `Storage`. Thin adapters in
`SummonDB.Optimizer.Iceberg` convert `Storage.ColZoneMap` and `Storage.Segment` into these
types while preserving exact validity invariants.
-/

/-- Decidable `≤` relation derived from `Cell.compare?`. Returns `false` for NULLs,
non-comparable cells, and mismatched scalar types. -/
def statCellLe (x y : Cell) : Bool :=
  match x.compare? y with
  | some o => o.isLE
  | none => false

/-- Decidable `<` relation derived from `Cell.compare?`. -/
def statCellLt (x y : Cell) : Bool :=
  x.compare? y == some .lt

private theorem ratCmp_isLE_iff (a b : ℚ) :
    (if a < b then Ordering.lt else if a = b then .eq else .gt).isLE = true ↔ a ≤ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, le_of_lt h, Ordering.isLE]
  · simp [Ordering.isLE]
  · simp [not_lt_of_gt h, ne_of_gt h, not_le_of_gt h, Ordering.isLE]

private theorem ratCmp_swap (a b : ℚ) :
    (if b < a then Ordering.lt else if b = a then .eq else .gt) =
      (if a < b then Ordering.lt else if a = b then .eq else .gt).swap := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, not_lt_of_gt h, ne_of_gt h, Ordering.swap]
  · simp [Ordering.swap]
  · simp [h, not_lt_of_gt h, ne_of_gt h, Ordering.swap]

theorem statCell_compare?_swap (x y : Cell) :
    y.compare? x = (x.compare? y).map Ordering.swap := by
  cases x with
  | array _ | record _ | map _ =>
    cases y with
    | array _ | record _ | map _ => rfl
    | scalar b => cases b <;> rfl
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> rfl
    | scalar b =>
      cases a <;> cases b <;> try rfl
      · change some (if _ then _ else _) = some (Ordering.swap (if _ then _ else _))
        exact congrArg some (ratCmp_swap _ _)
      · exact congrArg some (Std.OrientedOrd.eq_swap)
      · exact congrArg some (Std.OrientedOrd.eq_swap)
      · exact congrArg some (Std.OrientedOrd.eq_swap)
      · exact congrArg some (Std.OrientedOrd.eq_swap)
      · exact congrArg some (Std.OrientedOrd.eq_swap)
      · exact congrArg some (Std.OrientedOrd.eq_swap)

theorem statCellLe_trans {x y z : Cell}
    (hxy : statCellLe x y = true) (hyz : statCellLe y z = true) :
    statCellLe x z = true := by
  cases x with
  | array _ | record _ | map _ => simp [statCellLe, Cell.compare?] at hxy
  | scalar a =>
    cases y with
    | array _ | record _ | map _ => cases a <;> simp [statCellLe, Cell.compare?] at hxy
    | scalar b =>
      cases z with
      | array _ | record _ | map _ => cases b <;> simp [statCellLe, Cell.compare?] at hyz
      | scalar c =>
        cases a <;> cases b <;> cases c <;>
          try (simp [statCellLe, Cell.compare?] at hxy hyz ⊢)
        · exact (ratCmp_isLE_iff _ _).2
            (_root_.le_trans ((ratCmp_isLE_iff _ _).1 hxy) ((ratCmp_isLE_iff _ _).1 hyz))
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz

theorem statCellLt_not_both_le {x y v : Cell}
    (hlt : statCellLt x y = true) (hvx : statCellLe v x = true) (hyv : statCellLe y v = true) :
    False := by
  have hle_yx : statCellLe y x = true := statCellLe_trans hyv hvx
  unfold statCellLt at hlt
  have hxy : x.compare? y = some .lt := eq_of_beq hlt
  have hyx : y.compare? x = some .gt := by
    rw [statCell_compare?_swap, hxy]; rfl
  unfold statCellLe at hle_yx
  rw [hyx] at hle_yx
  cases hle_yx

/-- Min/max and NULL summary for one column inside a data fragment. -/
structure ZoneSummary where
  bounds : Option (Cell × Cell)
  hasNull : Bool
  rowCount : Nat := 0
  nullCount : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- Semantic validity invariant for a `ZoneSummary` over `rows`. -/
def ZoneSummary.Valid (col : Nat) (zm : ZoneSummary) (rows : Table) : Prop :=
  ∀ r ∈ rows,
    let v := Row.atCol r col
    if v = .null then
      zm.hasNull = true
    else
      ∃ b, zm.bounds = some b ∧ statCellLe b.1 v = true ∧ statCellLe v b.2 = true

/-- Lightweight fragment summary with optional per-column zone maps and physical byte size. -/
structure FragmentData where
  rows : Table
  zones : List (Nat × ZoneSummary) := []
  byteSize : Nat := 0
  deriving Repr, DecidableEq

/-- Validity invariant: every recorded zone map is sound for `f.rows`. -/
def FragmentData.Valid (f : FragmentData) : Prop :=
  ∀ col zm, (col, zm) ∈ f.zones → zm.Valid col f.rows

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | p :: ps, h => by
    unfold List.lookup at h
    split at h
    · rename_i heq
      have h1 : k = p.1 := beq_iff_eq.mp heq
      cases h
      subst h1
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup_some h)

theorem FragmentData.zone?_valid {f : FragmentData} (hvalid : f.Valid) {col : Nat} {zm : ZoneSummary}
    (h : f.zones.lookup col = some zm) : zm.Valid col f.rows :=
  hvalid col zm (mem_of_lookup_some h)

/-- Concatenate the rows of a list of fragments. -/
def concatFragments (frags : List FragmentData) : Table :=
  frags.flatMap FragmentData.rows

theorem concatFragments_cons (f : FragmentData) (fs : List FragmentData) :
    concatFragments (f :: fs) = f.rows ++ concatFragments fs := rfl

@[simp] theorem concatFragments_nil : concatFragments [] = [] := rfl

theorem concatFragments_length (frags : List FragmentData) :
    (concatFragments frags).length = (frags.map (·.rows.length)).sum := by
  induction frags with
  | nil => rfl
  | cons f fs ih =>
    simp [concatFragments_cons, List.length_append, ih]

/-- Decidable `<` / `>` helpers for zone-map predicate pruning. -/
def statCellGt (x y : Cell) : Bool :=
  x.compare? y == some .gt

/-- Pruning decision for a single fragment against a predicate. -/
inductive FragmentDecision where
  | skip
  | acceptAll
  | residual
  deriving Repr, DecidableEq

/-- Conservative zone-map pruning decision for `f` on predicate `p`.
Only returns `.skip` when a valid zone map certifies zero matching rows. -/
def decideFragment (f : FragmentData) : Pred → FragmentDecision
  | .const true => .acceptAll
  | .const false | .unknown => .skip
  | .isNull (.col col) =>
    match f.zones.lookup col with
    | some zm =>
      if !zm.hasNull then .skip
      else if zm.bounds.isNone then .acceptAll
      else .residual
    | none => .residual
  | .eq (.col col) (.lit v) | .eq (.lit v) (.col col) =>
    if v == .null then .skip
    else
      match f.zones.lookup col with
      | some zm =>
        match zm.bounds with
        | none => .skip
        | some (lo, hi) =>
          if statCellLe lo v && statCellLe v hi then .residual else .skip
      | none => .residual
  | .and p q =>
    match decideFragment f p, decideFragment f q with
    | .skip, _ | _, .skip => .skip
    | .acceptAll, .acceptAll => .acceptAll
    | _, _ => .residual
  | .or p q =>
    match decideFragment f p, decideFragment f q with
    | .acceptAll, _ | _, .acceptAll => .acceptAll
    | .skip, .skip => .skip
    | _, _ => .residual
  | _ => .residual

theorem decideFragment_skip_sound {f : FragmentData} (hvalid : f.Valid) {p : Pred}
    (hskip : decideFragment f p = .skip) {r : Row} (hr : r ∈ f.rows) :
    test p r = false := by
  induction p with
  | const b =>
    cases b
    · simp [test, Pred.eval, Truth.accept]
    · simp [decideFragment] at hskip
  | unknown => simp [test, Pred.eval, Truth.accept]
  | isNull e =>
    cases e with
    | col col =>
      unfold decideFragment at hskip
      cases hzm : f.zones.lookup col with
      | none => simp [hzm] at hskip
      | some zm =>
        simp only [hzm] at hskip
        by_cases hnull : zm.hasNull = true
        · simp [hnull] at hskip
          split at hskip <;> cases hskip
        · have hv := f.zone?_valid hvalid hzm r hr
          dsimp only at hv
          by_cases hrv : Row.atCol r col = .null
          · simp [hrv] at hv; exact absurd hv hnull
          · simp [test, Pred.eval, Expr.eval, Truth.accept, hrv]
    | _ => simp [decideFragment] at hskip
  | eq e1 e2 =>
    have checkColLit : ∀ (col : Nat) (v : Cell),
        (v ≠ .null →
          (match f.zones.lookup col with
           | some zm =>
             match zm.bounds with
             | none => FragmentDecision.skip
             | some (lo, hi) => if statCellLe lo v = true ∧ statCellLe v hi = true then FragmentDecision.residual else .skip
           | none => .residual) = .skip) →
        Cell.sqlEq (Row.atCol r col) v ≠ some true := by
      intro col v hcond heq
      by_cases hvn : v = .null
      · subst hvn
        cases hc : Row.atCol r col <;> simp [Cell.sqlEq] at heq
      · have hcond' := hcond hvn
        have hr_eq : Row.atCol r col = v := by
          cases h1 : Row.atCol r col <;> cases v <;> simp_all [Cell.sqlEq]
        have hr_ne : Row.atCol r col ≠ .null := hr_eq ▸ hvn
        cases hzm : f.zones.lookup col with
        | none => simp [hzm] at hcond'
        | some zm =>
          simp only [hzm] at hcond'
          have hv := f.zone?_valid hvalid hzm r hr
          dsimp only at hv
          simp only [hr_ne, ↓reduceIte] at hv
          rcases hv with ⟨⟨lo, hi⟩, hb, hlo, hhi⟩
          simp only [hb, hr_eq] at hcond' hlo hhi
          simp [hlo, hhi] at hcond'
    cases e1 <;> cases e2 <;> try (simp [decideFragment] at hskip)
    · rename_i v col
      have hneq := checkColLit col v (by simpa [decideFragment] using hskip)
      unfold test Pred.eval Expr.eval Truth.accept
      cases h : Cell.sqlEq v (Row.atCol r col) with
      | none => rfl
      | some b =>
        cases b
        · rfl
        · exfalso; apply hneq
          have hsym : Cell.sqlEq (Row.atCol r col) v = Cell.sqlEq v (Row.atCol r col) := by
            unfold Cell.sqlEq
            by_cases h1 : v = .null <;> by_cases h2 : Row.atCol r col = .null <;> simp [h1, h2, eq_comm]
          rw [hsym, h]
    · rename_i col v
      have hneq := checkColLit col v (by simpa [decideFragment] using hskip)
      unfold test Pred.eval Expr.eval Truth.accept
      cases h : Cell.sqlEq (Row.atCol r col) v with
      | none => rfl
      | some b =>
        cases b
        · rfl
        · exact absurd h hneq
  | and p1 p2 ih1 ih2 =>
    unfold decideFragment at hskip
    cases h1 : decideFragment f p1 <;> cases h2 : decideFragment f p2 <;>
      simp [h1, h2] at hskip
    · simp [test_and, ih1 h1]
    · simp [test_and, ih1 h1]
    · simp [test_and, ih1 h1]
    · simp [test_and, ih2 h2]
    · simp [test_and, ih2 h2]
  | or p1 p2 ih1 ih2 =>
    unfold decideFragment at hskip
    cases h1 : decideFragment f p1 <;> cases h2 : decideFragment f p2 <;>
      simp [h1, h2] at hskip
    have hp1 := ih1 h1
    have hp2 := ih2 h2
    simp only [test, Pred.eval, Truth.accept] at hp1 hp2 ⊢
    cases htv1 : Pred.eval r p1 with
    | none =>
      cases htv2 : Pred.eval r p2 with
      | none => rfl
      | some b2 => simp [htv2] at hp2; simp [hp2, Truth.or]
    | some b1 =>
      simp [htv1] at hp1
      cases htv2 : Pred.eval r p2 with
      | none => simp [hp1, Truth.or]
      | some b2 => simp [htv2] at hp2; simp [hp1, hp2, Truth.or]
  | _ => simp [decideFragment] at hskip

end SummonDB.Statistics
