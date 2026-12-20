import SummonDB.Storage.Pruning.Segments

namespace SummonDB.Storage

/-! ## Certified pruning decisions and exact residual filtering -/

/-- Per-segment execution decision produced by metadata pruning:
- `skip`: guaranteed that no row in the segment satisfies the predicate.
- `acceptAll`: guaranteed that every row in the segment satisfies the predicate.
- `residual pred`: must evaluate `pred` row-by-row on the segment; `pred` is
  semantically equivalent to the original predicate on every row of the segment. -/
inductive SegmentDecision where
  | skip
  | acceptAll
  | residual (pred : Pred)
  deriving Repr, DecidableEq, Hashable

/-- Soundness contract for a `SegmentDecision` with respect to `Pred.eval`
(via `SummonDB.test`). -/
def SegmentDecision.Sound (rows : Table) (p : Pred) : SegmentDecision → Prop
  | .skip => ∀ r ∈ rows, test p r = false
  | .acceptAll => ∀ r ∈ rows, test p r = true
  | .residual q => ∀ r ∈ rows, test q r = test p r

/-- Execute a `SegmentDecision` on a segment's rows using exact residual
filtering via `SummonDB.test` (`Truth.accept ∘ Pred.eval`). -/
def evalDecision (rows : Table) : SegmentDecision → Table
  | .skip => []
  | .acceptAll => rows
  | .residual q => rows.filter (test q)

theorem evalDecision_eq_filter {rows : Table} {p : Pred} {d : SegmentDecision}
    (h : d.Sound rows p) :
    evalDecision rows d = rows.filter (test p) := by
  cases d with
  | skip =>
    simp only [evalDecision]
    symm
    rw [List.filter_eq_nil_iff]
    intro r hr
    simp [h r hr]
  | acceptAll =>
    simp only [evalDecision]
    symm
    exact List.filter_eq_self.2 h
  | residual q =>
    simp only [evalDecision]
    exact List.filter_congr (fun r hr => h r hr)

/-- Certified min/max decision for `Pred.gt a b` on `seg`.
Handles column-vs-literal (`col > lit`, `lit > col`), literal-vs-literal,
and column-vs-column comparisons, safely falling back to `.residual (.gt a b)`
for arbitrary expressions or missing zone maps. -/
def decideGt (seg : Segment) (a b : Expr) : SegmentDecision :=
  match a, b with
  | .col c, .lit v =>
    match seg.zone? c with
    | none => .residual (.gt a b)
    | some zm =>
      match zm.bounds with
      | none => .skip
      | some (lo, hi) =>
        if !(cellGt hi v) then
          .skip
        else if !zm.hasNull && cellGt lo v then
          .acceptAll
        else
          .residual (.gt a b)
  | .lit v, .col c =>
    match seg.zone? c with
    | none => .residual (.gt a b)
    | some zm =>
      match zm.bounds with
      | none => .skip
      | some (lo, hi) =>
        if !(cellGt v lo) then
          .skip
        else if !zm.hasNull && cellGt v hi then
          .acceptAll
        else
          .residual (.gt a b)
  | .lit v1, .lit v2 =>
    if cellGt v1 v2 then .acceptAll else .skip
  | .col c1, .col c2 =>
    match seg.zone? c1, seg.zone? c2 with
    | some zm1, some zm2 =>
      match zm1.bounds, zm2.bounds with
      | none, _ | _, none => .skip
      | some (lo1, hi1), some (lo2, hi2) =>
        if !(cellGt hi1 lo2) then
          .skip
        else if !zm1.hasNull && !zm2.hasNull && cellGt lo1 hi2 then
          .acceptAll
        else
          .residual (.gt a b)
    | some zm1, none =>
      if zm1.bounds.isNone then .skip else .residual (.gt a b)
    | none, some zm2 =>
      if zm2.bounds.isNone then .skip else .residual (.gt a b)
    | none, none => .residual (.gt a b)
  | _, _ => .residual (.gt a b)

/-- Certified min/max decision for `Pred.eq a b` on `seg`.
Handles column-vs-literal, literal-vs-literal, and column-vs-column equality
(skipping disjoint ranges or incompatible scalar types). -/
def decideEq (seg : Segment) (a b : Expr) : SegmentDecision :=
  match a, b with
  | .col c, .lit v | .lit v, .col c =>
    if v == .null then
      .skip
    else
      match seg.zone? c with
      | none => .residual (.eq a b)
      | some zm =>
        match zm.bounds with
        | none => .skip
        | some (lo, hi) =>
          if !(cellLe lo v && cellLe v hi) then
            .skip
          else if !zm.hasNull && lo == v && hi == v then
            .acceptAll
          else
            .residual (.eq a b)
  | .lit v1, .lit v2 =>
    if v1 != .null && v1 == v2 then .acceptAll else .skip
  | .col c1, .col c2 =>
    match seg.zone? c1, seg.zone? c2 with
    | some zm1, some zm2 =>
      match zm1.bounds, zm2.bounds with
      | none, _ | _, none => .skip
      | some (lo1, hi1), some (lo2, hi2) =>
        if cellGt lo1 hi2 || cellGt lo2 hi1 || !cellComparable lo1 lo2 then
          .skip
        else if !zm1.hasNull && !zm2.hasNull && lo1 == hi1 && lo2 == hi2 && lo1 == lo2 then
          .acceptAll
        else
          .residual (.eq a b)
    | some zm1, none =>
      if zm1.bounds.isNone then .skip else .residual (.eq a b)
    | none, some zm2 =>
      if zm2.bounds.isNone then .skip else .residual (.eq a b)
    | none, none => .residual (.eq a b)
  | _, _ => .residual (.eq a b)

/-- Certified min/max and NULL-aware decision for `Pred.notDistinct a b`
(`IS NOT DISTINCT FROM`), where `NULL` equals `NULL`. -/
def decideNotDistinct (seg : Segment) (a b : Expr) : SegmentDecision :=
  match a, b with
  | .col c, .lit v | .lit v, .col c =>
    match seg.zone? c with
    | none => .residual (.notDistinct a b)
    | some zm =>
      if v == .null then
        if !zm.hasNull then
          .skip
        else if zm.bounds.isNone then
          .acceptAll
        else
          .residual (.notDistinct a b)
      else
        match zm.bounds with
        | none => .skip
        | some (lo, hi) =>
          if !(cellLe lo v && cellLe v hi) then
            .skip
          else if !zm.hasNull && lo == v && hi == v then
            .acceptAll
          else
            .residual (.notDistinct a b)
  | .lit v1, .lit v2 =>
    if v1 == v2 then .acceptAll else .skip
  | _, _ => .residual (.notDistinct a b)

/-- Certified decision for `Pred.neg p` under SQL three-valued logic.
Only returns `.acceptAll` when every row in the segment is guaranteed to
evaluate `p` to `some false` (never `none`/UNKNOWN). -/
def decideNeg (seg : Segment) (p : Pred) (inner : SegmentDecision) : SegmentDecision :=
  match inner with
  | .acceptAll => .skip
  | _ =>
    match p with
    | .isNull (.col c) =>
      match seg.zone? c with
      | none => .residual (.neg p)
      | some zm =>
        if !zm.hasNull then .acceptAll
        else if zm.bounds.isNone then .skip
        else .residual (.neg p)
    | .notDistinct a b =>
      match decideNotDistinct seg a b with
      | .skip => .acceptAll
      | .acceptAll => .skip
      | .residual _ => .residual (.neg p)
    | .gt (.col c) (.lit v) =>
      match seg.zone? c with
      | none => .residual (.neg p)
      | some zm =>
        match zm.bounds with
        | none => .residual (.neg p)
        | some (_, hi) =>
          if !zm.hasNull && cellLe hi v then .acceptAll
          else .residual (.neg p)
    | .gt (.lit v) (.col c) =>
      match seg.zone? c with
      | none => .residual (.neg p)
      | some zm =>
        match zm.bounds with
        | none => .residual (.neg p)
        | some (lo, _) =>
          if !zm.hasNull && cellLe v lo then .acceptAll
          else .residual (.neg p)
    | .eq (.col c) (.lit v) | .eq (.lit v) (.col c) =>
      if v == .null then
        .residual (.neg p)
      else
        match seg.zone? c with
        | none => .residual (.neg p)
        | some zm =>
          match zm.bounds with
          | none => .residual (.neg p)
          | some (lo, hi) =>
            if !zm.hasNull && !(cellLe lo v && cellLe v hi) then .acceptAll
            else .residual (.neg p)
    | _ => .residual (.neg p)

/-- Certified segment-level decision with exact residual simplification for
general `Pred`, built around `decideGt`, `decideEq`, `decideNotDistinct`,
3VL-safe `decideNeg`, NULL metadata, and boolean connectives. -/
def decideSegment (seg : Segment) : Pred → SegmentDecision
  | .const true => .acceptAll
  | .const false => .skip
  | .unknown => .skip
  | .gt a b => decideGt seg a b
  | .eq a b => decideEq seg a b
  | .notDistinct a b => decideNotDistinct seg a b
  | .isNull (.col c) =>
    match seg.zone? c with
    | none => .residual (.isNull (.col c))
    | some zm =>
      if !zm.hasNull then
        .skip
      else if zm.bounds.isNone then
        .acceptAll
      else
        .residual (.isNull (.col c))
  | .and a b =>
    match decideSegment seg a, decideSegment seg b with
    | .skip, _ | _, .skip => .skip
    | .acceptAll, .acceptAll => .acceptAll
    | .acceptAll, .residual b' => .residual b'
    | .residual a', .acceptAll => .residual a'
    | .residual a', .residual b' => .residual (.and a' b')
  | .or a b =>
    match decideSegment seg a, decideSegment seg b with
    | .acceptAll, _ | _, .acceptAll => .acceptAll
    | .skip, .skip => .skip
    | .skip, .residual b' => .residual b'
    | .residual a', .skip => .residual a'
    | .residual a', .residual b' => .residual (.or a' b')
  | .neg p => decideNeg seg p (decideSegment seg p)
  | p => .residual p

private theorem test_gt_false_of_zone_none_bounds {seg : Segment} (hvalid : seg.Valid)
    {a b : Expr} {c : Nat} {zm : ColZoneMap}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none)
    (hcol : a = .col c ∨ b = .col c) :
    ∀ r ∈ seg.rows, test (.gt a b) r = false := by
  have hzm := seg.zone?_valid hvalid hz
  intro r hr
  have hrow := hzm r hr
  have hnull : Row.atCol r c = .null := by
    by_contra hnn
    simp [hnn, hb] at hrow
  rw [test_gt]
  rcases hcol with rfl | rfl <;> simp [Expr.eval, hnull]

theorem decideGt_sound (seg : Segment) (hvalid : seg.Valid) (a b : Expr) :
    (decideGt seg a b).Sound seg.rows (.gt a b) := by
  cases a with
  | col c =>
    cases b with
    | lit v =>
      simp only [decideGt]
      cases hz : seg.zone? c with
      | none => simp only [hz]; intro r _; rfl
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        cases hb : zm.bounds with
        | none =>
          simp only [hz, hb, SegmentDecision.Sound]
          exact test_gt_false_of_zone_none_bounds hvalid hz hb (.inl rfl)
        | some bnd =>
          rcases bnd with ⟨lo, hi⟩
          cases hgt : cellGt hi v with
          | false =>
            simp only [hz, hb, hgt, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [Expr.eval, hnull]
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', _, hle_hi⟩
              injection hb' with hbeq; subst hbeq
              exact not_cellGt_of_cellLe_of_not_cellGt hle_hi hgt
          | true =>
            simp only [hz, hb, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hacc : (!zm.hasNull && cellGt lo v) = true
            · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              rw [test_gt]
              have hrow := hzm r hr
              have ⟨hnonull, hlo_gt⟩ : zm.hasNull = false ∧ cellGt lo v = true := by
                simpa [Bool.and_eq_true] using hacc
              by_cases hnull : Row.atCol r c = .null
              · simp [hnull, hnonull] at hrow
              · simp only [hnull, ↓reduceIte, hb] at hrow
                rcases hrow with ⟨b', hb', hlo_le, _⟩
                injection hb' with hbeq; subst hbeq
                exact cellGt_of_cellLe_of_cellGt hlo_le hlo_gt
            · simp only [hacc, ↓reduceIte]
              intro r _; rfl
    | col c2 =>
      simp only [decideGt]
      cases hz1 : seg.zone? c with
      | none =>
        cases hz2 : seg.zone? c2 with
        | none => simp only [hz1, hz2]; intro r _; rfl
        | some zm2 =>
          have hzm2 := seg.zone?_valid hvalid hz2
          cases hb2 : zm2.bounds with
          | none =>
            simp only [hz1, hz2, hb2, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            exact test_gt_false_of_zone_none_bounds hvalid hz2 hb2 (.inr rfl)
          | some _ =>
            simp only [hz1, hz2, hb2, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
      | some zm1 =>
        have hzm1 := seg.zone?_valid hvalid hz1
        cases hz2 : seg.zone? c2 with
        | none =>
          cases hb1 : zm1.bounds with
          | none =>
            simp only [hz1, hz2, hb1, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            exact test_gt_false_of_zone_none_bounds hvalid hz1 hb1 (.inl rfl)
          | some _ =>
            simp only [hz1, hz2, hb1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
        | some zm2 =>
          have hzm2 := seg.zone?_valid hvalid hz2
          cases hb1 : zm1.bounds with
          | none =>
            simp only [hz1, hz2, hb1, SegmentDecision.Sound]
            exact test_gt_false_of_zone_none_bounds hvalid hz1 hb1 (.inl rfl)
          | some bnd1 =>
            rcases bnd1 with ⟨lo1, hi1⟩
            cases hb2 : zm2.bounds with
            | none =>
              simp only [hz1, hz2, hb1, hb2, SegmentDecision.Sound]
              exact test_gt_false_of_zone_none_bounds hvalid hz2 hb2 (.inr rfl)
            | some bnd2 =>
              rcases bnd2 with ⟨lo2, hi2⟩
              cases hgt : cellGt hi1 lo2 with
              | false =>
                simp only [hz1, hz2, hb1, hb2, hgt, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
                intro r hr
                rw [test_gt]
                have hrow1 := hzm1 r hr
                have hrow2 := hzm2 r hr
                by_cases hnull1 : Row.atCol r c = .null
                · simp [Expr.eval, hnull1]
                · by_cases hnull2 : Row.atCol r c2 = .null
                  · simp [Expr.eval, hnull2]
                  · simp only [hnull1, ↓reduceIte, hb1] at hrow1
                    simp only [hnull2, ↓reduceIte, hb2] at hrow2
                    rcases hrow1 with ⟨b1', hb1', _, hle1⟩
                    rcases hrow2 with ⟨b2', hb2', hle2, _⟩
                    injection hb1' with hb1eq; subst hb1eq
                    injection hb2' with hb2eq; subst hb2eq
                    have h1 := not_cellGt_of_cellLe_of_not_cellGt hle1 hgt
                    exact not_cellGt_of_not_cellGt_of_cellLe h1 hle2
              | true =>
                simp only [hz1, hz2, hb1, hb2, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                by_cases hacc : (!zm1.hasNull && !zm2.hasNull && cellGt lo1 hi2) = true
                · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
                  intro r hr
                  rw [test_gt]
                  have hrow1 := hzm1 r hr
                  have hrow2 := hzm2 r hr
                  have ⟨⟨hnn1, hnn2⟩, hgt12⟩ :
                      (zm1.hasNull = false ∧ zm2.hasNull = false) ∧ cellGt lo1 hi2 = true := by
                    simpa [Bool.and_eq_true] using hacc
                  by_cases hnull1 : Row.atCol r c = .null
                  · simp [hnull1, hnn1] at hrow1
                  · by_cases hnull2 : Row.atCol r c2 = .null
                    · simp [hnull2, hnn2] at hrow2
                    · simp only [hnull1, ↓reduceIte, hb1] at hrow1
                      simp only [hnull2, ↓reduceIte, hb2] at hrow2
                      rcases hrow1 with ⟨b1', hb1', hle1, _⟩
                      rcases hrow2 with ⟨b2', hb2', _, hle2⟩
                      injection hb1' with hb1eq; subst hb1eq
                      injection hb2' with hb2eq; subst hb2eq
                      have h1 := cellGt_of_cellLe_of_cellGt hle1 hgt12
                      exact cellGt_of_cellGt_of_cellLe h1 hle2
                · simp only [hacc, ↓reduceIte]
                  intro r _; rfl
    | abs _ | add _ _ | mul _ _ | call _ _ _ =>
      intro r _; rfl
  | lit v =>
    cases b with
    | col c =>
      simp only [decideGt]
      cases hz : seg.zone? c with
      | none => simp only [hz]; intro r _; rfl
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        cases hb : zm.bounds with
        | none =>
          simp only [hz, hb, SegmentDecision.Sound]
          exact test_gt_false_of_zone_none_bounds hvalid hz hb (.inr rfl)
        | some bnd =>
          rcases bnd with ⟨lo, hi⟩
          cases hgt : cellGt v lo with
          | false =>
            simp only [hz, hb, hgt, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [Expr.eval, hnull]
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo_le, _⟩
              injection hb' with hbeq; subst hbeq
              exact not_cellGt_of_not_cellGt_of_cellLe hgt hlo_le
          | true =>
            simp only [hz, hb, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hacc : (!zm.hasNull && cellGt v hi) = true
            · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              rw [test_gt]
              have hrow := hzm r hr
              have ⟨hnonull, hv_gt⟩ : zm.hasNull = false ∧ cellGt v hi = true := by
                simpa [Bool.and_eq_true] using hacc
              by_cases hnull : Row.atCol r c = .null
              · simp [hnull, hnonull] at hrow
              · simp only [hnull, ↓reduceIte, hb] at hrow
                rcases hrow with ⟨b', hb', _, hle_hi⟩
                injection hb' with hbeq; subst hbeq
                exact cellGt_of_cellGt_of_cellLe hv_gt hle_hi
            · simp only [hacc, ↓reduceIte]
              intro r _; rfl
    | lit v2 =>
      simp only [decideGt]
      cases h : cellGt v v2 with
      | true =>
        simp only [h, ↓reduceIte, SegmentDecision.Sound]
        intro r _; rw [test_gt]; exact h
      | false =>
        simp only [h, Bool.false_eq_true, ↓reduceIte, SegmentDecision.Sound]
        intro r _; rw [test_gt]; exact h
    | abs _ | add _ _ | mul _ _ | call _ _ _ =>
      intro r _; rfl
  | abs _ | add _ _ | mul _ _ | call _ _ _ =>
    intro r _; rfl

private theorem test_eq_iff (r : Row) (a b : Expr) :
    test (.eq a b) r = true ↔ a.eval r ≠ .null ∧ a.eval r = b.eval r := by
  rw [← Pred.eq_spec, ← accept_eq_true_iff, test]

private theorem test_eq_false_of_not {r : Row} {a b : Expr}
    (h : ¬ (a.eval r ≠ .null ∧ a.eval r = b.eval r)) :
    test (.eq a b) r = false := by
  cases ht : test (.eq a b) r
  · rfl
  · exact False.elim (h ((test_eq_iff r a b).1 ht))

private theorem test_eq_comm (r : Row) (a b : Expr) :
    test (.eq a b) r = test (.eq b a) r := by
  rw [Bool.eq_iff_iff, test_eq_iff, test_eq_iff]
  exact ⟨fun ⟨h, heq⟩ => ⟨heq ▸ h, heq.symm⟩, fun ⟨h, heq⟩ => ⟨heq ▸ h, heq.symm⟩⟩

private theorem decideEq_lit_col_eq (seg : Segment) (c : Nat) (v : Cell) :
    decideEq seg (.lit v) (.col c) =
      match decideEq seg (.col c) (.lit v) with
      | .residual _ => .residual (.eq (.lit v) (.col c))
      | d => d := by
  unfold decideEq; dsimp only
  split <;> (try rfl)
  all_goals split <;> (try rfl)
  all_goals split <;> (try rfl)
  all_goals split <;> (try rfl)
  all_goals split <;> rfl

private theorem decideEq_col_lit_sound (seg : Segment) (hvalid : seg.Valid) (c : Nat) (v : Cell) :
    (decideEq seg (.col c) (.lit v)).Sound seg.rows (.eq (.col c) (.lit v)) := by
  simp only [decideEq]
  by_cases hvnull : v = .null
  · simp only [beq_iff_eq, hvnull, ↓reduceIte, SegmentDecision.Sound]
    intro r _
    apply test_eq_false_of_not
    intro ⟨hnn, heq⟩
    exact hnn (by simpa [Expr.eval, hvnull] using heq)
  · simp only [beq_iff_eq, hvnull, ↓reduceIte]
    cases hz : seg.zone? c with
    | none => simp only [hz]; intro r _; rfl
    | some zm =>
      have hzm := seg.zone?_valid hvalid hz
      cases hb : zm.bounds with
      | none =>
        simp only [hz, hb, SegmentDecision.Sound]
        intro r hr
        apply test_eq_false_of_not
        intro ⟨hnn, _⟩
        have hrow := hzm r hr
        simp [Expr.eval] at hnn
        simp [hnn, hb] at hrow
      | some bnd =>
        rcases bnd with ⟨lo, hi⟩
        cases hin : (cellLe lo v && cellLe v hi) with
        | false =>
          simp only [hz, hb, hin, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
          intro r hr
          apply test_eq_false_of_not
          intro ⟨hnn, heq⟩
          have hrow := hzm r hr
          simp [Expr.eval] at hnn heq
          simp only [hnn, ↓reduceIte, hb] at hrow
          rcases hrow with ⟨b', hb', hlo, hhi⟩
          injection hb' with hbeq; subst hbeq
          rw [heq] at hlo hhi
          simp [hlo, hhi] at hin
        | true =>
          simp only [hz, hb, hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hacc : (!zm.hasNull && lo == v && hi == v) = true
          · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_eq_iff]
            have ⟨⟨hnn, hlo_eq⟩, hhi_eq⟩ :
                (zm.hasNull = false ∧ lo = v) ∧ hi = v := by
              simpa [Bool.and_eq_true] using hacc
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [hnull, hnn] at hrow
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo, hhi⟩
              injection hb' with hbeq; subst hbeq
              subst hlo_eq; subst hhi_eq
              exact ⟨hnull, (cellLe_antisymm hlo hhi).symm⟩
          · simp only [hacc, ↓reduceIte]
            intro r _; rfl

theorem decideEq_sound (seg : Segment) (hvalid : seg.Valid) (a b : Expr) :
    (decideEq seg a b).Sound seg.rows (.eq a b) := by
  cases a with
  | col c =>
    cases b with
    | lit v => exact decideEq_col_lit_sound seg hvalid c v
    | col c2 =>
      simp only [decideEq]
      cases hz1 : seg.zone? c with
      | none =>
        cases hz2 : seg.zone? c2 with
        | none => simp only [hz1, hz2]; intro r _; rfl
        | some zm2 =>
          have hzm2 := seg.zone?_valid hvalid hz2
          cases hb2 : zm2.bounds with
          | none =>
            simp only [hz1, hz2, hb2, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            apply test_eq_false_of_not
            intro ⟨hnn, heq⟩
            have hrow2 := hzm2 r hr
            simp [Expr.eval] at hnn heq
            have hnn2 : Row.atCol r c2 ≠ .null := by rw [← heq]; exact hnn
            simp [hnn2, hb2] at hrow2
          | some _ =>
            simp only [hz1, hz2, hb2, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
      | some zm1 =>
        have hzm1 := seg.zone?_valid hvalid hz1
        cases hz2 : seg.zone? c2 with
        | none =>
          cases hb1 : zm1.bounds with
          | none =>
            simp only [hz1, hz2, hb1, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            apply test_eq_false_of_not
            intro ⟨hnn, _⟩
            have hrow1 := hzm1 r hr
            simp [Expr.eval] at hnn
            simp [hnn, hb1] at hrow1
          | some _ =>
            simp only [hz1, hz2, hb1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
        | some zm2 =>
          have hzm2 := seg.zone?_valid hvalid hz2
          cases hb1 : zm1.bounds with
          | none =>
            simp only [hz1, hz2, hb1, SegmentDecision.Sound]
            intro r hr
            apply test_eq_false_of_not
            intro ⟨hnn, _⟩
            have hrow1 := hzm1 r hr
            simp [Expr.eval] at hnn
            simp [hnn, hb1] at hrow1
          | some bnd1 =>
            rcases bnd1 with ⟨lo1, hi1⟩
            cases hb2 : zm2.bounds with
            | none =>
              simp only [hz1, hz2, hb1, hb2, SegmentDecision.Sound]
              intro r hr
              apply test_eq_false_of_not
              intro ⟨hnn, heq⟩
              have hrow2 := hzm2 r hr
              simp [Expr.eval] at hnn heq
              have hnn2 : Row.atCol r c2 ≠ .null := by rw [← heq]; exact hnn
              simp [hnn2, hb2] at hrow2
            | some bnd2 =>
              rcases bnd2 with ⟨lo2, hi2⟩
              by_cases hdisj : (cellGt lo1 hi2 || cellGt lo2 hi1 || !cellComparable lo1 lo2) = true
              · simp only [hz1, hz2, hb1, hb2, hdisj, ↓reduceIte, SegmentDecision.Sound]
                intro r hr
                apply test_eq_false_of_not
                intro ⟨hnn, heq⟩
                simp [Expr.eval] at hnn heq
                have hnn2 : Row.atCol r c2 ≠ .null := by rw [← heq]; exact hnn
                have hrow1 := hzm1 r hr
                have hrow2 := hzm2 r hr
                simp only [hnn, ↓reduceIte, hb1] at hrow1
                simp only [hnn2, ↓reduceIte, hb2] at hrow2
                rcases hrow1 with ⟨b1', hb1', hlo1, hhi1⟩
                rcases hrow2 with ⟨b2', hb2', hlo2, hhi2⟩
                injection hb1' with hb1eq; subst hb1eq
                injection hb2' with hb2eq; subst hb2eq
                rw [heq] at hlo1 hhi1
                simp only [Bool.or_eq_true, Bool.not_eq_true'] at hdisj
                rcases hdisj with (hgt1 | hgt2) | hnc
                · have hle : cellLe lo1 hi2 = true := cellLe_trans hlo1 hhi2
                  have hng := not_cellGt_of_cellLe_of_not_cellGt hle (by
                    cases h : cellGt hi2 hi2 with
                    | false => rfl
                    | true => exact absurd rfl (ne_of_cellGt h))
                  rw [hgt1] at hng; cases hng
                · have hle : cellLe lo2 hi1 = true := cellLe_trans hlo2 hhi1
                  have hng := not_cellGt_of_cellLe_of_not_cellGt hle (by
                    cases h : cellGt hi1 hi1 with
                    | false => rfl
                    | true => exact absurd rfl (ne_of_cellGt h))
                  rw [hgt2] at hng; cases hng
                · have hc1 : cellComparable lo1 (Row.atCol r c2) = true := cellComparable_of_cellLe hlo1
                  have hc2 : cellComparable (Row.atCol r c2) lo2 = true :=
                    cellComparable_symm (cellComparable_of_cellLe hlo2)
                  have hc12 := cellComparable_trans hc1 hc2
                  rw [hnc] at hc12; cases hc12
              · simp only [hz1, hz2, hb1, hb2, hdisj, ↓reduceIte]
                by_cases hacc : (!zm1.hasNull && !zm2.hasNull && lo1 == hi1 && lo2 == hi2 && lo1 == lo2) = true
                · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
                  intro r hr
                  rw [test_eq_iff]
                  have ⟨⟨⟨⟨hnn1, hnn2⟩, heq1⟩, heq2⟩, heq12⟩ :
                      (((zm1.hasNull = false ∧ zm2.hasNull = false) ∧ lo1 = hi1) ∧ lo2 = hi2) ∧ lo1 = lo2 := by
                    simpa [Bool.and_eq_true] using hacc
                  have hrow1 := hzm1 r hr
                  have hrow2 := hzm2 r hr
                  by_cases hnull1 : Row.atCol r c = .null
                  · simp [hnull1, hnn1] at hrow1
                  · by_cases hnull2 : Row.atCol r c2 = .null
                    · simp [hnull2, hnn2] at hrow2
                    · simp only [hnull1, ↓reduceIte, hb1] at hrow1
                      simp only [hnull2, ↓reduceIte, hb2] at hrow2
                      rcases hrow1 with ⟨b1', hb1', hlo1, hhi1⟩
                      rcases hrow2 with ⟨b2', hb2', hlo2, hhi2⟩
                      injection hb1' with hb1eq; subst hb1eq
                      injection hb2' with hb2eq; subst hb2eq
                      subst heq1; subst heq2; subst heq12
                      have hr1 : Row.atCol r c = lo1 := (cellLe_antisymm hlo1 hhi1).symm
                      have hr2 : Row.atCol r c2 = lo1 := (cellLe_antisymm hlo2 hhi2).symm
                      exact ⟨hnull1, by simp [Expr.eval, hr1, hr2]⟩
                · simp only [hacc, ↓reduceIte]
                  intro r _; rfl
    | abs _ | add _ _ | mul _ _ | call _ _ _ => intro r _; rfl
  | lit v =>
    cases b with
    | col c =>
      have h := decideEq_col_lit_sound seg hvalid c v
      rw [decideEq_lit_col_eq]
      cases hd : decideEq seg (.col c) (.lit v) with
      | skip => rw [hd] at h; intro r hr; rw [test_eq_comm]; exact h r hr
      | acceptAll => rw [hd] at h; intro r hr; rw [test_eq_comm]; exact h r hr
      | residual _ => intro r _; rfl
    | lit v2 =>
      simp only [decideEq]
      by_cases h : (v != .null && v == v2) = true
      · simp only [h, ↓reduceIte, SegmentDecision.Sound]
        intro r _
        rw [test_eq_iff]
        have ⟨hnn, heq⟩ : v ≠ .null ∧ v = v2 := by simpa [Bool.and_eq_true] using h
        exact ⟨hnn, heq⟩
      · simp only [h, ↓reduceIte, SegmentDecision.Sound]
        intro r _
        apply test_eq_false_of_not
        intro ⟨hnn, heq⟩
        simp [Expr.eval] at hnn heq
        subst heq
        apply h
        simp [hnn]
    | abs _ | add _ _ | mul _ _ | call _ _ _ => intro r _; rfl
  | abs _ | add _ _ | mul _ _ | call _ _ _ => intro r _; rfl

private theorem test_notDistinct_comm (r : Row) (a b : Expr) :
    test (.notDistinct a b) r = test (.notDistinct b a) r := by
  rw [Bool.eq_iff_iff, test_notDistinct_iff, test_notDistinct_iff]
  exact ⟨Eq.symm, Eq.symm⟩

private theorem decideNotDistinct_lit_col_eq (seg : Segment) (c : Nat) (v : Cell) :
    decideNotDistinct seg (.lit v) (.col c) =
      match decideNotDistinct seg (.col c) (.lit v) with
      | .residual _ => .residual (.notDistinct (.lit v) (.col c))
      | d => d := by
  unfold decideNotDistinct; dsimp only
  cases seg.zone? c with
  | none => rfl
  | some zm =>
    cases hv : (v == .null) <;> simp only [hv, ↓reduceIte, Bool.false_eq_true]
    · cases zm.bounds with
      | none => rfl
      | some b =>
        rcases b with ⟨lo, hi⟩
        cases h1 : (cellLe lo v && cellLe v hi) <;> simp only [h1, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
        cases h2 : (!zm.hasNull && lo == v && hi == v) <;> simp only [h2, ↓reduceIte, Bool.false_eq_true]
    · cases hn : zm.hasNull <;> simp only [hn, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      cases zm.bounds <;> rfl

private theorem decideNotDistinct_col_lit_sound (seg : Segment) (hvalid : seg.Valid) (c : Nat) (v : Cell) :
    (decideNotDistinct seg (.col c) (.lit v)).Sound seg.rows (.notDistinct (.col c) (.lit v)) := by
  simp only [decideNotDistinct]
  cases hz : seg.zone? c with
  | none => simp only [hz]; intro r _; rfl
  | some zm =>
    have hzm := seg.zone?_valid hvalid hz
    by_cases hvnull : v = .null
    · simp only [hz, beq_iff_eq, hvnull, ↓reduceIte]
      cases hnulls : zm.hasNull with
      | false =>
        simp only [hnulls, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
        intro r hr
        have hrow := hzm r hr
        by_cases hnull : Row.atCol r c = .null
        · simp [hnull, hnulls] at hrow
        · simp [test, Pred.eval, Expr.eval, Truth.accept, hnull]
      | true =>
        simp only [hnulls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hb : zm.bounds with
        | none =>
          simp only [hb, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
          intro r hr
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [test, Pred.eval, Expr.eval, Truth.accept, hnull]
          · simp [hnull, hb] at hrow
        | some _ =>
          simp only [hb, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          intro r _; rfl
    · simp only [hz, beq_iff_eq, hvnull, ↓reduceIte]
      cases hb : zm.bounds with
      | none =>
        simp only [hb, SegmentDecision.Sound]
        intro r hr
        have hrow := hzm r hr
        have hnull : Row.atCol r c = .null := by
          by_contra hnn; simp [hnn, hb] at hrow
        simp [test, Pred.eval, Expr.eval, Truth.accept, hnull, Ne.symm hvnull]
      | some bnd =>
        rcases bnd with ⟨lo, hi⟩
        cases hin : (cellLe lo v && cellLe v hi) with
        | false =>
          simp only [hb, hin, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
          intro r hr
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [test, Pred.eval, Expr.eval, Truth.accept, hnull, Ne.symm hvnull]
          · simp only [hnull, ↓reduceIte, hb] at hrow
            rcases hrow with ⟨b', hb', hlo, hhi⟩
            injection hb' with hbeq; subst hbeq
            have hne : Row.atCol r c ≠ v := by
              intro heq; rw [heq] at hlo hhi; simp [hlo, hhi] at hin
            simp [test, Pred.eval, Expr.eval, Truth.accept, hne]
        | true =>
          simp only [hb, hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hacc : (!zm.hasNull && lo == v && hi == v) = true
          · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_notDistinct_iff]
            have ⟨⟨hnn, hlo_eq⟩, hhi_eq⟩ : (zm.hasNull = false ∧ lo = v) ∧ hi = v := by
              simpa [Bool.and_eq_true] using hacc
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [hnull, hnn] at hrow
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo, hhi⟩
              injection hb' with hbeq; subst hbeq
              subst hlo_eq; subst hhi_eq
              exact (cellLe_antisymm hlo hhi).symm
          · simp only [hacc, ↓reduceIte]
            intro r _; rfl

theorem decideNotDistinct_sound (seg : Segment) (hvalid : seg.Valid) (a b : Expr) :
    (decideNotDistinct seg a b).Sound seg.rows (.notDistinct a b) := by
  cases a with
  | col c =>
    cases b with
    | lit v => exact decideNotDistinct_col_lit_sound seg hvalid c v
    | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ => intro r _; rfl
  | lit v =>
    cases b with
    | col c =>
      have h := decideNotDistinct_col_lit_sound seg hvalid c v
      rw [decideNotDistinct_lit_col_eq]
      cases hd : decideNotDistinct seg (.col c) (.lit v) with
      | skip => rw [hd] at h; intro r hr; rw [test_notDistinct_comm]; exact h r hr
      | acceptAll => rw [hd] at h; intro r hr; rw [test_notDistinct_comm]; exact h r hr
      | residual _ => intro r _; rfl
    | lit v2 =>
      simp only [decideNotDistinct]
      by_cases h : v = v2
      · simp only [beq_iff_eq, h, ↓reduceIte, SegmentDecision.Sound]
        intro r _; rw [test_notDistinct_iff]
      · simp only [beq_iff_eq, h, ↓reduceIte, SegmentDecision.Sound]
        intro r _; simp [test, Pred.eval, Expr.eval, Truth.accept, h]
    | abs _ | add _ _ | mul _ _ | call _ _ _ => intro r _; rfl
  | abs _ | add _ _ | mul _ _ | call _ _ _ => intro r _; rfl

private theorem decideNeg_eq_col_lit_acceptAll {seg : Segment} (hvalid : seg.Valid)
    {c : Nat} {v : Cell} {zm : ColZoneMap} {lo hi : Cell}
    (hvnull : v ≠ .null) (hz : seg.zone? c = some zm) (hb : zm.bounds = some (lo, hi))
    (hnn : zm.hasNull = false) (hin : (cellLe lo v && cellLe v hi) = false) :
    ∀ r ∈ seg.rows, test (.neg (.eq (.col c) (.lit v))) r = true := by
  have hzm := seg.zone?_valid hvalid hz
  intro r hr
  apply test_neg_of_eval_false
  have hrow := hzm r hr
  by_cases hnull : Row.atCol r c = .null
  · simp [hnull, hnn] at hrow
  · simp only [hnull, ↓reduceIte, hb] at hrow
    rcases hrow with ⟨b', hb', hlo, hhi⟩
    injection hb' with hbeq; subst hbeq
    have hne : Row.atCol r c ≠ v := by
      intro heq; rw [heq] at hlo hhi; simp [hlo, hhi] at hin
    exact eval_eq_eq_some_false_of_ne hnull hvnull hne

theorem decideNeg_sound (seg : Segment) (hvalid : seg.Valid) (p : Pred) (inner : SegmentDecision)
    (hinner : inner.Sound seg.rows p) :
    (decideNeg seg p inner).Sound seg.rows (.neg p) := by
  cases inner with
  | acceptAll =>
    simp only [decideNeg, SegmentDecision.Sound]
    intro r hr
    exact test_neg_of_test_true (hinner r hr)
  | skip | residual _ =>
    cases p with
    | isNull e =>
      cases e with
      | col c =>
        simp only [decideNeg]
        cases hz : seg.zone? c with
        | none => simp only [hz]; intro r _; rfl
        | some zm =>
          have hzm := seg.zone?_valid hvalid hz
          cases hnulls : zm.hasNull with
          | false =>
            simp only [hz, hnulls, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [hnull, hnulls] at hrow
            · simp [test, Pred.eval, Expr.eval, Truth.accept, Truth.neg, hnull]
          | true =>
            simp only [hz, hnulls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hb : zm.bounds with
            | none =>
              simp only [hb, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              have hrow := hzm r hr
              by_cases hnull : Row.atCol r c = .null
              · simp [test, Pred.eval, Expr.eval, Truth.accept, Truth.neg, hnull]
              · simp [hnull, hb] at hrow
            | some _ =>
              simp only [hb, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              intro r _; rfl
      | lit _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp only [decideNeg]; intro r _; rfl
    | notDistinct a b =>
      simp only [decideNeg]
      have hnd := decideNotDistinct_sound seg hvalid a b
      cases hd : decideNotDistinct seg a b with
      | skip =>
        rw [hd] at hnd
        simp only [hd, SegmentDecision.Sound]
        intro r hr
        apply test_neg_of_eval_false
        rw [eval_notDistinct_eq_some_false_iff]
        intro heq
        have ht : test (.notDistinct a b) r = true := (test_notDistinct_iff r a b).2 heq
        have hf := hnd r hr
        rw [ht] at hf; cases hf
      | acceptAll =>
        rw [hd] at hnd
        simp only [hd, SegmentDecision.Sound]
        intro r hr
        exact test_neg_of_test_true (hnd r hr)
      | residual _ => simp only [hd]; intro r _; rfl
    | gt a b =>
      cases a with
      | col c =>
        cases b with
        | lit v =>
          simp only [decideNeg]
          cases hz : seg.zone? c with
          | none => simp only [hz]; intro r _; rfl
          | some zm =>
            have hzm := seg.zone?_valid hvalid hz
            cases hb : zm.bounds with
            | none => simp only [hz, hb]; intro r _; rfl
            | some bnd =>
              rcases bnd with ⟨lo, hi⟩
              by_cases hacc : (!zm.hasNull && cellLe hi v) = true
              · simp only [hz, hb, hacc, ↓reduceIte, SegmentDecision.Sound]
                have ⟨hnn, hle_hi⟩ : zm.hasNull = false ∧ cellLe hi v = true := by
                  simpa [Bool.and_eq_true] using hacc
                intro r hr
                apply test_neg_of_eval_false
                have hrow := hzm r hr
                by_cases hnull : Row.atCol r c = .null
                · simp [hnull, hnn] at hrow
                · simp only [hnull, ↓reduceIte, hb] at hrow
                  rcases hrow with ⟨b', hb', _, hrow_hi⟩
                  injection hb' with hbeq; subst hbeq
                  exact eval_gt_eq_some_false_of_cellLe (cellLe_trans hrow_hi hle_hi)
              · simp only [hz, hb, hacc, ↓reduceIte]; intro r _; rfl
        | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp only [decideNeg]; intro r _; rfl
      | lit v =>
        cases b with
        | col c =>
          simp only [decideNeg]
          cases hz : seg.zone? c with
          | none => simp only [hz]; intro r _; rfl
          | some zm =>
            have hzm := seg.zone?_valid hvalid hz
            cases hb : zm.bounds with
            | none => simp only [hz, hb]; intro r _; rfl
            | some bnd =>
              rcases bnd with ⟨lo, hi⟩
              by_cases hacc : (!zm.hasNull && cellLe v lo) = true
              · simp only [hz, hb, hacc, ↓reduceIte, SegmentDecision.Sound]
                have ⟨hnn, hle_lo⟩ : zm.hasNull = false ∧ cellLe v lo = true := by
                  simpa [Bool.and_eq_true] using hacc
                intro r hr
                apply test_neg_of_eval_false
                have hrow := hzm r hr
                by_cases hnull : Row.atCol r c = .null
                · simp [hnull, hnn] at hrow
                · simp only [hnull, ↓reduceIte, hb] at hrow
                  rcases hrow with ⟨b', hb', hlo_row, _⟩
                  injection hb' with hbeq; subst hbeq
                  exact eval_gt_eq_some_false_of_cellLe (cellLe_trans hle_lo hlo_row)
              · simp only [hz, hb, hacc, ↓reduceIte]; intro r _; rfl
        | lit _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp only [decideNeg]; intro r _; rfl
      | abs _ | add _ _ | mul _ _ | call _ _ _ => simp only [decideNeg]; intro r _; rfl
    | eq a b =>
      cases a with
      | col c =>
        cases b with
        | lit v =>
          simp only [decideNeg]
          by_cases hvnull : v = .null
          · simp only [beq_iff_eq, hvnull, ↓reduceIte]; intro r _; rfl
          · simp only [beq_iff_eq, hvnull, ↓reduceIte]
            cases hz : seg.zone? c with
            | none => simp only [hz]; intro r _; rfl
            | some zm =>
              cases hb : zm.bounds with
              | none => simp only [hz, hb]; intro r _; rfl
              | some bnd =>
                rcases bnd with ⟨lo, hi⟩
                by_cases hacc : (!zm.hasNull && !(cellLe lo v && cellLe v hi)) = true
                · simp only [hz, hb, hacc, ↓reduceIte, SegmentDecision.Sound]
                  have hpair := Eq.mp (Bool.and_eq_true _ _) hacc
                  have hnn : zm.hasNull = false := Eq.mp (Bool.not_eq_true' _) hpair.1
                  have hin : (cellLe lo v && cellLe v hi) = false := Eq.mp (Bool.not_eq_true' _) hpair.2
                  exact decideNeg_eq_col_lit_acceptAll hvalid hvnull hz hb hnn hin
                · simp only [hz, hb, hacc, ↓reduceIte]; intro r _; rfl
        | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp only [decideNeg]; intro r _; rfl
      | lit v =>
        cases b with
        | col c =>
          simp only [decideNeg]
          by_cases hvnull : v = .null
          · simp only [beq_iff_eq, hvnull, ↓reduceIte]; intro r _; rfl
          · simp only [beq_iff_eq, hvnull, ↓reduceIte]
            cases hz : seg.zone? c with
            | none => simp only [hz]; intro r _; rfl
            | some zm =>
              cases hb : zm.bounds with
              | none => simp only [hz, hb]; intro r _; rfl
              | some bnd =>
                rcases bnd with ⟨lo, hi⟩
                by_cases hacc : (!zm.hasNull && !(cellLe lo v && cellLe v hi)) = true
                · simp only [hz, hb, hacc, ↓reduceIte, SegmentDecision.Sound]
                  have hpair := Eq.mp (Bool.and_eq_true _ _) hacc
                  have hnn : zm.hasNull = false := Eq.mp (Bool.not_eq_true' _) hpair.1
                  have hin : (cellLe lo v && cellLe v hi) = false := Eq.mp (Bool.not_eq_true' _) hpair.2
                  have h := decideNeg_eq_col_lit_acceptAll hvalid hvnull hz hb hnn hin
                  intro r hr
                  have hev := h r hr
                  simp only [test, Pred.eval, Cell.sqlEq, Expr.eval, Truth.accept, Truth.neg] at hev ⊢
                  by_cases hnull : Row.atCol r c = .null
                  · simp [hnull] at hev
                  · simp only [hnull, hvnull, or_self, ↓reduceIte] at hev ⊢
                    by_cases heq : Row.atCol r c = v
                    · simp [heq] at hev
                    · simp [heq, Ne.symm heq]
                · simp only [hz, hb, hacc, ↓reduceIte]; intro r _; rfl
        | lit _ | abs _ | add _ _ | mul _ _ | call _ _ _ => simp only [decideNeg]; intro r _; rfl
      | abs _ | add _ _ | mul _ _ | call _ _ _ => simp only [decideNeg]; intro r _; rfl
    | const _ | unknown | and _ _ | or _ _ | neg _ => simp only [decideNeg]; intro r _; rfl

theorem decideSegment_sound (seg : Segment) (hvalid : seg.Valid) (p : Pred) :
    (decideSegment seg p).Sound seg.rows p := by
  induction p with
  | const b =>
    cases b <;> intro r _ <;> rfl
  | unknown =>
    intro r _; rfl
  | isNull e =>
    cases e with
    | col c =>
      simp only [decideSegment]
      cases hz : seg.zone? c with
      | none => simp only [hz]; intro r _; rfl
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        cases hnulls : zm.hasNull with
        | false =>
          simp only [hz, hnulls, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
          intro r hr
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [hnull, hnulls] at hrow
          · simp [test, Pred.eval, Expr.eval, Truth.accept, hnull]
        | true =>
          simp only [hz, hnulls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hb : zm.bounds with
          | none =>
            simp only [hb, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [test, Pred.eval, Expr.eval, Truth.accept, hnull]
            · simp [hnull, hb] at hrow
          | some _ =>
            simp only [hb, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
    | lit _ | abs _ | add _ _ | mul _ _ | call _ _ _ => intro r _; rfl
  | notDistinct a b => exact decideNotDistinct_sound seg hvalid a b
  | gt a b => exact decideGt_sound seg hvalid a b
  | eq a b => exact decideEq_sound seg hvalid a b
  | and a b iha ihb =>
    unfold decideSegment
    cases ha : decideSegment seg a <;> cases hb : decideSegment seg b <;>
      rw [ha] at iha <;> rw [hb] at ihb
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
  | or a b iha ihb =>
    unfold decideSegment
    cases ha : decideSegment seg a <;> cases hb : decideSegment seg b <;>
      rw [ha] at iha <;> rw [hb] at ihb
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [ihb r hr]
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [ihb r hr]
    · intro r hr; rw [test_or, test_or]; simp [iha r hr, ihb r hr]
  | neg p ih =>
    exact decideNeg_sound seg hvalid p (decideSegment seg p) ih

end SummonDB.Storage
