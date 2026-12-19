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

/-- Certified min/max decision for `Pred.eq a b` on `seg`. -/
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
  | _, _ => .residual (.eq a b)

/-- Certified segment-level decision with exact residual simplification for
general `Pred`, built around `decideGt`, `decideEq`, NULL metadata, and
boolean connectives under SQL three-valued logic. -/
def decideSegment (seg : Segment) : Pred → SegmentDecision
  | .const true => .acceptAll
  | .const false => .skip
  | .unknown => .skip
  | .gt a b => decideGt seg a b
  | .eq a b => decideEq seg a b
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
  | .neg p =>
    match decideSegment seg p with
    | .acceptAll => .skip
    | _ => .residual (.neg p)
  | p => .residual p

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
          intro r hr
          rw [test_gt]
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [Expr.eval, hnull]
          · simp [hnull, hb] at hrow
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
            intro r hr
            rw [test_gt]
            have hrow2 := hzm2 r hr
            by_cases hnull2 : Row.atCol r c2 = .null
            · simp [Expr.eval, hnull2]
            · simp [hnull2, hb2] at hrow2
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
            rw [test_gt]
            have hrow1 := hzm1 r hr
            by_cases hnull1 : Row.atCol r c = .null
            · simp [Expr.eval, hnull1]
            · simp [hnull1, hb1] at hrow1
          | some _ =>
            simp only [hz1, hz2, hb1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
        | some zm2 =>
          have hzm2 := seg.zone?_valid hvalid hz2
          cases hb1 : zm1.bounds with
          | none =>
            simp only [hz1, hz2, hb1, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow1 := hzm1 r hr
            by_cases hnull1 : Row.atCol r c = .null
            · simp [Expr.eval, hnull1]
            · simp [hnull1, hb1] at hrow1
          | some bnd1 =>
            rcases bnd1 with ⟨lo1, hi1⟩
            cases hb2 : zm2.bounds with
            | none =>
              simp only [hz1, hz2, hb1, hb2, SegmentDecision.Sound]
              intro r hr
              rw [test_gt]
              have hrow2 := hzm2 r hr
              by_cases hnull2 : Row.atCol r c2 = .null
              · simp [Expr.eval, hnull2]
              · simp [hnull2, hb2] at hrow2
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
    | abs _ | add _ _ | mul _ _ =>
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
          intro r hr
          rw [test_gt]
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [Expr.eval, hnull]
          · simp [hnull, hb] at hrow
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
    | abs _ | add _ _ | mul _ _ =>
      intro r _; rfl
  | abs _ | add _ _ | mul _ _ =>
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

theorem decideEq_sound (seg : Segment) (hvalid : seg.Valid) (a b : Expr) :
    (decideEq seg a b).Sound seg.rows (.eq a b) := by
  cases a with
  | col c =>
    cases b with
    | lit v =>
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
    | col _ | abs _ | add _ _ | mul _ _ => intro r _; rfl
  | lit v =>
    cases b with
    | col c =>
      simp only [decideEq]
      by_cases hvnull : v = .null
      · simp only [beq_iff_eq, hvnull, ↓reduceIte, SegmentDecision.Sound]
        intro r _
        apply test_eq_false_of_not
        intro ⟨hnn, _⟩
        exact hnn rfl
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
            intro ⟨hnn, heq⟩
            have hrow := hzm r hr
            simp [Expr.eval] at hnn heq
            by_cases hnull : Row.atCol r c = .null
            · exact hnn (heq.trans hnull)
            · simp [hnull, hb] at hrow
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
              have hcnn : Row.atCol r c ≠ .null := by rw [← heq]; exact hnn
              simp only [hcnn, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo, hhi⟩
              injection hb' with hbeq; subst hbeq
              rw [← heq] at hlo hhi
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
                  exact ⟨hvnull, cellLe_antisymm hlo hhi⟩
              · simp only [hacc, ↓reduceIte]
                intro r _; rfl
    | lit _ | abs _ | add _ _ | mul _ _ => intro r _; rfl
  | abs _ | add _ _ | mul _ _ => intro r _; rfl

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
    | lit _ | abs _ | add _ _ | mul _ _ => intro r _; rfl
  | notDistinct _ _ => intro r _; rfl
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
    unfold decideSegment
    cases hp : decideSegment seg p with
    | acceptAll =>
      rw [hp] at ih
      intro r hr
      exact test_neg_of_test_true (ih r hr)
    | skip => intro r _; rfl
    | residual _ => intro r _; rfl

end SummonDB.Storage
