import SummonDB.Optimizer
import SummonDB.Stream.EventTime
import SummonDB.Verification.Coverage

/-!
# `stream.window-tvf-pane-share` — pane-share contract test

-- GAP: no production rule carries the id `stream.window-tvf-pane-share`. The
-- certified `DAG.Rule` / `Expansion` registry (`standardRegistry.rules`,
-- `streamFamily`) contains no node or pass that rewrites overlapping hopping
-- windows into Flink `TABLE(HOP(...))` pane-shared aggregation, and there is no
-- production declaration `hopWindow_eq_paneSum`. The closest real production
-- primitive is the per-pane `Hop` accumulator in `SummonDB.Stream.EventTime`:
-- `Hop.accumulate` charges each row to exactly one disjoint pane and
-- `Hop.output` emits the two overlapping window counts, with `Hop.output_eq`
-- proved in production. This file is an executable contract test on that
-- primitive (no `Evidence` entry, since the catalog topic has no registered
-- production rule).
-/

namespace SummonDB.Tests.Coverage.StreamWindowTvfPaneShare
open SummonDB.Stream.EventTime

/-! ## 1. Side-condition free analysis of the pane predicates -/

/-- Any row accepted by `pane lo hi` lies in the half-open interval `(lo, hi]`. -/
private theorem pane_cases {lo hi : ℚ} {r : Row} (h : test (pane lo hi) r = true) :
    ∃ q : ℚ, (Expr.col 0).eval r = .num q ∧ lo < q ∧ q ≤ hi := by
  simp only [pane, test_and, Bool.and_eq_true] at h
  change Truth.accept (((Expr.col 0).eval r).sqlGt (.num lo)) = true ∧
    Truth.accept (Truth.neg (((Expr.col 0).eval r).sqlGt (.num hi))) = true at h
  cases hc : (Expr.col 0).eval r with
  | scalar a =>
    cases a with
    | num q =>
      rw [hc] at h
      simp [Cell.sqlGt, Cell.compare?, Cell.num, Truth.accept, Truth.neg] at h
      have hlo : lo < q := by
        split_ifs at h <;> simp_all
        · exact lt_of_le_of_ne (by assumption) (Ne.symm (by assumption))
        · exact lt_of_le_of_ne (by assumption) (Ne.symm (by assumption))
      have hhi : q ≤ hi := by
        split_ifs at h <;> simp_all
        exact le_of_lt (by assumption)
      exact ⟨q, rfl, hlo, hhi⟩
    | null | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
      rw [hc] at h
      simp [Cell.sqlGt, Cell.compare?, Cell.num, Truth.accept] at h
  | array _ | record _ | map _ =>
    rw [hc] at h
    simp [Cell.sqlGt, Cell.compare?, Cell.num, Truth.accept] at h

/-- The first two panes of a hopping window are disjoint: no row is charged
to both panes. This is what makes one shared pane state per row sufficient. -/
theorem panes_disjoint (w : Hop) (r : Row)
    (h₁ : test (pane w.start (w.start + w.step)) r = true)
    (h₂ : test (pane (w.start + w.step) (w.start + w.step + w.step)) r = true) :
    False := by
  rcases pane_cases h₁ with ⟨q₁, hq₁, _, hle₁⟩
  rcases pane_cases h₂ with ⟨q₂, hq₂, hlt₂, _⟩
  rw [hq₁] at hq₂
  have hq : q₁ = q₂ := by
    injection hq₂ with ha
    injection ha
  subst hq
  exact not_lt_of_ge hle₁ hlt₂

/-- A row matched by the middle pane is matched by the first overlapping
window's filter `w.first ∨ w.middle`. -/
theorem pane_exhaust (w : Hop) (r : Row)
    (h : test (pane (w.start + w.step) (w.start + w.step + w.step)) r = true) :
    test (.or w.first w.middle) r = true := by
  have hm : w.middle.eval r = some true := by
    have : test w.middle r = true := h
    simp only [test, Truth.accept] at this
    cases he : w.middle.eval r with
    | none => simp [he] at this
    | some b => cases b <;> simp [he] at this; rfl
  simp only [test, Pred.eval, Truth.accept, Truth.or, hm]
  cases hf : w.first.eval r with
  | none => rfl
  | some b => cases b <;> rfl

/-! ## 2. The pane-share contract -/

/-- **Pane-share contract.** The shared-pane state update `Hop.accumulate` and
`Hop.output` reproduce the two overlapping hopping-window `COUNT`s exactly: one
disjoint pane state per row is enough for the overlapping window outputs. -/
theorem hopWindow_eq_paneSum (w : Hop) (rows : Table) :
    w.output rows = w.spec.run rows :=
  w.output_eq rows

private theorem accumulate_middle_count_aux (w : Hop) (t : Table) (p : Hop.Panes) :
    (t.foldl w.accumulate p).middle =
      p.middle + (t.filter (test w.middle)).length := by
  induction t generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases hm : test w.middle x <;>
      (simp [Hop.accumulate, hm, List.filter_cons]; try omega)

/-- `Hop.accumulate` charges a row to the middle pane when it matches, so the
middle pane count is the exact row count of the middle predicate. -/
theorem accumulate_middle_count (w : Hop) (t : Table) :
    (t.foldl w.accumulate {}).middle =
      (t.filter (test (pane (w.start + w.step) (w.start + w.step + w.step)))).length := by
  have hunfold : w.middle = pane (w.start + w.step) (w.start + w.step + w.step) := rfl
  rw [← hunfold, accumulate_middle_count_aux]
  simp

/-! ## 3. Executable end-to-end fixtures: pane accumulator vs. overlapping windows -/

/-- A 10s-step, 30s-wide hopping window: panes `(0,10]`, `(10,20]`, `(20,30]`. -/
private def hop : Hop := ⟨0, 10⟩

/-- The two overlapping windows `(0,20]` and `(10,30]`. -/
private def spec : Grouping := Hop.spec hop

/-- Clock cells including boundary equalities, NULL and an out-of-range value. -/
private def ticks : Table :=
  [[.num 5], [.num 10], [.num 15], [.num 20], [.num 25], [.num 35], [.null], [.num 15]]

/-- Independent expected table: window `(0,20]` covers ticks 5,10,15,20,15 (5);
window `(10,30]` covers 15,20,25,15 (4). `35` and `NULL` are in no window. -/
private def expected : Table := [[.num 5, .num 4]]

/-- An independent overlapping-window computation, written directly from the
two window predicates (no pane accumulator involved). -/
private def overlapCounts (w : Hop) (t : Table) : Table :=
  [[.num ((t.filter (test (pane w.start (w.start + w.step + w.step)))).length),
    .num ((t.filter (test (pane (w.start + w.step)
      (w.start + w.step + w.step + w.step)))).length)]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    hop.output ticks = expected ∧
    hop.spec.run ticks = expected ∧
    overlapCounts hop ticks = expected ∧
    -- empty input still emits one aggregate row with zero counts
    hop.output [] = [[.num 0, .num 0]] ∧
    -- NULL and out-of-range rows are charged to no pane
    hop.output [[.null], [.num 35], [.num 0]] = [[.num 0, .num 0]] ∧
    -- the pane predicates are disjoint at every boundary
    (ticks.all fun r =>
      !(test hop.first r && test hop.middle r) &&
      !(test hop.middle r && test hop.last r)) = true ∧
    -- positive boundary: a row strictly inside the first pane is not a near miss
    test hop.first [.num 5] = true ∧
    -- upper boundary is included in the first pane `(0, 10]` and excluded from the second
    test hop.first [.num 10] = true ∧
    test hop.middle [.num 10] = false ∧
    test hop.middle [.num 15] = true := by
  refine ⟨by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide⟩

/-- The portable pane-share contract applied to the fixture table. -/
theorem fixture_eq_paneSum :
    hop.output ticks = hop.spec.run ticks :=
  hop.output_eq ticks

/-! ## 4. Guards: valid near misses and non-degenerate overlap -/

-- A hopping window with 3× overlap: every row is inside one pane, yet counted by
-- more than one window, so naïvely duplicating states per window is not needed.
private def hopWide : Hop := ⟨0, 10⟩

private def wideTicks : Table :=
  [[.num 15], [.num 15], [.num 15], [.num 25]]

-- `(0,20]` sees the three 15s; `(10,30]` sees three 15s and the 25 → 4.
#guard hopWide.output wideTicks == [[.num 3, .num 4]]
#guard hopWide.spec.run wideTicks == [[.num 3, .num 4]]
#guard overlapCounts hopWide wideTicks == [[.num 3, .num 4]]

-- Equal counts on both windows must not hide a pane misattribution.
#guard hop.output ticks == [[.num 5, .num 4]]
#guard hop.spec.run ticks == [[.num 5, .num 4]]

-- Duplicate rows are counted per row, not per distinct value.
#guard hop.output [[.num 15], [.num 15]] == [[.num 2, .num 2]]

-- Near misses: NULL, below the first pane, and past the last pane.
#guard hop.output [[.null]] == [[.num 0, .num 0]]
#guard hop.output [[.num 0]] == [[.num 0, .num 0]]
#guard hop.output [[.num 40]] == [[.num 0, .num 0]]
#guard hop.output [[.num 10], [.num 20]] == [[.num 2, .num 1]]

-- One pane per row: the middle pane holds exactly the rows it matches.
#guard (ticks.foldl hop.accumulate {}).middle ==
  (ticks.filter (test (pane (hop.start + hop.step) (hop.start + hop.step + hop.step)))).length

end SummonDB.Tests.Coverage.StreamWindowTvfPaneShare
