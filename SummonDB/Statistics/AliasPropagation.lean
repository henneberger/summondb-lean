import SummonDB.Statistics.Profile

namespace SummonDB.Statistics

/-!
# Column Summary, Mass Conservation, and Propagation Through Projections and Selective Predicates

Carries measured NULL mass, non-NULL mass, distinct counts (NDV), and numeric bounds through
projected aliases (`.col`, `.lit`, computed fallback) and selective predicates (`IS NULL`,
`IS NOT NULL`, equality, numeric ranges, and general fallback), with exact mass conservation
theorems and explicit fallbacks for unknown or empty samples.
-/

structure ColumnSummary where
  rowCount : Nat
  nullCount : Nat
  nonNullCount : Nat
  ndv : Nat
  lower : Option ℚ := none
  upper : Option ℚ := none
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Exact mass conservation and distinct-count validity invariant. -/
def ColumnSummary.MassConserved (s : ColumnSummary) : Prop :=
  s.nullCount + s.nonNullCount = s.rowCount ∧
  s.ndv ≤ s.nonNullCount ∧
  (s.nonNullCount = 0 ↔ s.ndv = 0)

def ColumnSummary.empty (epoch : Nat := 0) : ColumnSummary :=
  { rowCount := 0
    nullCount := 0
    nonNullCount := 0
    ndv := 0
    lower := none
    upper := none
    provenance := { method := .exact, epoch := epoch, stale := false } }

def ColumnSummary.allNull (rowCount : Nat) (epoch : Nat := 0) : ColumnSummary :=
  { rowCount := rowCount
    nullCount := rowCount
    nonNullCount := 0
    ndv := 0
    lower := none
    upper := none
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Explicit fallback summary for unknown columns, computed expressions, or empty/missing samples. -/
def ColumnSummary.unknownFallback (rowCount : Nat) : ColumnSummary :=
  { rowCount := rowCount
    nullCount := 0
    nonNullCount := rowCount
    ndv := rowCount
    lower := none
    upper := none
    provenance := { method := .synthetic, epoch := 0, stale := true } }

def ColumnSummary.ofDistribution (d : ColumnDistribution) : ColumnSummary :=
  { rowCount := d.rowCount
    nullCount := d.nullCount
    nonNullCount := d.nonNullCount
    ndv := d.ndv
    lower := d.lowerNum
    upper := d.upperNum
    provenance := d.provenance }

def ColumnSummary.ofTable (t : Table) (col : Nat) (epoch : Nat := 0) : ColumnSummary :=
  { rowCount := t.length
    nullCount := Statistics.nullCount t col
    nonNullCount := Statistics.nonNullCount t col
    ndv := nonNullNDV t col
    lower := lowerNum? t col
    upper := upperNum? t col
    provenance := { method := .exact, epoch := epoch, stale := false } }

def ColumnSummary.toColumnStats (s : ColumnSummary) : ColumnStats :=
  { distinct := some s.ndv, lower := s.lower, upper := s.upper }

theorem ColumnSummary.empty_massConserved (epoch : Nat) :
    (ColumnSummary.empty epoch).MassConserved := by
  simp [ColumnSummary.empty, ColumnSummary.MassConserved]

theorem ColumnSummary.allNull_massConserved (n epoch : Nat) :
    (ColumnSummary.allNull n epoch).MassConserved := by
  simp [ColumnSummary.allNull, ColumnSummary.MassConserved]

theorem ColumnSummary.unknownFallback_massConserved (n : Nat) :
    (ColumnSummary.unknownFallback n).MassConserved := by
  simp [ColumnSummary.unknownFallback, ColumnSummary.MassConserved]

theorem ColumnSummary.ofTable_massConserved (t : Table) (col epoch : Nat) :
    (ColumnSummary.ofTable t col epoch).MassConserved := by
  refine ⟨nullCount_add_nonNullCount t col, nonNullNDV_le_nonNullCount t col, ?_⟩
  exact (nonNullNDV_eq_zero_iff t col).symm

theorem ColumnSummary.ofTable_eq_ofDistribution (t : Table) (col numBuckets mcvLimit epoch : Nat) :
    ColumnSummary.ofDistribution (collectColumnDistribution t col numBuckets mcvLimit epoch) =
      ColumnSummary.ofTable t col epoch := rfl

/-- Scale a column summary to a new row count `outRows` while preserving exact mass conservation
and distinct-count bounds. Used for non-target columns under a selective predicate. -/
def ColumnSummary.scaleTo (s : ColumnSummary) (outRows : Nat) : ColumnSummary :=
  if outRows = 0 then
    { rowCount := 0, nullCount := 0, nonNullCount := 0, ndv := 0
      lower := none, upper := none
      provenance := { s.provenance with method := .synthetic } }
  else if s.rowCount = 0 then
    ColumnSummary.unknownFallback outRows
  else
    let scaledNull := min outRows ((s.nullCount * outRows) / s.rowCount)
    let scaledNonNull := outRows - scaledNull
    let scaledNdv :=
      if scaledNonNull = 0 then 0
      else max 1 (min s.ndv scaledNonNull)
    { rowCount := outRows
      nullCount := scaledNull
      nonNullCount := scaledNonNull
      ndv := scaledNdv
      lower := if scaledNonNull = 0 then none else s.lower
      upper := if scaledNonNull = 0 then none else s.upper
      provenance := { s.provenance with method := .synthetic } }

theorem ColumnSummary.scaleTo_rowCount (s : ColumnSummary) (outRows : Nat) :
    (s.scaleTo outRows).rowCount = outRows := by
  unfold ColumnSummary.scaleTo
  by_cases h0 : outRows = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hr : s.rowCount = 0
    · simp [hr, ColumnSummary.unknownFallback]
    · simp [hr]

theorem ColumnSummary.scaleTo_massConserved (s : ColumnSummary) (outRows : Nat) :
    (s.scaleTo outRows).MassConserved := by
  unfold ColumnSummary.scaleTo ColumnSummary.MassConserved
  by_cases h0 : outRows = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hr : s.rowCount = 0
    · simp only [hr, ↓reduceIte]
      exact ColumnSummary.unknownFallback_massConserved outRows
    · simp only [hr, ↓reduceIte]
      set sn := min outRows (s.nullCount * outRows / s.rowCount)
      have hsn : sn ≤ outRows := Nat.min_le_left _ _
      by_cases hnn : outRows - sn = 0
      · simp only [hnn, ↓reduceIte]
        have heq : sn = outRows := by omega
        refine ⟨?_, Nat.zero_le _, by simp⟩
        omega
      · simp only [hnn, ↓reduceIte]
        have hpos : 1 ≤ outRows - sn := Nat.pos_of_ne_zero hnn
        have hle : max 1 (min s.ndv (outRows - sn)) ≤ outRows - sn :=
          Nat.max_le.mpr ⟨hpos, Nat.min_le_right _ _⟩
        have hge : 1 ≤ max 1 (min s.ndv (outRows - sn)) := Nat.le_max_left _ _
        refine ⟨by omega, hle, ?_⟩
        constructor
        · intro hc; exact hc.elim
        · intro hc; exact absurd hc (Nat.ne_of_gt hge)

/-!
## Table Summary and Projected Alias Propagation
-/

structure TableSummary where
  rowCount : Nat
  columns : List ColumnSummary
  deriving Repr, DecidableEq

def TableSummary.col (ts : TableSummary) (i : Nat) : ColumnSummary :=
  ts.columns[i]?.getD (ColumnSummary.unknownFallback ts.rowCount)

def TableSummary.MassConserved (ts : TableSummary) : Prop :=
  ∀ c ∈ ts.columns, c.rowCount = ts.rowCount ∧ c.MassConserved

def TableSummary.ofTable (t : Table) (width : Nat) (epoch : Nat := 0) : TableSummary :=
  { rowCount := t.length
    columns := (List.range width).map fun i => ColumnSummary.ofTable t i epoch }

theorem TableSummary.ofTable_massConserved (t : Table) (width epoch : Nat) :
    (TableSummary.ofTable t width epoch).MassConserved := by
  intro c hc
  unfold TableSummary.ofTable at hc
  rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  exact ⟨rfl, ColumnSummary.ofTable_massConserved t i epoch⟩

theorem TableSummary.col_massConserved {ts : TableSummary} (h : ts.MassConserved) (i : Nat) :
    (ts.col i).rowCount = ts.rowCount ∧ (ts.col i).MassConserved := by
  unfold TableSummary.col
  cases hget : ts.columns[i]? with
  | none =>
    simp only [Option.getD_none]
    exact ⟨rfl, ColumnSummary.unknownFallback_massConserved ts.rowCount⟩
  | some c =>
    simp only [Option.getD_some]
    exact h c (List.mem_of_getElem? hget)

/-- Propagate a single projected expression through a `TableSummary`, preserving measured NULL
mass, distinct counts, and numeric bounds for column aliases and literals. -/
def TableSummary.projectExpr (ts : TableSummary) : Expr → ColumnSummary
  | .col i => ts.col i
  | .lit x =>
    if x == .null then
      ColumnSummary.allNull ts.rowCount
    else
      { rowCount := ts.rowCount
        nullCount := 0
        nonNullCount := ts.rowCount
        ndv := if ts.rowCount = 0 then 0 else 1
        lower := x.number?
        upper := x.number?
        provenance := { method := .exact, epoch := 0, stale := false } }
  | _ => ColumnSummary.unknownFallback ts.rowCount

def TableSummary.project (ts : TableSummary) (es : List Expr) : TableSummary :=
  { rowCount := ts.rowCount
    columns := es.map ts.projectExpr }

theorem TableSummary.projectExpr_massConserved {ts : TableSummary} (h : ts.MassConserved)
    (e : Expr) :
    (ts.projectExpr e).rowCount = ts.rowCount ∧ (ts.projectExpr e).MassConserved := by
  cases e with
  | col i => exact ts.col_massConserved h i
  | lit x =>
    unfold TableSummary.projectExpr
    by_cases hx : (x == .null) = true
    · simp only [hx, ↓reduceIte]
      exact ⟨rfl, ColumnSummary.allNull_massConserved ts.rowCount 0⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      constructor
      · trivial
      · unfold ColumnSummary.MassConserved
        by_cases hr : ts.rowCount = 0
        · simp [hr]
        · simp only [hr, ↓reduceIte, Nat.zero_add, true_and]
          exact ⟨Nat.pos_of_ne_zero hr, by simp [hr]⟩
  | _ =>
    exact ⟨rfl, ColumnSummary.unknownFallback_massConserved ts.rowCount⟩

theorem TableSummary.project_massConserved {ts : TableSummary} (h : ts.MassConserved)
    (es : List Expr) : (ts.project es).MassConserved := by
  intro c hc
  unfold TableSummary.project at hc
  rcases List.mem_map.mp hc with ⟨e, _, rfl⟩
  exact ts.projectExpr_massConserved h e

/-- Semantic projection of a table by a list of expressions (matching `Node.project`). -/
def projectTable (es : List Expr) (t : Table) : Table :=
  t.map fun r => es.map (Expr.eval r)

private theorem columnCells_projectTable_col (t : Table) (es : List Expr) (outCol srcCol : Nat)
    (hget : es[outCol]? = some (.col srcCol)) :
    columnCells (projectTable es t) outCol = columnCells t srcCol := by
  unfold columnCells projectTable
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, ih]
    congr 1
    simp [Row.atCol, List.getElem?_map, hget, Expr.eval]

private theorem numericValues_projectTable_col (t : Table) (es : List Expr) (outCol srcCol : Nat)
    (hget : es[outCol]? = some (.col srcCol)) :
    numericValues (projectTable es t) outCol = numericValues t srcCol := by
  unfold numericValues numbers projectTable
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.filterMap_cons, ih]
    have heval : Expr.eval (es.map (Expr.eval r)) (.col outCol) = Expr.eval r (.col srcCol) := by
      simp [Expr.eval, Row.atCol, List.getElem?_map, hget]
    rw [heval]

/-- Exact propagation theorem: projecting column `srcCol` to alias `outCol` preserves
`rowCount`, `nullCount`, `nonNullCount`, `ndv`, `lower`, and `upper` identically. -/
theorem project_col_exact (t : Table) (es : List Expr) (outCol srcCol epoch : Nat)
    (hget : es[outCol]? = some (.col srcCol)) :
    ColumnSummary.ofTable (projectTable es t) outCol epoch =
      ColumnSummary.ofTable t srcCol epoch := by
  have hlen : (projectTable es t).length = t.length := List.length_map ..
  have hcells := columnCells_projectTable_col t es outCol srcCol hget
  have hnums := numericValues_projectTable_col t es outCol srcCol hget
  unfold ColumnSummary.ofTable nullCount nonNullCount nonNullNDV collectFreqs
    lowerNum? upperNum?
  simp only [nonNullCells, hlen, hcells, hnums]

private theorem columnCells_projectTable_lit (t : Table) (es : List Expr) (outCol : Nat) (x : Cell)
    (hget : es[outCol]? = some (.lit x)) :
    columnCells (projectTable es t) outCol = List.replicate t.length x := by
  unfold columnCells projectTable
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
    congr 1
    simp [Row.atCol, List.getElem?_map, hget, Expr.eval]

/-- Exact propagation theorem: projecting a literal `x` to alias `outCol` yields exact NULL mass
and distinct count (`0` if NULL or empty table, `1` otherwise). -/
theorem project_lit_exact (t : Table) (es : List Expr) (outCol : Nat) (x : Cell)
    (hget : es[outCol]? = some (.lit x)) :
    nullCount (projectTable es t) outCol = (if x == .null then t.length else 0) ∧
    nonNullCount (projectTable es t) outCol = (if x == .null then 0 else t.length) ∧
    nonNullNDV (projectTable es t) outCol = (if x == .null || t.length == 0 then 0 else 1) := by
  have hcells := columnCells_projectTable_lit t es outCol x hget
  by_cases hx : x = .null
  · subst hx
    have hnull : nullCount (projectTable es t) outCol = t.length := by
      unfold nullCount
      rw [hcells, List.count_replicate_self]
    have hnn : nonNullCount (projectTable es t) outCol = 0 := by
      have hsum := nullCount_add_nonNullCount (projectTable es t) outCol
      have hlen : (projectTable es t).length = t.length := List.length_map ..
      omega
    have hndv : nonNullNDV (projectTable es t) outCol = 0 :=
      (nonNullNDV_eq_zero_iff _ _).mpr hnn
    simp [hnull, hnn, hndv]
  · have hbeq : (x == .null) = false := by simp [hx]
    have hnull : nullCount (projectTable es t) outCol = 0 := by
      unfold nullCount
      rw [hcells, List.count_replicate]
      simp [hx]
    have hnn : nonNullCount (projectTable es t) outCol = t.length := by
      have hsum := nullCount_add_nonNullCount (projectTable es t) outCol
      have hlen : (projectTable es t).length = t.length := List.length_map ..
      omega
    have hndv : nonNullNDV (projectTable es t) outCol = if t.length = 0 then 0 else 1 := by
      rw [nonNullNDV_eq_dedup]
      unfold nonNullCells
      rw [hcells]
      have hfilt : (List.replicate t.length x).filter (· != .null) = List.replicate t.length x := by
        rw [List.filter_eq_self]
        intro c hc
        rw [List.mem_replicate.mp hc |>.2]
        simp [hx]
      rw [hfilt]
      have hdedup_rep : ∀ (n : Nat), (List.replicate (n + 1) x).dedup = [x] := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [List.replicate_succ, List.dedup_cons_of_mem (List.mem_replicate.mpr ⟨Nat.succ_ne_zero m, rfl⟩)]
          exact ih
      cases hlen : t.length with
      | zero => simp
      | succ n => simp [hdedup_rep n]
    simp [hbeq, hnull, hnn, hndv]

/-!
## Selective Predicate Propagation and Exact NULL/NDV Laws
-/

/-- Propagate a `TableSummary` through a selective predicate `p`, using optional exact
column distributions `dist?` when available. Preserves `MassConserved` unconditionally. -/
def TableSummary.afterFilter (ts : TableSummary)
    (dist? : Nat → Option ColumnDistribution := fun _ => none)
    (defaultSelBp : Nat := 5000) : Pred → TableSummary
  | .const true => ts
  | .const false | .unknown =>
    { rowCount := 0
      columns := ts.columns.map fun _ => ColumnSummary.empty }
  | .isNull (.col c) =>
    let outRows := (ts.col c).nullCount
    { rowCount := outRows
      columns := ts.columns.mapIdx fun i cs =>
        if i == c then ColumnSummary.allNull outRows
        else cs.scaleTo outRows }
  | .neg (.isNull (.col c)) =>
    let outRows := (ts.col c).nonNullCount
    { rowCount := outRows
      columns := ts.columns.mapIdx fun i cs =>
        if i == c then
          { cs with rowCount := outRows, nullCount := 0, nonNullCount := outRows }
        else cs.scaleTo outRows }
  | .eq (.col c) (.lit v) | .eq (.lit v) (.col c) =>
    let outRows :=
      if v == .null then 0
      else match dist? c with
        | some d => (d.filterEqInterval v).estimate
        | none =>
          let cs := ts.col c
          if cs.ndv = 0 then 0 else max 1 (cs.nonNullCount / cs.ndv)
    { rowCount := outRows
      columns := ts.columns.mapIdx fun i cs =>
        if i == c then
          if outRows = 0 then ColumnSummary.empty
          else
            { rowCount := outRows
              nullCount := 0
              nonNullCount := outRows
              ndv := 1
              lower := v.number?
              upper := v.number?
              provenance := { cs.provenance with method := .synthetic } }
        else cs.scaleTo outRows }
  | .gt (.col c) (.lit (.num k)) =>
    let outRows :=
      match dist? c with
      | some d => (d.filterGtInterval k).estimate
      | none => min (ts.col c).nonNullCount ((ts.col c).nonNullCount * defaultSelBp / 10000)
    { rowCount := outRows
      columns := ts.columns.mapIdx fun i cs =>
        if i == c then
          if outRows = 0 then ColumnSummary.empty
          else
            { rowCount := outRows
              nullCount := 0
              nonNullCount := outRows
              ndv := max 1 (min cs.ndv outRows)
              lower := some (match cs.lower with | some lo => max lo k | none => k)
              upper := cs.upper
              provenance := { cs.provenance with method := .synthetic } }
        else cs.scaleTo outRows }
  | .gt (.lit (.num k)) (.col c) =>
    let outRows :=
      match dist? c with
      | some d => (d.filterLtInterval k).estimate
      | none => min (ts.col c).nonNullCount ((ts.col c).nonNullCount * defaultSelBp / 10000)
    { rowCount := outRows
      columns := ts.columns.mapIdx fun i cs =>
        if i == c then
          if outRows = 0 then ColumnSummary.empty
          else
            { rowCount := outRows
              nullCount := 0
              nonNullCount := outRows
              ndv := max 1 (min cs.ndv outRows)
              lower := cs.lower
              upper := some (match cs.upper with | some hi => min hi k | none => k)
              provenance := { cs.provenance with method := .synthetic } }
        else cs.scaleTo outRows }
  | .and p1 p2 =>
    let ts1 := ts.afterFilter dist? defaultSelBp p1
    ts1.afterFilter (fun _ => none) defaultSelBp p2
  | _ =>
    let outRows := min ts.rowCount (ts.rowCount * defaultSelBp / 10000)
    { rowCount := outRows
      columns := ts.columns.map fun cs => cs.scaleTo outRows }

private theorem mapIdx_mem_iff {α β : Type} (f : Nat → α → β) (xs : List α) (y : β) :
    y ∈ xs.mapIdx f ↔ ∃ (i : Nat) (h : i < xs.length), f i xs[i] = y := by
  constructor
  · intro hy
    rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
    have hi' : i < xs.length := by simpa [List.length_mapIdx] using hi
    exact ⟨i, hi', by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simpa [List.length_mapIdx] using hi, by simp⟩

private theorem fallback_massConserved (ts : TableSummary) (n : Nat) :
    ({ rowCount := n, columns := ts.columns.map fun cs => cs.scaleTo n } : TableSummary).MassConserved := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨cs, _, rfl⟩
  exact ⟨cs.scaleTo_rowCount n, cs.scaleTo_massConserved n⟩

private theorem nonNullFiltered_massConserved (outRows ndv : Nat)
    (lo hi : Option ℚ) (prov : StatProvenance)
    (hndv : outRows ≠ 0 → 1 ≤ ndv ∧ ndv ≤ outRows) :
    let cs := if outRows = 0 then ColumnSummary.empty
              else { rowCount := outRows, nullCount := 0, nonNullCount := outRows,
                     ndv := ndv, lower := lo, upper := hi, provenance := prov }
    cs.rowCount = outRows ∧ cs.MassConserved := by
  by_cases h0 : outRows = 0
  · simp [h0, ColumnSummary.empty, ColumnSummary.MassConserved]
  · simp only [h0, ↓reduceIte, ColumnSummary.MassConserved, Nat.zero_add, true_and]
    have ⟨h1, h2⟩ := hndv h0
    refine ⟨h2, ?_⟩
    constructor
    · intro hc; exact hc.elim
    · intro hc; omega

/-- Unconditional mass conservation through `TableSummary.afterFilter` for every predicate. -/
theorem TableSummary.afterFilter_massConserved {ts : TableSummary} (h : ts.MassConserved)
    (dist? : Nat → Option ColumnDistribution) (defaultSelBp : Nat) (p : Pred) :
    (ts.afterFilter dist? defaultSelBp p).MassConserved := by
  induction p generalizing ts dist? with
  | const b =>
    cases b
    · intro c hc
      simp only [TableSummary.afterFilter, List.mem_map] at hc
      rcases hc with ⟨_, _, rfl⟩
      exact ⟨rfl, ColumnSummary.empty_massConserved 0⟩
    · exact h
  | unknown =>
    intro c hc
    simp only [TableSummary.afterFilter, List.mem_map] at hc
    rcases hc with ⟨_, _, rfl⟩
    exact ⟨rfl, ColumnSummary.empty_massConserved 0⟩
  | isNull e =>
    cases e with
    | col colIdx =>
      intro c hc
      simp only [TableSummary.afterFilter] at hc
      rcases (mapIdx_mem_iff _ _ _).mp hc with ⟨i, hi, rfl⟩
      by_cases hic : (i == colIdx) = true
      · simp only [hic, ↓reduceIte]
        exact ⟨rfl, ColumnSummary.allNull_massConserved _ 0⟩
      · simp only [hic, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(ts.columns[i]).scaleTo_rowCount _, (ts.columns[i]).scaleTo_massConserved _⟩
    | _ => exact fallback_massConserved ts _
  | neg q _ =>
    cases q with
    | isNull e =>
      cases e with
      | col colIdx =>
        intro c hc
        simp only [TableSummary.afterFilter] at hc
        rcases (mapIdx_mem_iff _ _ _).mp hc with ⟨i, hi, rfl⟩
        by_cases hic : (i == colIdx) = true
        · simp only [hic, ↓reduceIte]
          have hieq : i = colIdx := beq_iff_eq.mp hic
          subst hieq
          have hmem : ts.columns[i] ∈ ts.columns := List.getElem_mem hi
          have hcol : ts.col i = ts.columns[i] := by simp [TableSummary.col, hi]
          have hmc := (h ts.columns[i] hmem).2
          refine ⟨by simp [TableSummary.afterFilter, hcol], ?_⟩
          simp [ColumnSummary.MassConserved, hcol, hmc.2.1, hmc.2.2]
        · simp only [hic, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(ts.columns[i]).scaleTo_rowCount _, (ts.columns[i]).scaleTo_massConserved _⟩
      | _ => exact fallback_massConserved ts _
    | _ => exact fallback_massConserved ts _
  | eq e1 e2 =>
    cases e1 with
    | col colIdx =>
      cases e2 with
      | lit v =>
        intro c hc
        simp only [TableSummary.afterFilter] at hc
        rcases (mapIdx_mem_iff _ _ _).mp hc with ⟨i, hi, rfl⟩
        by_cases hic : (i == colIdx) = true
        · simp only [hic, ↓reduceIte]
          exact nonNullFiltered_massConserved _ 1 v.number? v.number? _ (fun h0 => by omega)
        · simp only [hic, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(ts.columns[i]).scaleTo_rowCount _, (ts.columns[i]).scaleTo_massConserved _⟩
      | _ => exact fallback_massConserved ts _
    | lit v =>
      cases e2 with
      | col colIdx =>
        intro c hc
        simp only [TableSummary.afterFilter] at hc
        rcases (mapIdx_mem_iff _ _ _).mp hc with ⟨i, hi, rfl⟩
        by_cases hic : (i == colIdx) = true
        · simp only [hic, ↓reduceIte]
          exact nonNullFiltered_massConserved _ 1 v.number? v.number? _ (fun h0 => by omega)
        · simp only [hic, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(ts.columns[i]).scaleTo_rowCount _, (ts.columns[i]).scaleTo_massConserved _⟩
      | _ => exact fallback_massConserved ts _
    | _ => exact fallback_massConserved ts _
  | gt e1 e2 =>
    cases e1 with
    | col colIdx =>
      cases e2 with
      | lit v =>
        cases v with
        | scalar a =>
          cases a with
          | num k =>
            intro c hc
            simp only [TableSummary.afterFilter] at hc
            rcases (mapIdx_mem_iff _ _ _).mp hc with ⟨i, hi, rfl⟩
            by_cases hic : (i == colIdx) = true
            · simp only [hic, ↓reduceIte]
              exact nonNullFiltered_massConserved _ _ _ _ _ (fun h0 =>
                ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨Nat.pos_of_ne_zero h0, Nat.min_le_right _ _⟩⟩)
            · simp only [hic, Bool.false_eq_true, ↓reduceIte]
              exact ⟨(ts.columns[i]).scaleTo_rowCount _, (ts.columns[i]).scaleTo_massConserved _⟩
          | _ => exact fallback_massConserved ts _
        | _ => exact fallback_massConserved ts _
      | _ => exact fallback_massConserved ts _
    | lit v =>
      cases v with
      | scalar a =>
        cases a with
        | num k =>
          cases e2 with
          | col colIdx =>
            intro c hc
            simp only [TableSummary.afterFilter] at hc
            rcases (mapIdx_mem_iff _ _ _).mp hc with ⟨i, hi, rfl⟩
            by_cases hic : (i == colIdx) = true
            · simp only [hic, ↓reduceIte]
              exact nonNullFiltered_massConserved _ _ _ _ _ (fun h0 =>
                ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨Nat.pos_of_ne_zero h0, Nat.min_le_right _ _⟩⟩)
            · simp only [hic, Bool.false_eq_true, ↓reduceIte]
              exact ⟨(ts.columns[i]).scaleTo_rowCount _, (ts.columns[i]).scaleTo_massConserved _⟩
          | _ => exact fallback_massConserved ts _
        | _ => exact fallback_massConserved ts _
      | _ => exact fallback_massConserved ts _
    | _ => exact fallback_massConserved ts _
  | and p1 p2 ih1 ih2 =>
    exact ih2 (ih1 h dist?) (fun _ => none)
  | _ => exact fallback_massConserved ts _

/-!
## Exact Table-Execution Verification for Selective Predicate Propagation
-/

/-- Exact NULL/NDV conservation under `WHERE col IS NULL`. -/
theorem filter_isNull_columnSummary_exact (t : Table) (col : Nat) :
    let t' := t.filter (test (.isNull (.col col)))
    t'.length = nullCount t col ∧
    nullCount t' col = nullCount t col ∧
    nonNullCount t' col = 0 ∧
    nonNullNDV t' col = 0 := by
  have hlen := filter_isNull_length t col
  have hallNull : ∀ r ∈ t.filter (test (.isNull (.col col))), Row.atCol r col = .null := by
    intro r hr
    have ht := (List.mem_filter.mp hr).2
    simp only [test, Pred.eval, Expr.eval, Truth.accept, Option.getD_some, decide_eq_true_eq] at ht
    exact ht
  have hndv : nonNullNDV (t.filter (test (.isNull (.col col)))) col = 0 :=
    nonNullNDV_all_null _ col hallNull
  have hnn : nonNullCount (t.filter (test (.isNull (.col col)))) col = 0 :=
    (nonNullNDV_eq_zero_iff _ col).mp hndv
  have hsum := nullCount_add_nonNullCount (t.filter (test (.isNull (.col col)))) col
  refine ⟨hlen, by omega, hnn, hndv⟩

/-- Exact NULL/NDV conservation under `WHERE NOT (col IS NULL)`. -/
theorem filter_isNotNull_columnSummary_exact (t : Table) (col : Nat) :
    let t' := t.filter (test (.neg (.isNull (.col col))))
    t'.length = nonNullCount t col ∧
    nullCount t' col = 0 ∧
    nonNullCount t' col = nonNullCount t col ∧
    nonNullNDV t' col = nonNullNDV t col := by
  have hcells : columnCells (t.filter (test (.neg (.isNull (.col col))))) col =
      nonNullCells t col := by
    induction t with
    | nil => rfl
    | cons r rs ih =>
      simp only [columnCells, nonNullCells, List.filter_cons, List.map_cons] at ih ⊢
      by_cases h : Row.atCol r col = .null
      · have htest : test (.neg (.isNull (.col col))) r = false := by
          simp [test, Pred.eval, Expr.eval, h, Truth.neg, Truth.accept]
        simp [h, htest, ih]
      · have htest : test (.neg (.isNull (.col col))) r = true := by
          simp [test, Pred.eval, Expr.eval, h, Truth.neg, Truth.accept]
        have hne : (Row.atCol r col != .null) = true := by simp [h]
        simp [htest, hne, ih]
  have hlen : (t.filter (test (.neg (.isNull (.col col))))).length = nonNullCount t col := by
    have h1 : (columnCells (t.filter (test (.neg (.isNull (.col col))))) col).length =
        (t.filter (test (.neg (.isNull (.col col))))).length := List.length_map ..
    rw [← h1, hcells]; rfl
  have hnull : nullCount (t.filter (test (.neg (.isNull (.col col))))) col = 0 := by
    unfold nullCount
    rw [hcells, List.count_eq_zero]
    intro hmem
    exact nonNullCells_all_ne_null t col .null hmem rfl
  have hsum := nullCount_add_nonNullCount (t.filter (test (.neg (.isNull (.col col))))) col
  have hnn : nonNullCount (t.filter (test (.neg (.isNull (.col col))))) col = nonNullCount t col := by
    omega
  have hndv : nonNullNDV (t.filter (test (.neg (.isNull (.col col))))) col = nonNullNDV t col := by
    unfold nonNullNDV collectFreqs nonNullCells
    rw [hcells]
    have hfilt : (nonNullCells t col).filter (· != .null) = nonNullCells t col := by
      rw [List.filter_eq_self]
      intro c hc
      simp [nonNullCells_all_ne_null t col c hc]
    exact congrArg (fun xs => (buildFreqTable xs).length) hfilt
  exact ⟨hlen, hnull, hnn, hndv⟩

/-- Exact NULL/NDV conservation under `WHERE col = v`. -/
theorem filter_eq_columnSummary_exact (t : Table) (col : Nat) (v : Cell) :
    let t' := t.filter (test (.eq (.col col) (.lit v)))
    t'.length = freqLookup (collectFreqs t col) v ∧
    nullCount t' col = 0 ∧
    nonNullCount t' col = t'.length ∧
    nonNullNDV t' col = (if t'.length = 0 then 0 else 1) := by
  have hlen := filter_eq_length t col v
  have hallEq : ∀ r ∈ t.filter (test (.eq (.col col) (.lit v))),
      Row.atCol r col ≠ .null ∧ Row.atCol r col = v := by
    intro r hr
    have ht := (List.mem_filter.mp hr).2
    rw [test_eq_col_lit] at ht
    exact of_decide_eq_true ht
  have hnull : nullCount (t.filter (test (.eq (.col col) (.lit v)))) col = 0 := by
    unfold nullCount columnCells
    rw [List.count_eq_zero]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨r, hr, heq⟩
    exact (hallEq r hr).1 heq
  have hsum := nullCount_add_nonNullCount (t.filter (test (.eq (.col col) (.lit v)))) col
  have hnn : nonNullCount (t.filter (test (.eq (.col col) (.lit v)))) col =
      (t.filter (test (.eq (.col col) (.lit v)))).length := by omega
  have hndv : nonNullNDV (t.filter (test (.eq (.col col) (.lit v)))) col =
      if (t.filter (test (.eq (.col col) (.lit v)))).length = 0 then 0 else 1 := by
    rw [nonNullNDV_eq_dedup]
    have hcells_aux : ∀ (u : Table),
        (∀ r ∈ u, Row.atCol r col ≠ .null ∧ Row.atCol r col = v) →
        nonNullCells u col = List.replicate u.length v := by
      intro u
      induction u with
      | nil => intro _; simp [nonNullCells, columnCells]
      | cons r rs ih =>
        intro hsub
        have hr := hsub r (List.mem_cons_self ..)
        have hrs := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        simp only [nonNullCells, columnCells, List.map_cons, List.filter_cons,
          List.length_cons, List.replicate_succ]
        have hne : (Row.atCol r col != .null) = true := by simp [hr.1]
        rw [hne]
        simp [hr.2]
        exact hrs
    have hcells := hcells_aux _ hallEq
    rw [hcells]
    have hdedup_rep : ∀ (n : Nat), (List.replicate (n + 1) v).dedup = [v] := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ, List.dedup_cons_of_mem (List.mem_replicate.mpr ⟨Nat.succ_ne_zero m, rfl⟩)]
        exact ih
    cases htl : (t.filter (test (.eq (.col col) (.lit v)))).length with
    | zero => simp
    | succ n => simp [hdedup_rep n]
  exact ⟨hlen, hnull, hnn, hndv⟩

/-- Range filters reject NULLs, so `nullCount` on the filtered numeric column is always `0`. -/
theorem filter_gt_nullCount_zero (t : Table) (col : Nat) (c : ℚ) :
    nullCount (t.filter (test (.gt (.col col) (.lit (.num c))))) col = 0 := by
  unfold nullCount columnCells
  rw [List.count_eq_zero]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨r, hr, heq⟩
  have ht := (List.mem_filter.mp hr).2
  simp [test, Pred.eval, Expr.eval, heq, Cell.sqlGt, Cell.num, Cell.null, Cell.compare?,
    Truth.accept] at ht

theorem filter_lt_nullCount_zero (t : Table) (col : Nat) (c : ℚ) :
    nullCount (t.filter (test (.gt (.lit (.num c)) (.col col)))) col = 0 := by
  unfold nullCount columnCells
  rw [List.count_eq_zero]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨r, hr, heq⟩
  have ht := (List.mem_filter.mp hr).2
  simp [test, Pred.eval, Expr.eval, heq, Cell.sqlGt, Cell.num, Cell.null, Cell.compare?,
    Truth.accept] at ht

/-!
## DAG-Level Summary Transfer (`scan -> project -> filter -> calc -> sort`)
-/

instance : Inhabited TableSummary where
  default := { rowCount := 0, columns := [] }

/-- Build a `TableSummary` from a `TableProfile` for columns `0..width-1`. -/
def TableSummary.ofProfile (p : TableProfile) (width : Nat) : TableSummary :=
  { rowCount := p.rowCount
    columns := (List.range width).map fun i => ColumnSummary.ofDistribution (p.columns i) }

theorem TableSummary.ofProfile_collect_massConserved (name : String) (t : Table)
    (width numBuckets mcvLimit epoch : Nat) :
    (TableSummary.ofProfile (collectTableProfile name t numBuckets mcvLimit epoch) width).MassConserved := by
  intro c hc
  unfold TableSummary.ofProfile at hc
  rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
  exact ⟨rfl, ColumnSummary.ofTable_massConserved t i epoch⟩

/-- Propagate `TableSummary` through a single `DAG.Node`, tracing source distributions through
projections, selective filters, fused `calc`, and row-count-limiting `sort` while preserving
exact `MassConserved` unconditionally. -/
def nodeTableSummary (sourceSummary : String → TableSummary)
    (distAt : Nat → Nat → Option ColumnDistribution := fun _ _ => none)
    (defaultSelBp : Nat := 5000)
    (get : Nat → TableSummary) : DAG.Node → TableSummary
  | .scan name => sourceSummary name
  | .values _ t => TableSummary.ofTable t (t.head?.map List.length |>.getD 0)
  | .project es i => (get i).project es
  | .filter p i => (get i).afterFilter (distAt i) defaultSelBp p
  | .calc p es i => ((get i).afterFilter (distAt i) defaultSelBp p).project es
  | .sort _ off fetch i =>
    let ts := get i
    let out := fetch.elim (ts.rowCount - off) (min (ts.rowCount - off))
    { rowCount := out, columns := ts.columns.map (·.scaleTo out) }
  | .exchange _ i | .sortExchange _ _ i | .tableSpool i | .window _ i => get i
  | _ => { rowCount := 0, columns := [] }

theorem nodeTableSummary_massConserved
    (sourceSummary : String → TableSummary)
    (hsrc : ∀ name, (sourceSummary name).MassConserved)
    (distAt : Nat → Nat → Option ColumnDistribution) (defaultSelBp : Nat)
    {get : Nat → TableSummary} (hget : ∀ i, (get i).MassConserved) (n : DAG.Node) :
    (nodeTableSummary sourceSummary distAt defaultSelBp get n).MassConserved := by
  cases n with
  | scan name => exact hsrc name
  | values _ t => exact TableSummary.ofTable_massConserved t _ 0
  | project es i => exact (get i).project_massConserved (hget i) es
  | filter p i => exact (get i).afterFilter_massConserved (hget i) (distAt i) defaultSelBp p
  | «calc» p es i =>
    exact ((get i).afterFilter (distAt i) defaultSelBp p).project_massConserved
      ((get i).afterFilter_massConserved (hget i) (distAt i) defaultSelBp p) es
  | sort _ off fetch i => exact fallback_massConserved (get i) _
  | exchange _ i | sortExchange _ _ i | tableSpool i | window _ i => exact hget i
  | _ => intro c hc; cases hc

/-- Every node in a tabulated `DAG.Graph` preserves `TableSummary.MassConserved`. -/
theorem tabulate_nodeTableSummary_massConserved
    (sourceSummary : String → TableSummary)
    (hsrc : ∀ name, (sourceSummary name).MassConserved)
    (distAt : Nat → Nat → Option ColumnDistribution) (defaultSelBp : Nat)
    (g : DAG.Graph) (i : Nat) :
    (DAG.read (DAG.tabulate (nodeTableSummary sourceSummary distAt defaultSelBp) g) i).MassConserved := by
  induction g generalizing i with
  | nil => intro c hc; cases hc
  | cons n rest ih =>
    cases i with
    | zero =>
      exact nodeTableSummary_massConserved sourceSummary hsrc distAt defaultSelBp ih n
    | succ k =>
      exact ih k

end SummonDB.Statistics
