import SummonDB.Storage.Pruning.Ordering

namespace SummonDB.Storage

/-! ## Column zone maps and certified segment representation -/

/-- Min/max and NULL summary for one column inside a storage segment.
`bounds = none` certifies that the column contains no non-NULL values in the
segment (either the segment is empty or all entries in this column are NULL). -/
structure ColZoneMap where
  bounds : Option (Cell × Cell)
  hasNull : Bool
  rowCount : Nat := 0
  nullCount : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- Semantic validity invariant for a column zone map over `rows`:
- every NULL entry requires `hasNull = true`;
- every non-NULL entry lies within `[lo, hi]` under `cellLe` (which also
  certifies comparability and homogeneous scalar tag). -/
def ColZoneMap.Valid (col : Nat) (zm : ColZoneMap) (rows : Table) : Prop :=
  ∀ r ∈ rows,
    let v := Row.atCol r col
    if v = .null then
      zm.hasNull = true
    else
      ∃ b, zm.bounds = some b ∧ cellLe b.1 v = true ∧ cellLe v b.2 = true

/-- Computable per-row certificate check for `ColZoneMap`. -/
def ColZoneMap.checkRow (col : Nat) (zm : ColZoneMap) (r : Row) : Bool :=
  let v := Row.atCol r col
  if v == .null then
    zm.hasNull
  else
    match zm.bounds with
    | none => false
    | some (lo, hi) => cellLe lo v && cellLe v hi

/-- Computable certificate check verifying that `zm` is sound for `rows`. -/
def ColZoneMap.check (col : Nat) (zm : ColZoneMap) (rows : Table) : Bool :=
  rows.all (zm.checkRow col)

theorem ColZoneMap.checkRow_eq_true_iff (col : Nat) (zm : ColZoneMap) (r : Row) :
    zm.checkRow col r = true ↔
      (if Row.atCol r col = .null then
        zm.hasNull = true
      else
        ∃ b, zm.bounds = some b ∧ cellLe b.1 (Row.atCol r col) = true ∧
          cellLe (Row.atCol r col) b.2 = true) := by
  unfold checkRow
  by_cases hnull : Row.atCol r col = .null
  · simp [hnull]
  · simp only [beq_iff_eq, hnull, ↓reduceIte]
    cases hb : zm.bounds with
    | none => simp
    | some b =>
      rcases b with ⟨lo, hi⟩
      simp

theorem ColZoneMap.check_iff_valid (col : Nat) (zm : ColZoneMap) (rows : Table) :
    zm.check col rows = true ↔ zm.Valid col rows := by
  simp only [check, List.all_eq_true, Valid, checkRow_eq_true_iff]

/-- Incorporate one cell value into an accumulating zone map. Returns `none` if
a non-NULL cell is not comparable (e.g. composite type or mixed scalar types). -/
def ColZoneMap.addCell (zm : ColZoneMap) (v : Cell) : Option ColZoneMap :=
  if v == .null then
    some { zm with
      hasNull := true
      rowCount := zm.rowCount + 1
      nullCount := zm.nullCount + 1 }
  else
    match zm.bounds with
    | none =>
      if cellLe v v then
        some { zm with
          bounds := some (v, v)
          rowCount := zm.rowCount + 1 }
      else
        none
    | some (lo, hi) =>
      match v.compare? lo, v.compare? hi with
      | some oLo, some oHi =>
        let lo' := if oLo == .lt then v else lo
        let hi' := if oHi == .gt then v else hi
        some { zm with
          bounds := some (lo', hi')
          rowCount := zm.rowCount + 1 }
      | _, _ => none

/-- Build a certified `ColZoneMap` for column `col` over `rows`. Returns `none`
when the column contains incomparable or mixed-type non-NULL cells. -/
def ColZoneMap.ofRows (col : Nat) (rows : Table) : Option ColZoneMap :=
  rows.foldlM (fun zm r => zm.addCell (Row.atCol r col))
    { bounds := none, hasNull := false, rowCount := 0, nullCount := 0 }

private theorem ColZoneMap.addCell_valid {col : Nat} {zm zm' : ColZoneMap} {rows : Table} {r : Row}
    (hvalid : zm.Valid col rows)
    (hstep : zm.addCell (Row.atCol r col) = some zm') :
    zm'.Valid col (r :: rows) := by
  intro row hmem
  rcases List.mem_cons.1 hmem with rfl | hmem_tail
  · unfold addCell at hstep
    by_cases hnull : Row.atCol row col = .null
    · simp only [beq_iff_eq, hnull, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      simp [hnull]
    · simp only [beq_iff_eq, hnull, ↓reduceIte] at hstep
      cases hb : zm.bounds with
      | none =>
        simp only [hb] at hstep
        cases hle : cellLe (Row.atCol row col) (Row.atCol row col) with
        | true =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          simp [hnull, hle]
        | false =>
          simp [hle] at hstep
      | some b =>
        rcases b with ⟨lo, hi⟩
        simp only [hb] at hstep
        cases hLo : (Row.atCol row col).compare? lo with
        | none => simp [hLo] at hstep
        | some oLo =>
          cases hHi : (Row.atCol row col).compare? hi with
          | none => simp [hLo, hHi] at hstep
          | some oHi =>
            simp only [hLo, hHi, Option.some.injEq] at hstep
            subst hstep
            simp only [hnull, ↓reduceIte]
            refine ⟨(if oLo = .lt then Row.atCol row col else lo,
                     if oHi = .gt then Row.atCol row col else hi), rfl, ?_, ?_⟩
            · cases oLo with
              | lt => exact cellLe_refl_of_compare? hLo
              | eq => exact cellLe_symm_of_compare?_eq hLo
              | gt => exact cellLe_of_compare?_gt hLo
            · cases oHi with
              | lt => exact cellLe_of_compare?_lt hHi
              | eq => exact cellLe_of_compare?_eq hHi
              | gt => exact cellLe_refl_of_compare? hHi
  · have hold := hvalid row hmem_tail
    unfold addCell at hstep
    by_cases hnull : Row.atCol r col = .null
    · simp only [beq_iff_eq, hnull, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      by_cases hrownull : Row.atCol row col = .null
      · simp [hrownull]
      · simp only [hrownull, ↓reduceIte] at hold ⊢
        exact hold
    · simp only [beq_iff_eq, hnull, ↓reduceIte] at hstep
      cases hb : zm.bounds with
      | none =>
        simp only [hb] at hstep
        cases hle : cellLe (Row.atCol r col) (Row.atCol r col) with
        | true =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          by_cases hrownull : Row.atCol row col = .null
          · simp only [hrownull, ↓reduceIte] at hold ⊢
            exact hold
          · simp only [hrownull, ↓reduceIte, hb] at hold
            rcases hold with ⟨_, hcontra, _⟩
            cases hcontra
        | false =>
          simp [hle] at hstep
      | some b =>
        rcases b with ⟨lo, hi⟩
        simp only [hb] at hstep
        cases hLo : (Row.atCol r col).compare? lo with
        | none => simp [hLo] at hstep
        | some oLo =>
          cases hHi : (Row.atCol r col).compare? hi with
          | none => simp [hLo, hHi] at hstep
          | some oHi =>
            simp only [hLo, hHi, Option.some.injEq] at hstep
            subst hstep
            by_cases hrownull : Row.atCol row col = .null
            · simp only [hrownull, ↓reduceIte] at hold ⊢
              exact hold
            · simp only [hrownull, ↓reduceIte, hb] at hold ⊢
              rcases hold with ⟨b', hb', hlo_row, hrow_hi⟩
              injection hb' with hb_eq
              subst hb_eq
              refine ⟨(if oLo = .lt then Row.atCol r col else lo,
                       if oHi = .gt then Row.atCol r col else hi), rfl, ?_, ?_⟩
              · cases oLo with
                | lt => exact cellLe_trans (cellLe_of_compare?_lt hLo) hlo_row
                | eq => exact hlo_row
                | gt => exact hlo_row
              · cases oHi with
                | lt => exact hrow_hi
                | eq => exact hrow_hi
                | gt => exact cellLe_trans hrow_hi (cellLe_of_compare?_gt hHi)

private theorem ColZoneMap.foldlM_valid (col : Nat) (acc : ColZoneMap) (seen rows : Table)
    (hseen : acc.Valid col seen)
    (hfold : rows.foldlM (fun zm r => zm.addCell (Row.atCol r col)) acc = some res) :
    res.Valid col (rows ++ seen) := by
  induction rows generalizing acc seen with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    subst hfold
    simpa using hseen
  | cons r rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hfold
    cases hstep : acc.addCell (Row.atCol r col) with
    | none => simp [hstep] at hfold
    | some acc' =>
      simp only [hstep] at hfold
      have hseen' : acc'.Valid col (r :: seen) := addCell_valid hseen hstep
      have hres := ih acc' (r :: seen) hseen' hfold
      intro row hmem
      apply hres row
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with (rfl | hrest) | hseen_mem
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hrest
      · exact Or.inr (Or.inr hseen_mem)

theorem ColZoneMap.ofRows_valid (col : Nat) (rows : Table) (zm : ColZoneMap)
    (h : ColZoneMap.ofRows col rows = some zm) :
    zm.Valid col rows := by
  have hempty : ({ bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } : ColZoneMap).Valid col [] := by
    intro r hr; cases hr
  have hres := foldlM_valid col _ [] rows hempty h
  simpa using hres

/-- Exact row-count and NULL-count invariant for metadata-only aggregation. -/
def ColZoneMap.ValidCounts (col : Nat) (zm : ColZoneMap) (rows : Table) : Prop :=
  zm.rowCount = rows.length ∧
  zm.nullCount = rows.countP (fun r => Row.atCol r col == .null)

/-- Computable certificate check verifying exact `rowCount` and `nullCount`. -/
def ColZoneMap.checkCounts (col : Nat) (zm : ColZoneMap) (rows : Table) : Bool :=
  zm.rowCount == rows.length &&
  zm.nullCount == rows.countP (fun r => Row.atCol r col == .null)

theorem ColZoneMap.checkCounts_iff_valid (col : Nat) (zm : ColZoneMap) (rows : Table) :
    zm.checkCounts col rows = true ↔ zm.ValidCounts col rows := by
  simp [checkCounts, ValidCounts]

private theorem ColZoneMap.addCell_counts {zm zm' : ColZoneMap} {v : Cell}
    (hstep : zm.addCell v = some zm') :
    zm'.rowCount = zm.rowCount + 1 ∧
    zm'.nullCount = zm.nullCount + (if v == .null then 1 else 0) := by
  unfold addCell at hstep
  by_cases hnull : v = .null
  · simp only [beq_iff_eq, hnull, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    simp [hnull]
  · simp only [beq_iff_eq, hnull, ↓reduceIte] at hstep
    cases hb : zm.bounds with
    | none =>
      simp only [hb] at hstep
      cases hle : cellLe v v with
      | true =>
        simp only [hle, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        simp [hnull]
      | false => simp [hle] at hstep
    | some b =>
      rcases b with ⟨lo, hi⟩
      simp only [hb] at hstep
      cases hLo : v.compare? lo with
      | none => simp [hLo] at hstep
      | some oLo =>
        cases hHi : v.compare? hi with
        | none => simp [hLo, hHi] at hstep
        | some oHi =>
          simp only [hLo, hHi, Option.some.injEq] at hstep
          subst hstep
          simp [hnull]

private theorem ColZoneMap.foldlM_counts (col : Nat) (acc : ColZoneMap) (rows : Table)
    (hfold : rows.foldlM (fun zm r => zm.addCell (Row.atCol r col)) acc = some res) :
    res.rowCount = acc.rowCount + rows.length ∧
    res.nullCount = acc.nullCount + rows.countP (fun r => Row.atCol r col == .null) := by
  induction rows generalizing acc with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    subst hfold
    simp
  | cons r rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hfold
    cases hstep : acc.addCell (Row.atCol r col) with
    | none => simp [hstep] at hfold
    | some acc' =>
      simp only [hstep] at hfold
      have ⟨hrc, hnc⟩ := addCell_counts hstep
      have ⟨hrc', hnc'⟩ := ih acc' hfold
      simp only [List.length_cons, List.countP_cons]
      cases hbn : (Row.atCol r col == .null) <;> simp [hbn] at hnc ⊢ <;> omega

theorem ColZoneMap.ofRows_counts (col : Nat) (rows : Table) (zm : ColZoneMap)
    (h : ColZoneMap.ofRows col rows = some zm) :
    zm.ValidCounts col rows := by
  have ⟨hrc, hnc⟩ := foldlM_counts col _ rows h
  exact ⟨by simpa using hrc, by simpa using hnc⟩

/-- A columnar storage segment holding raw rows, per-column zone maps, and
optional encoded byte size for pruning telemetry. -/
structure Segment where
  rows : Table
  zones : List (Nat × ColZoneMap) := []
  byteSize : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- Look up the zone map for column `col` in `seg`. -/
def Segment.zone? (seg : Segment) (col : Nat) : Option ColZoneMap :=
  seg.zones.lookup col

/-- Validity invariant for a segment: every recorded zone map is sound for
`seg.rows`. -/
def Segment.Valid (seg : Segment) : Prop :=
  ∀ entry ∈ seg.zones, entry.2.Valid entry.1 seg.rows

/-- Computable certificate check verifying all zone maps in `seg`. -/
def Segment.check (seg : Segment) : Bool :=
  seg.zones.all (fun entry => entry.2.check entry.1 seg.rows)

theorem Segment.check_iff_valid (seg : Segment) :
    seg.check = true ↔ seg.Valid := by
  simp only [check, List.all_eq_true, Valid, ColZoneMap.check_iff_valid]

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup] at h
    by_cases hk : k == k'
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have hkeq : k = k' := eq_of_beq hk
      subst hkeq; subst h
      exact List.mem_cons_self ..
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem Segment.zone?_valid {seg : Segment} {col : Nat} {zm : ColZoneMap}
    (hvalid : seg.Valid) (hzone : seg.zone? col = some zm) :
    zm.Valid col seg.rows := by
  exact hvalid (col, zm) (mem_of_lookup_eq_some hzone)

/-- Construct a certified segment by computing zone maps for the requested
columns. Columns with mixed/incomparable types are safely omitted. -/
def Segment.ofRows (rows : Table) (cols : List Nat) (byteSize : Nat := 0) : Segment :=
  { rows := rows
    zones := cols.filterMap (fun c => (ColZoneMap.ofRows c rows).map (fun zm => (c, zm)))
    byteSize := byteSize }

theorem Segment.ofRows_valid (rows : Table) (cols : List Nat) (byteSize : Nat := 0) :
    (Segment.ofRows rows cols byteSize).Valid := by
  intro entry hmem
  simp only [Segment.ofRows, List.mem_filterMap] at hmem
  rcases hmem with ⟨c, _, hmap⟩
  cases hzm : ColZoneMap.ofRows c rows with
  | none => simp [hzm] at hmap
  | some zm =>
    rw [hzm] at hmap
    simp only [Option.map, Option.some.injEq] at hmap
    subst hmap
    exact ColZoneMap.ofRows_valid c rows zm hzm

/-- Logical table represented by a sequence of concatenated storage segments. -/
def concatSegments (segs : List Segment) : Table :=
  segs.flatMap Segment.rows

end SummonDB.Storage
