import SummonDB.Storage.Pruning.Decisions

namespace SummonDB.Storage

/-! ## Single-segment and concatenated-segment scan execution -/

/-- Scan one segment using certified min/max pruning and exact residual
filtering. -/
def scanSegment (p : Pred) (seg : Segment) : Table :=
  evalDecision seg.rows (decideSegment seg p)

/-- Scan a list of concatenated segments with per-segment pruning and exact
residual filtering. -/
def scanSegments (p : Pred) (segs : List Segment) : Table :=
  segs.flatMap (scanSegment p)

/-- Runtime-checked scan of one segment: validates zone maps before pruning and
falls back to exact full-segment filtering if metadata is stale. -/
def scanSegmentChecked (p : Pred) (seg : Segment) : Table :=
  if seg.check then
    scanSegment p seg
  else
    seg.rows.filter (test p)

/-- Runtime-checked scan of concatenated segments: safe even under stale or
untrusted segment metadata. -/
def scanSegmentsChecked (p : Pred) (segs : List Segment) : Table :=
  segs.flatMap (scanSegmentChecked p)

theorem scanSegment_eq_filter (p : Pred) (seg : Segment) (hvalid : seg.Valid) :
    scanSegment p seg = seg.rows.filter (test p) :=
  evalDecision_eq_filter (decideSegment_sound seg hvalid p)

theorem scanSegment_eq_filter_eval (p : Pred) (seg : Segment) (hvalid : seg.Valid) :
    scanSegment p seg = seg.rows.filter (fun r => Truth.accept (p.eval r)) :=
  scanSegment_eq_filter p seg hvalid

theorem scanSegments_eq_filter (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    scanSegments p segs = (concatSegments segs).filter (test p) := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    have hrest : scanSegments p rest = (concatSegments rest).filter (test p) :=
      ih (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))
    unfold scanSegments concatSegments at hrest ⊢
    simp only [List.flatMap_cons, List.filter_append]
    rw [scanSegment_eq_filter p seg (hvalid seg (List.mem_cons_self ..)), hrest]

theorem scanSegments_eq_filter_eval (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    scanSegments p segs = (concatSegments segs).filter (fun r => Truth.accept (p.eval r)) :=
  scanSegments_eq_filter p segs hvalid

theorem scanSegmentChecked_eq_filter (p : Pred) (seg : Segment) :
    scanSegmentChecked p seg = seg.rows.filter (test p) := by
  unfold scanSegmentChecked
  split
  · rename_i hcheck
    exact scanSegment_eq_filter p seg ((Segment.check_iff_valid seg).1 hcheck)
  · rfl

theorem scanSegmentsChecked_eq_filter (p : Pred) (segs : List Segment) :
    scanSegmentsChecked p segs = (concatSegments segs).filter (test p) := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    unfold scanSegmentsChecked concatSegments at ih ⊢
    simp only [List.flatMap_cons, List.filter_append]
    rw [scanSegmentChecked_eq_filter p seg, ih]

/-- Direct bridge to `SummonDB.DAG.Node.exec` for a `filter` over concatenated
certified segments. -/
theorem exec_filter_concatSegments (db : DB) (get : Nat → Table) (p : Pred) (i : Nat)
    (segs : List Segment) (hget : get i = concatSegments segs)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    (DAG.Node.filter p i).exec db get = scanSegments p segs := by
  simp [DAG.Node.exec, hget, scanSegments_eq_filter p segs hvalid]

/-! ## Explicit NULL, `gt`, and duplicate-preservation corollaries -/

theorem decideGt_col_lit_skip_of_allNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    decideGt seg (.col c) (.lit v) = .skip := by
  simp [decideGt, hz, hb]

theorem decideGt_lit_col_skip_of_allNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    decideGt seg (.lit v) (.col c) = .skip := by
  simp [decideGt, hz, hb]

theorem decideGt_col_lit_skip_of_null_lit {seg : Segment} {c : Nat} {zm : ColZoneMap}
    (hz : seg.zone? c = some zm) :
    decideGt seg (.col c) (.lit .null) = .skip := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => rfl
  | some b => simp [cellGt_null_right]

theorem decideGt_lit_col_skip_of_null_lit {seg : Segment} {c : Nat} {zm : ColZoneMap}
    (hz : seg.zone? c = some zm) :
    decideGt seg (.lit .null) (.col c) = .skip := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => rfl
  | some b => simp [cellGt_null_left]

theorem decideGt_col_lit_ne_acceptAll_of_hasNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hnull : zm.hasNull = true) :
    decideGt seg (.col c) (.lit v) ≠ .acceptAll := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => intro h; cases h
  | some b =>
    rcases b with ⟨lo, hi⟩
    cases h : cellGt hi v <;> simp [h, hnull]

theorem decideGt_lit_col_ne_acceptAll_of_hasNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hnull : zm.hasNull = true) :
    decideGt seg (.lit v) (.col c) ≠ .acceptAll := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => intro h; cases h
  | some b =>
    rcases b with ⟨lo, hi⟩
    cases h : cellGt v lo <;> simp [h, hnull]

private theorem ColZoneMap.foldlM_allNull (col : Nat) (acc : ColZoneMap) (rows : Table)
    (hb : acc.bounds = none)
    (hall : ∀ r ∈ rows, Row.atCol r col = .null) :
    ∃ zm, rows.foldlM (fun zm r => zm.addCell (Row.atCol r col)) acc = some zm ∧
      zm.bounds = none := by
  induction rows generalizing acc with
  | nil =>
    exact ⟨acc, rfl, hb⟩
  | cons r rest ih =>
    have hr : Row.atCol r col = .null := hall r (List.mem_cons_self ..)
    have hstep : acc.addCell (Row.atCol r col) =
        some { acc with hasNull := true, rowCount := acc.rowCount + 1, nullCount := acc.nullCount + 1 } := by
      simp [ColZoneMap.addCell, hr]
    simp only [List.foldlM_cons, bind, Option.bind, hstep]
    exact ih _ hb (fun row hmem => hall row (List.mem_cons_of_mem _ hmem))

theorem ColZoneMap.ofRows_allNull (col : Nat) (rows : Table)
    (hall : ∀ r ∈ rows, Row.atCol r col = .null) :
    ∃ zm, ColZoneMap.ofRows col rows = some zm ∧ zm.bounds = none :=
  foldlM_allNull col _ rows rfl hall

theorem scanSegment_allNull_gt_col_lit {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    scanSegment (.gt (.col c) (.lit v)) seg = [] := by
  simp [scanSegment, decideSegment, decideGt_col_lit_skip_of_allNull hz hb, evalDecision]

theorem scanSegment_allNull_gt_lit_col {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    scanSegment (.gt (.lit v) (.col c)) seg = [] := by
  simp [scanSegment, decideSegment, decideGt_lit_col_skip_of_allNull hz hb, evalDecision]

theorem concatSegments_append (s1 s2 : List Segment) :
    concatSegments (s1 ++ s2) = concatSegments s1 ++ concatSegments s2 := by
  simp [concatSegments, List.flatMap_append]

theorem scanSegments_append (p : Pred) (s1 s2 : List Segment) :
    scanSegments p (s1 ++ s2) = scanSegments p s1 ++ scanSegments p s2 := by
  simp [scanSegments, List.flatMap_append]

theorem scanSegments_ofRows (p : Pred) (tables : List Table) (cols : List Nat) :
    scanSegments p (tables.map (fun t => Segment.ofRows t cols)) =
      (tables.flatMap id).filter (test p) := by
  have hvalid : ∀ seg ∈ tables.map (fun t => Segment.ofRows t cols), seg.Valid := by
    intro seg hmem
    rcases List.mem_map.1 hmem with ⟨t, _, rfl⟩
    exact Segment.ofRows_valid t cols
  rw [scanSegments_eq_filter p _ hvalid]
  simp [concatSegments, List.flatMap_map, Segment.ofRows]

theorem skip_gt_eval_ne_some_true {seg : Segment} (hvalid : seg.Valid) {a b : Expr}
    (hskip : decideGt seg a b = .skip) :
    ∀ r ∈ seg.rows, (Pred.gt a b).eval r ≠ some true := by
  have hsound := decideGt_sound seg hvalid a b
  rw [hskip] at hsound
  intro r hr hev
  have ht : test (.gt a b) r = true := (accept_eq_true_iff _).2 hev
  have hf := hsound r hr
  simp [ht] at hf

theorem acceptAll_gt_eval_eq_some_true {seg : Segment} (hvalid : seg.Valid) {a b : Expr}
    (hacc : decideGt seg a b = .acceptAll) :
    ∀ r ∈ seg.rows, (Pred.gt a b).eval r = some true := by
  have hsound := decideGt_sound seg hvalid a b
  rw [hacc] at hsound
  intro r hr
  exact (accept_eq_true_iff _).1 (hsound r hr)

theorem scanSegments_count_eq (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) (row : Row) :
    (scanSegments p segs).count row = ((concatSegments segs).filter (test p)).count row := by
  rw [scanSegments_eq_filter p segs hvalid]

end SummonDB.Storage
