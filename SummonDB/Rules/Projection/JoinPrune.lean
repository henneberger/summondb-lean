import SummonDB.Rewrite.Expansion
import SummonDB.Metadata.Width
import SummonDB.Semantics.Observation
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

/-! ## Column extraction and join-column remapping -/

/-- Collects all column indices referenced by a scalar expression. -/
private def exprCols : Expr → List Nat
  | .lit _ => []
  | .col i => [i]
  | .abs x => exprCols x
  | .add a b | .mul a b | .call _ a b => exprCols a ++ exprCols b

/-- Collects all column indices referenced by a predicate. -/
private def predCols : Pred → List Nat
  | .const _ | .unknown => []
  | .isNull a => exprCols a
  | .notDistinct a b | .gt a b | .eq a b => exprCols a ++ exprCols b
  | .and a b | .or a b => predCols a ++ predCols b
  | .neg p => predCols p

/-- Maps an original column index to its position in a retained column list. -/
def remapCol (cols : List Nat) (c : Nat) : Nat :=
  cols.idxOf c

/-- Maps a column index in a join output (`left ++ right`, with left width `wl`) to its
new position after pruning left columns to `lCols` and right columns to `rCols`. -/
def remapJoinCol (wl : Nat) (lCols rCols : List Nat) (c : Nat) : Nat :=
  if c < wl then lCols.idxOf c else lCols.length + rCols.idxOf (c - wl)

/-- Rewrites column indices in a scalar expression across pruned join inputs. -/
def remapJoinExpr (wl : Nat) (lCols rCols : List Nat) : Expr → Expr
  | .lit v => .lit v
  | .col c => .col (remapJoinCol wl lCols rCols c)
  | .abs x => .abs (remapJoinExpr wl lCols rCols x)
  | .add a b => .add (remapJoinExpr wl lCols rCols a) (remapJoinExpr wl lCols rCols b)
  | .mul a b => .mul (remapJoinExpr wl lCols rCols a) (remapJoinExpr wl lCols rCols b)
  | .call op a b => .call op (remapJoinExpr wl lCols rCols a) (remapJoinExpr wl lCols rCols b)

/-- Rewrites column indices in a predicate across pruned join inputs. -/
def remapJoinPred (wl : Nat) (lCols rCols : List Nat) : Pred → Pred
  | .const b => .const b
  | .unknown => .unknown
  | .isNull a => .isNull (remapJoinExpr wl lCols rCols a)
  | .notDistinct a b => .notDistinct (remapJoinExpr wl lCols rCols a) (remapJoinExpr wl lCols rCols b)
  | .gt a b => .gt (remapJoinExpr wl lCols rCols a) (remapJoinExpr wl lCols rCols b)
  | .eq a b => .eq (remapJoinExpr wl lCols rCols a) (remapJoinExpr wl lCols rCols b)
  | .and a b => .and (remapJoinPred wl lCols rCols a) (remapJoinPred wl lCols rCols b)
  | .or a b => .or (remapJoinPred wl lCols rCols a) (remapJoinPred wl lCols rCols b)
  | .neg p => .neg (remapJoinPred wl lCols rCols p)

/-! ## Row and projection evaluation lemmas -/

@[simp] theorem length_projectCols (cols : List Nat) (r : Row) :
    (project (cols.map .col) r).length = cols.length := by
  simp [project]

theorem atCol_projectCols {cols : List Nat} {r : Row} {c : Nat} (hc : c ∈ cols) :
    Row.atCol (project (cols.map .col) r) (cols.idxOf c) = Row.atCol r c := by
  have hlt : cols.idxOf c < cols.length := List.idxOf_lt_length_iff.mpr hc
  simp only [Row.atCol, project, List.map_map]
  rw [List.getElem?_eq_getElem (by simpa using hlt)]
  simp [Function.comp_def, Expr.eval, List.getElem_idxOf, Row.atCol]

theorem atCol_append_projectCols_left {wl : Nat} {lCols rCols : List Nat} {a b : Row} {c : Nat}
    (ha : a.length = wl) (hlt : c < wl) (hc : c ∈ lCols) :
    Row.atCol (project (lCols.map .col) a ++ project (rCols.map .col) b) (lCols.idxOf c) =
      Row.atCol (a ++ b) c := by
  have hidx : lCols.idxOf c < (project (lCols.map .col) a).length := by
    simpa [project] using List.idxOf_lt_length_iff.mpr hc
  have hlt_a : c < a.length := ha ▸ hlt
  simp only [Row.atCol, List.getElem?_append_left hidx, List.getElem?_append_left hlt_a]
  simpa [Row.atCol] using atCol_projectCols (r := a) hc

theorem atCol_append_projectCols_right {wl : Nat} {lCols rCols : List Nat} {a b : Row} {c : Nat}
    (ha : a.length = wl) (hge : wl ≤ c) (hc : c - wl ∈ rCols) :
    Row.atCol (project (lCols.map .col) a ++ project (rCols.map .col) b)
        (lCols.length + rCols.idxOf (c - wl)) =
      Row.atCol (a ++ b) c := by
  have hle_p : (project (lCols.map .col) a).length ≤ lCols.length + rCols.idxOf (c - wl) := by
    simp [project]
  have hle_a : a.length ≤ c := ha ▸ hge
  simp only [Row.atCol, List.getElem?_append_right hle_p, List.getElem?_append_right hle_a,
    length_projectCols, Nat.add_sub_cancel_left, ha]
  simpa [Row.atCol] using atCol_projectCols (r := b) hc

theorem atCol_append_projectCols {wl : Nat} {lCols rCols : List Nat} {a b : Row} {c : Nat}
    (ha : a.length = wl)
    (hcov : (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    Row.atCol (project (lCols.map .col) a ++ project (rCols.map .col) b)
        (remapJoinCol wl lCols rCols c) =
      Row.atCol (a ++ b) c := by
  unfold remapJoinCol
  split
  · next hlt => exact atCol_append_projectCols_left ha hlt (hcov.1 hlt)
  · next hge => exact atCol_append_projectCols_right ha (Nat.le_of_not_lt hge) (hcov.2 (Nat.le_of_not_lt hge))

theorem project_range_cols {w : Nat} {r : Row} (hr : r.length = w) :
    project ((List.range w).map .col) r = r := by
  apply List.ext_getElem
  · simp [project, hr]
  · intro i hi1 hi2
    simp only [project, List.map_map, List.getElem_map, List.getElem_range, Function.comp_def,
      Expr.eval, Row.atCol]
    rw [List.getElem?_eq_getElem hi2]
    rfl

theorem map_project_range_cols {w : Nat} {t : Table} (ht : ∀ r ∈ t, r.length = w) :
    t.map (project ((List.range w).map .col)) = t := by
  conv => rhs; rw [← List.map_id t]
  exact List.map_congr_left fun r hr => project_range_cols (ht r hr)

theorem project_replicate_null (cols : List Nat) (wr : Nat) :
    project (cols.map .col) (List.replicate wr Cell.null) = List.replicate cols.length Cell.null := by
  apply List.ext_getElem
  · simp [project]
  · intro i hi1 hi2
    have hi : i < cols.length := by simpa using hi2
    simp only [project, List.map_map, List.getElem_map, Function.comp_def, Expr.eval, Row.atCol,
      List.getElem_replicate]
    by_cases hlt : cols[i] < wr
    · rw [List.getElem?_eq_getElem (by simpa using hlt)]
      simp
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hlt)]
      rfl

theorem eval_remapJoinExpr {wl : Nat} {lCols rCols : List Nat} {a b : Row} (e : Expr)
    (ha : a.length = wl)
    (hcov : ∀ c ∈ exprCols e, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    (remapJoinExpr wl lCols rCols e).eval
        (project (lCols.map .col) a ++ project (rCols.map .col) b) =
      e.eval (a ++ b) := by
  induction e with
  | lit _ => rfl
  | col c => exact atCol_append_projectCols ha (hcov c (by simp [exprCols]))
  | abs x ih =>
    simp only [remapJoinExpr, Expr.eval]
    rw [ih (fun c hc => hcov c (by simpa [exprCols] using hc))]
  | add x y ihx ihy =>
    simp only [remapJoinExpr, Expr.eval]
    rw [ihx (fun c hc => hcov c (by simp [exprCols, hc])),
        ihy (fun c hc => hcov c (by simp [exprCols, hc]))]
  | mul x y ihx ihy =>
    simp only [remapJoinExpr, Expr.eval]
    rw [ihx (fun c hc => hcov c (by simp [exprCols, hc])),
        ihy (fun c hc => hcov c (by simp [exprCols, hc]))]
  | call op x y ihx ihy =>
    simp only [remapJoinExpr, Expr.eval]
    rw [ihx (fun c hc => hcov c (by simp [exprCols, hc])),
        ihy (fun c hc => hcov c (by simp [exprCols, hc]))]

theorem eval_remapJoinPred {wl : Nat} {lCols rCols : List Nat} {a b : Row} (p : Pred)
    (ha : a.length = wl)
    (hcov : ∀ c ∈ predCols p, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    (remapJoinPred wl lCols rCols p).eval
        (project (lCols.map .col) a ++ project (rCols.map .col) b) =
      p.eval (a ++ b) := by
  induction p with
  | const _ | unknown => rfl
  | isNull x =>
    simp only [remapJoinPred, Pred.eval]
    rw [eval_remapJoinExpr x ha (fun c hc => hcov c (by simpa [predCols] using hc))]
  | notDistinct x y =>
    simp only [remapJoinPred, Pred.eval]
    rw [eval_remapJoinExpr x ha (fun c hc => hcov c (by simp [predCols, hc])),
        eval_remapJoinExpr y ha (fun c hc => hcov c (by simp [predCols, hc]))]
  | gt x y =>
    simp only [remapJoinPred, Pred.eval]
    rw [eval_remapJoinExpr x ha (fun c hc => hcov c (by simp [predCols, hc])),
        eval_remapJoinExpr y ha (fun c hc => hcov c (by simp [predCols, hc]))]
  | eq x y =>
    simp only [remapJoinPred, Pred.eval]
    rw [eval_remapJoinExpr x ha (fun c hc => hcov c (by simp [predCols, hc])),
        eval_remapJoinExpr y ha (fun c hc => hcov c (by simp [predCols, hc]))]
  | and x y ihx ihy =>
    simp only [remapJoinPred, Pred.eval]
    rw [ihx (fun c hc => hcov c (by simp [predCols, hc])),
        ihy (fun c hc => hcov c (by simp [predCols, hc]))]
  | or x y ihx ihy =>
    simp only [remapJoinPred, Pred.eval]
    rw [ihx (fun c hc => hcov c (by simp [predCols, hc])),
        ihy (fun c hc => hcov c (by simp [predCols, hc]))]
  | neg x ih =>
    simp only [remapJoinPred, Pred.eval]
    rw [ih (fun c hc => hcov c (by simpa [predCols] using hc))]

theorem test_remapJoinPred {wl : Nat} {lCols rCols : List Nat} {a b : Row} (p : Pred)
    (ha : a.length = wl)
    (hcov : ∀ c ∈ predCols p, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    test (remapJoinPred wl lCols rCols p)
        (project (lCols.map .col) a ++ project (rCols.map .col) b) =
      test p (a ++ b) := by
  simp [test, eval_remapJoinPred p ha hcov]

theorem project_remapJoinExprs {wl : Nat} {lCols rCols : List Nat} {a b : Row} (es : List Expr)
    (ha : a.length = wl)
    (hcov : ∀ c ∈ es.flatMap exprCols, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    project (es.map (remapJoinExpr wl lCols rCols))
        (project (lCols.map .col) a ++ project (rCols.map .col) b) =
      project es (a ++ b) := by
  unfold project
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  exact eval_remapJoinExpr e ha (fun c hc => hcov c (List.mem_flatMap.mpr ⟨e, he, hc⟩))

/-! ## Join pruning soundness theorems (exact list equality) -/

/-- Pushing column pruning into both inputs of an inner join preserves exact row order
and multiplicity. -/
theorem joinPrune_inner_sound
    (wl : Nat) (lCols rCols : List Nat) (es : List Expr) (p : Pred) (lt rt : Table)
    (hl : ∀ a ∈ lt, a.length = wl)
    (hes : ∀ c ∈ es.flatMap exprCols, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols))
    (hp : ∀ c ∈ predCols p, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    (joinRows .inner (remapJoinPred wl lCols rCols p)
        (lt.map (project (lCols.map .col)))
        (rt.map (project (rCols.map .col)))).map
        (project (es.map (remapJoinExpr wl lCols rCols))) =
      (joinRows .inner p lt rt).map (project es) := by
  simp only [joinRows, List.flatMap_map, List.map_map, List.filter_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  have hlen : a.length = wl := hl a ha
  rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
  have hfilt : rt.filter (fun b => test (remapJoinPred wl lCols rCols p)
        (project (lCols.map .col) a ++ project (rCols.map .col) b)) =
      rt.filter (fun b => test p (a ++ b)) := by
    apply List.filter_congr
    intro b _
    exact test_remapJoinPred p hlen hp
  simp only [Function.comp_def]
  rw [hfilt]
  apply List.map_congr_left
  intro b _
  exact project_remapJoinExprs es hlen hes

/-- Pushing column pruning into both inputs of a left outer join preserves exact row order
and multiplicity, including NULL-padded unmatched left rows. -/
theorem joinPrune_left_sound
    (wl rw : Nat) (lCols rCols : List Nat) (es : List Expr) (p : Pred) (lt rt : Table)
    (hl : ∀ a ∈ lt, a.length = wl)
    (hes : ∀ c ∈ es.flatMap exprCols, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols))
    (hp : ∀ c ∈ predCols p, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    (joinRows (.left rCols.length) (remapJoinPred wl lCols rCols p)
        (lt.map (project (lCols.map .col)))
        (rt.map (project (rCols.map .col)))).map
        (project (es.map (remapJoinExpr wl lCols rCols))) =
      (joinRows (.left rw) p lt rt).map (project es) := by
  simp only [joinRows, limitRows, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  have hlen : a.length = wl := hl a ha
  have hhits : (rt.map (project (rCols.map .col))).filter
        (fun b => test (remapJoinPred wl lCols rCols p) (project (lCols.map .col) a ++ b)) =
      (rt.filter (fun b => test p (a ++ b))).map (project (rCols.map .col)) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro b _
    exact test_remapJoinPred p hlen hp
  rw [hhits]
  cases h : rt.filter (fun b => test p (a ++ b)) with
  | nil =>
    simp only [List.map_nil, extend, List.map_cons]
    congr 1
    rw [← project_replicate_null rCols rw]
    exact project_remapJoinExprs es hlen hes
  | cons y ys =>
    simp only [List.map_cons, extend, List.map_map, Function.comp_def]
    congr 1
    · exact project_remapJoinExprs es hlen hes
    · apply List.map_congr_left
      intro b _
      exact project_remapJoinExprs es hlen hes

/-! ## Expansion and registered rule (`proj.prune-join`) -/

private def pruneJoinKind (k : JoinKind) (rWidth : Nat) : JoinKind :=
  match k with
  | .left _ => .left rWidth
  | _ => k

private theorem joinPrune_kind_sound
    (k : JoinKind) (wl wr : Nat) (lCols rCols : List Nat) (es : List Expr) (p : Pred)
    (lt rt : Table)
    (hk : k = .inner ∨ ∃ rw, k = .left rw ∧ wr = rw)
    (hl : ∀ a ∈ lt, a.length = wl)
    (hes : ∀ c ∈ es.flatMap exprCols, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols))
    (hp : ∀ c ∈ predCols p, (c < wl → c ∈ lCols) ∧ (wl ≤ c → c - wl ∈ rCols)) :
    (joinRows (pruneJoinKind k rCols.length) (remapJoinPred wl lCols rCols p)
        (lt.map (project (lCols.map .col)))
        (rt.map (project (rCols.map .col)))).map
        (project (es.map (remapJoinExpr wl lCols rCols))) =
      (joinRows k p lt rt).map (project es) := by
  rcases hk with rfl | ⟨rw, rfl, _⟩
  · exact joinPrune_inner_sound wl lCols rCols es p lt rt hl hes hp
  · exact joinPrune_left_sound wl rw lCols rCols es p lt rt hl hes hp

private theorem used_cols_covered
    (wl wr : Nat) (es : List Expr) (p : Pred)
    (hr_bounds : (((((es.flatMap exprCols ++ predCols p).eraseDups.filter
        (fun c => decide (wl ≤ c))).map (· - wl)).mergeSort (fun a b => decide (a ≤ b))).all
        (fun c => decide (c < wr))) = true) :
    let used := (es.flatMap exprCols ++ predCols p).eraseDups
    let lCols := (used.filter (fun c => decide (c < wl))).mergeSort (fun a b => decide (a ≤ b))
    let rCols := ((used.filter (fun c => decide (wl ≤ c))).map (· - wl)).mergeSort
      (fun a b => decide (a ≤ b))
    ∀ c ∈ es.flatMap exprCols ++ predCols p,
      (c < wl → c ∈ lCols ∧ c ∈ List.range wl) ∧
      (wl ≤ c → c - wl ∈ rCols ∧ c - wl ∈ List.range wr) := by
  intro used lCols rCols c hc
  have hused : c ∈ used := SetEq.mem_eraseDups.mpr hc
  constructor
  · intro hlt
    have hl : c ∈ lCols :=
      List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨hused, decide_eq_true hlt⟩)
    exact ⟨hl, List.mem_range.mpr hlt⟩
  · intro hge
    have hr : c - wl ∈ rCols :=
      List.mem_mergeSort.mpr
        (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hused, decide_eq_true hge⟩, rfl⟩)
    have hlt : c - wl < wr := of_decide_eq_true (List.all_eq_true.mp hr_bounds (c - wl) hr)
    exact ⟨hr, List.mem_range.mpr hlt⟩

private def joinPruneBody (k : JoinKind) (p : Pred) (es : List Expr)
    (l r wl wr : Nat) (n : Node) : Replacement :=
  let used := (es.flatMap exprCols ++ predCols p).eraseDups
  let lCols := (used.filter (fun c => decide (c < wl))).mergeSort (fun a b => decide (a ≤ b))
  let rCols := ((used.filter (fun c => decide (wl ≤ c))).map (· - wl)).mergeSort
    (fun a b => decide (a ≤ b))
  if !lCols.isEmpty && !rCols.isEmpty && rCols.all (fun c => decide (c < wr)) then
    let shrinkL := decide (lCols.length < wl)
    let shrinkR := decide (rCols.length < wr)
    if shrinkL && shrinkR then
      let k' := pruneJoinKind k rCols.length
      let p' := remapJoinPred wl lCols rCols p
      let es' := es.map (remapJoinExpr wl lCols rCols)
      ⟨[.project es' 0, .join k' p' 0 1,
        .project (lCols.map .col) (l + 1), .project (rCols.map .col) r], 0⟩
    else if shrinkL then
      let rEff := List.range wr
      let k' := pruneJoinKind k rEff.length
      let p' := remapJoinPred wl lCols rEff p
      let es' := es.map (remapJoinExpr wl lCols rEff)
      ⟨[.project es' 0, .join k' p' 0 (r + 1),
        .project (lCols.map .col) l], 0⟩
    else if shrinkR then
      let lEff := List.range wl
      let k' := pruneJoinKind k rCols.length
      let p' := remapJoinPred wl lEff rCols p
      let es' := es.map (remapJoinExpr wl lEff rCols)
      ⟨[.project es' 0, .join k' p' (l + 1) 0,
        .project (rCols.map .col) r], 0⟩
    else .keep n
  else .keep n

private theorem joinPruneBody_sound (db : DB) (g : Graph)
    (k : JoinKind) (p : Pred) (es : List Expr) (i l r wl wr : Nat)
    (hpr : prior g i = .join k p l r)
    (hk : k = .inner ∨ ∃ rw, k = .left rw ∧ wr = rw)
    (hl_width : ∀ a ∈ read (tables db g) l, a.length = wl)
    (hr_width : ∀ b ∈ read (tables db g) r, b.length = wr) :
    (joinPruneBody k p es l r wl wr (.project es i)).result db g =
      (Node.project es i).exec db (read (tables db g)) := by
  unfold joinPruneBody
  dsimp only
  have hjoin_eq : read (tables db g) i =
      joinRows k p (read (tables db g) l) (read (tables db g) r) := by
    rw [← prior_exec db g i, hpr]; rfl
  split
  · next hguard =>
    simp only [Bool.and_eq_true] at hguard
    have hcov := used_cols_covered wl wr es p hguard.2
    split
    · change (joinRows (pruneJoinKind k _) (remapJoinPred wl _ _ p)
          ((read (tables db g) l).map (project _))
          ((read (tables db g) r).map (project _))).map
          (project (es.map (remapJoinExpr wl _ _))) =
        (read (tables db g) i).map (project es)
      rw [hjoin_eq]
      exact joinPrune_kind_sound k wl wr _ _ es p
        (read (tables db g) l) (read (tables db g) r) hk hl_width
        (fun c hc =>
          let h := hcov c (List.mem_append_left _ hc)
          ⟨fun hlt => (h.1 hlt).1, fun hge => (h.2 hge).1⟩)
        (fun c hc =>
          let h := hcov c (List.mem_append_right _ hc)
          ⟨fun hlt => (h.1 hlt).1, fun hge => (h.2 hge).1⟩)
    · split
      · change (joinRows (pruneJoinKind k (List.range wr).length)
            (remapJoinPred wl _ (List.range wr) p)
            ((read (tables db g) l).map (project _))
            (read (tables db g) r)).map
            (project (es.map (remapJoinExpr wl _ (List.range wr)))) =
          (read (tables db g) i).map (project es)
        rw [← map_project_range_cols hr_width, hjoin_eq]
        exact joinPrune_kind_sound k wl wr _ (List.range wr) es p
          (read (tables db g) l) (read (tables db g) r) hk hl_width
          (fun c hc =>
            let h := hcov c (List.mem_append_left _ hc)
            ⟨fun hlt => (h.1 hlt).1, fun hge => (h.2 hge).2⟩)
          (fun c hc =>
            let h := hcov c (List.mem_append_right _ hc)
            ⟨fun hlt => (h.1 hlt).1, fun hge => (h.2 hge).2⟩)
      · split
        · change (joinRows (pruneJoinKind k _)
              (remapJoinPred wl (List.range wl) _ p)
              (read (tables db g) l)
              ((read (tables db g) r).map (project _))).map
              (project (es.map (remapJoinExpr wl (List.range wl) _))) =
            (read (tables db g) i).map (project es)
          rw [← map_project_range_cols hl_width, hjoin_eq]
          exact joinPrune_kind_sound k wl wr (List.range wl) _ es p
            (read (tables db g) l) (read (tables db g) r) hk hl_width
            (fun c hc =>
              let h := hcov c (List.mem_append_left _ hc)
              ⟨fun hlt => (h.1 hlt).2, fun hge => (h.2 hge).1⟩)
            (fun c hc =>
              let h := hcov c (List.mem_append_right _ hc)
              ⟨fun hlt => (h.1 hlt).2, fun hge => (h.2 hge).1⟩)
        · rfl
  · rfl

private def joinPruneApply (g : Graph) (n : Node) : Replacement :=
  match n with
  | .project es i =>
    match prior g i with
    | .join k p l r =>
      match read (tabulate rowWidthProperty.derive g) l,
            read (tabulate rowWidthProperty.derive g) r with
      | some wl, some wr =>
        match k with
        | .inner => joinPruneBody .inner p es l r wl wr n
        | .left rw =>
          if wr == rw then joinPruneBody (.left rw) p es l r wl wr n else .keep n
        | _ => .keep n
      | _, _ => .keep n
    | _ => .keep n
  | _ => .keep n

/-- Certified `Expansion` pushing column pruning through `.inner` and `.left` joins.
Inserts narrow column-only projections below whichever join inputs strictly shrink,
allowing subsequent passes to cascade pruning down multi-level join trees to scans. -/
def joinPruneExpansion : Expansion where
  apply := joinPruneApply
  sound db g n := by
    unfold joinPruneApply
    cases n with
    | project es i =>
      dsimp only
      cases hpr : prior g i with
      | join k p l r =>
        dsimp only
        cases hwl : read (tabulate rowWidthProperty.derive g) l with
        | none => rfl
        | some wl =>
          cases hwr : read (tabulate rowWidthProperty.derive g) r with
          | none => rfl
          | some wr =>
            have hl_width : ∀ a ∈ read (tables db g) l, a.length = wl :=
              rowWidthProperty.correct db trivial g l wl hwl
            have hr_width : ∀ b ∈ read (tables db g) r, b.length = wr :=
              rowWidthProperty.correct db trivial g r wr hwr
            cases k with
            | inner =>
              exact joinPruneBody_sound db g .inner p es i l r wl wr hpr (.inl rfl)
                hl_width hr_width
            | left rw =>
              dsimp only
              split
              · next heq =>
                exact joinPruneBody_sound db g (.left rw) p es i l r wl wr hpr
                  (.inr ⟨rw, rfl, eq_of_beq heq⟩) hl_width hr_width
              · rfl
            | semi | anti | right _ | full _ _ => rfl
      | _ => rfl
    | _ => rfl

/-- Certified `Rule` for `proj.prune-join`: pushes column pruning through `.inner` and
`.left` joins after join enumeration. Intermediate projections are opaque
leaves to the join collector, so inserting them earlier can hide join edges. -/
def joinPruneRule : Rule :=
  .ofExpansion
    ⟨"proj.prune-join", "projection", [.explore, .cleanup], 42,
      fun | .project .. => true | _ => false⟩
    joinPruneExpansion

end SummonDB.DAG
