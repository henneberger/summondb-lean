import SummonDB.Rules.Aggregate.Simplify
import SummonDB.Rules.Sort.Order

namespace SummonDB

/-! ## 1. Window frame, call, and key simplification (`win.frame-optimize`, `win.prune`) -/

/-- Simplify a `Frame` relative to window `order`: when `order = []`, any `RANGE` frame
covers the entire partition and normalizes to `RANGE UNBOUNDED PRECEDING TO UNBOUNDED FOLLOWING`. -/
def Frame.optimize (order : List SortKey) : Frame → Frame
  | .range lo hi => if order.isEmpty then .range none none else .range lo hi
  | f => f

theorem Frame.rowsAt_optimize (order : List SortKey) (rows : Table) (r : Row) (i : Nat) (f : Frame) :
    (f.optimize order).rowsAt order rows r i = f.rowsAt order rows r i := by
  cases f with
  | rows lo hi => rfl
  | range lo hi =>
    cases order with
    | nil => rfl
    | cons k ks => rfl

theorem Frame.rowsAt_dedupSortKeys (order : List SortKey) (rows : Table) (r : Row) (i : Nat) (f : Frame) :
    f.rowsAt (dedupSortKeys order) rows r i = f.rowsAt order rows r i := by
  cases f with
  | rows lo hi => rfl
  | range lo hi =>
    cases order with
    | nil => rfl
    | cons k ks =>
      have hhead : dedupSortKeys (k :: ks) = k :: dedupSortKeysAux [k.col] ks := by
        simp [dedupSortKeys, dedupSortKeysAux]
      unfold Frame.rowsAt
      rw [hhead]
      apply List.filter_congr
      intro x _
      have hcmp : compareRows x r (k :: dedupSortKeysAux [k.col] ks) = compareRows x r (k :: ks) := by
        rw [← hhead, compareRows_dedupSortKeys]
      simp only [hcmp]

def WindowFn.optimize (order : List SortKey) : WindowFn → WindowFn
  | .aggregate call frame => .aggregate call.simplify (frame.optimize order)
  | fn => fn

theorem WindowFn.run_optimize (order : List SortKey) (rows : Table) (r : Row) (i : Nat) (fn : WindowFn) :
    (fn.optimize order).run order rows r i = fn.run order rows r i := by
  cases fn with
  | aggregate call frame =>
    simp only [WindowFn.optimize, WindowFn.run, Frame.rowsAt_optimize, AggCall.simplify_sound]
  | rowNumber | rank | denseRank | lead _ _ _ | lag _ _ _ => rfl

theorem WindowFn.run_dedupSortKeys (order : List SortKey) (rows : Table) (r : Row) (i : Nat) (fn : WindowFn) :
    fn.run (dedupSortKeys order) rows r i = fn.run order rows r i := by
  cases fn with
  | rowNumber | lead _ _ _ | lag _ _ _ => rfl
  | rank =>
    simp only [WindowFn.run]
    congr 2
    have hcongr : (fun a => compareRows a r (dedupSortKeys order) == .lt) =
                  (fun a => compareRows a r order == .lt) := by
      funext a; rw [compareRows_dedupSortKeys]
    rw [hcongr]
  | denseRank =>
    simp only [WindowFn.run]
    have h1 : (fun a => compareRows a r (dedupSortKeys order) == .lt) =
              (fun a => compareRows a r order == .lt) := by
      funext a; rw [compareRows_dedupSortKeys]
    have h2 : (fun a b => compareRows a b (dedupSortKeys order) == .eq) =
              (fun a b => compareRows a b order == .eq) := by
      funext a b; rw [compareRows_dedupSortKeys]
    rw [h1, h2]
  | aggregate call frame =>
    simp only [WindowFn.run, Frame.rowsAt_dedupSortKeys]

def Window.optimize (w : Window) : Window :=
  let ord := dedupSortKeys w.order
  { w with order := ord, functions := w.functions.map (WindowFn.optimize ord) }

theorem Window.run_optimize (w : Window) (t : Table) :
    w.optimize.run t = w.run t := by
  unfold Window.run Window.optimize
  dsimp only
  apply List.flatMap_congr
  intro k _
  rw [orderRows_dedupSortKeys]
  apply List.map_congr_left
  intro p _
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro fn _
  exact (fn.run_optimize (dedupSortKeys w.order) _ _ _).trans (fn.run_dedupSortKeys w.order _ _ _)

/-- Unpartitioned, unordered window with no functions is an exact identity. -/
theorem Window.run_empty_identity (t : Table) :
    Window.run { partitionBy := [], order := [], functions := [] } t = t := by
  unfold Window.run
  cases t with
  | nil => rfl
  | cons r rs =>
    have hmap : ((r :: rs).map (fun _ => ([] : Row))).eraseDups = [[]] := by
      have hconst : (r :: rs).map (fun _ => ([] : Row)) = [] :: rs.map (fun _ => ([] : Row)) := rfl
      rw [hconst]
      have hstep := eraseDups_append [[]] (rs.map (fun _ => ([] : Row)))
      rw [List.singleton_append, eraseDups_of_nodup (List.nodup_singleton [])] at hstep
      rw [hstep]
      have hnil : (rs.map (fun _ => ([] : Row))).filter (fun y => !([[]].elem y)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
        simp
      rw [hnil]
      rfl
    have hfilt : (r :: rs).filter (fun _ => ([] : Row) == []) = r :: rs :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [List.map_nil, hmap, List.flatMap_cons, List.flatMap_nil, List.append_nil, hfilt,
      orderRows, List.isEmpty_nil, ↓reduceIte, List.append_nil]
    have hzip : ∀ (l : Table) (n : Nat), (l.zipIdx n).map (fun x => x.1) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a as ih => intro n; simp [List.zipIdx, ih (n + 1)]
    exact hzip (r :: rs) 0

/-! ## 2. Window merging (`win.merge`) -/

/-- Whether a `WindowFn` depends only on partition row positions/counts and never inspects
row cell values (making it unconditionally safe to merge even over arbitrary untyped rows). -/
def WindowFn.isRowIndependent : WindowFn → Bool
  | .rowNumber | .rank | .denseRank => true
  | .aggregate { fn := .count, distinct := false, filter := .const true, order := [] } (.rows _ _) => true
  | .aggregate { fn := .count, distinct := false, filter := .const true, order := [] } (.range _ _) => true
  | _ => false

private theorem zipIdx_map_fst {α : Type} (l : List α) (n : Nat) :
    (l.zipIdx n).map Prod.fst = l := by
  induction l generalizing n with
  | nil => rfl
  | cons a as ih => simp [List.zipIdx, ih (n + 1)]

private theorem zipIdx_map_eq {α β : Type} (f : α → β) (l : List α) (n : Nat) :
    (l.map f).zipIdx n = (l.zipIdx n).map (fun (a, i) => (f a, i)) := by
  induction l generalizing n with
  | nil => rfl
  | cons a as ih => simp [List.zipIdx, ih (n + 1)]

private theorem windowFn_rowIndependent_map (fn : WindowFn) (h : fn.isRowIndependent = true)
    (f : Row → Row) (rows : Table) (r : Row) (i : Nat) :
    fn.run [] (rows.map f) (f r) i = fn.run [] rows r i := by
  cases fn with
  | rowNumber => rfl
  | rank =>
    simp only [WindowFn.run, compareRows]
    have h1 : ∀ l : Table, l.takeWhile (fun _ => Ordering.eq == Ordering.lt) = [] := by
      intro l; cases l <;> rfl
    simp [h1]
  | denseRank =>
    simp only [WindowFn.run, compareRows]
    have h1 : ∀ l : Table, l.takeWhile (fun _ => Ordering.eq == Ordering.lt) = [] := by
      intro l; cases l <;> rfl
    simp [h1]
  | lead _ _ _ | lag _ _ _ => simp [WindowFn.isRowIndependent] at h
  | aggregate call frame =>
    cases call with
    | mk aggFn distinct filter order =>
      cases aggFn <;> try (simp [WindowFn.isRowIndependent] at h)
      cases distinct <;> try (simp [WindowFn.isRowIndependent] at h)
      cases filter <;> try (simp [WindowFn.isRowIndependent] at h)
      case const b =>
        cases b <;> try (simp [WindowFn.isRowIndependent] at h)
        cases order <;> try (simp [WindowFn.isRowIndependent] at h)
        cases frame with
        | rows lo hi =>
          simp only [WindowFn.run, Frame.rowsAt, AggCall.run, FilterLaws.filter_const_true,
            orderRows, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true, Aggregate.eval,
            SummonDB.count, zipIdx_map_eq]
          congr 4
          generalize rows.zipIdx 0 = zs
          induction zs with
          | nil => rfl
          | cons pair ps ih =>
            rcases pair with ⟨x, j⟩
            simp only [List.map_cons, List.filterMap_cons]
            split <;> split <;> simp_all [ih]
        | range lo hi =>
          simp only [WindowFn.run, Frame.rowsAt, AggCall.run, FilterLaws.filter_const_true,
            orderRows, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true, Aggregate.eval,
            SummonDB.count, List.filter_true, List.length_map]

/-- Unconditional window merge for stacked unpartitioned, unordered windows whose outer
functions are row-independent (`win.merge`). -/
theorem Window.run_merge_unpartitioned (fns₁ fns₂ : List WindowFn)
    (hind : fns₂.all WindowFn.isRowIndependent = true) (t : Table) :
    Window.run { partitionBy := [], order := [], functions := fns₂ }
      (Window.run { partitionBy := [], order := [], functions := fns₁ } t) =
    Window.run { partitionBy := [], order := [], functions := fns₁ ++ fns₂ } t := by
  simp only [List.all_eq_true] at hind
  unfold Window.run
  cases t with
  | nil => rfl
  | cons r rs =>
    have herase : ∀ (l : Table), l ≠ [] → (l.map (fun _ => ([] : Row))).eraseDups = [[]] := by
      intro l hne
      cases l with
      | nil => exact absurd rfl hne
      | cons a as =>
        have hstep := eraseDups_append [[]] (as.map (fun _ => ([] : Row)))
        rw [List.singleton_append, eraseDups_of_nodup (List.nodup_singleton [])] at hstep
        have hconst : (a :: as).map (fun _ => ([] : Row)) = [] :: as.map (fun _ => ([] : Row)) := rfl
        rw [hconst, hstep]
        have hnil : (as.map (fun _ => ([] : Row))).filter (fun y => !([[]].elem y)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
          simp
        rw [hnil]; rfl
    have hfilt : ∀ (l : Table), l.filter (fun _ => ([] : Row) == []) = l := fun l =>
      List.filter_eq_self.mpr (fun _ _ => rfl)
    have h1_ne : (((r :: rs).zipIdx).map fun (row, i) =>
        row ++ fns₁.map (WindowFn.run [] (r :: rs) row i)) ≠ [] := by
      simp [List.zipIdx]
    simp only [List.map_nil, herase (r :: rs) (List.cons_ne_nil _ _), List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hfilt, orderRows, List.isEmpty_nil, ↓reduceIte,
      herase _ h1_ne]
    set rows₁ := ((r :: rs).zipIdx).map fun (row, i) =>
      row ++ fns₁.map (WindowFn.run [] (r :: rs) row i) with hrows₁_def
    have hlen_rows : rows₁.length = (r :: rs).length := by simp [hrows₁_def]
    apply List.ext_getElem
    · simp [hlen_rows]
    · intro k hk _
      have hk' : k < (r :: rs).length := by simpa [hlen_rows] using hk
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.map_append,
        List.append_assoc, hrows₁_def]
      congr 2
      apply List.map_congr_left
      intro fn hfn
      have hr_eq : rows₁ = (r :: rs).zipIdx.map (fun (row, i) =>
          row ++ fns₁.map (WindowFn.run [] (r :: rs) row i)) := rfl
      -- `fn` only depends on index `k` and length of `rows₁`
      have hfn_ind := hind fn hfn
      have hrows_map := windowFn_rowIndependent_map fn hfn_ind (fun _ => []) rows₁
        ((r :: rs)[k] ++ fns₁.map (WindowFn.run [] (r :: rs) (r :: rs)[k] k)) k
      have horig_map := windowFn_rowIndependent_map fn hfn_ind (fun _ => []) (r :: rs) (r :: rs)[k] k
      have hconst_eq : rows₁.map (fun _ => ([] : Row)) = (r :: rs).map (fun _ => ([] : Row)) := by
        apply List.ext_getElem
        · simp [hlen_rows]
        · intro _ _ _; simp only [List.getElem_map]
      rw [← hrows_map, hconst_eq, horig_map]

namespace DAG

private def asUnpartitionedWindow : Node → Option (List WindowFn × Nat)
  | .window { partitionBy := [], order := [], functions := fns } j => some (fns, j)
  | _ => none

private theorem read_of_asUnpartitionedWindow (db : DB) (g : Graph) (i : Nat)
    (fns : List WindowFn) (j : Nat)
    (h : asUnpartitionedWindow (prior g i) = some (fns, j)) :
    read (tables db g) i =
      Window.run { partitionBy := [], order := [], functions := fns } (read (tables db g) j) := by
  have he := prior_exec db g i
  cases hp : prior g i with
  | window w j' =>
    cases w with
    | mk pb ord fns' =>
      cases pb with
      | cons _ _ => simp [asUnpartitionedWindow, hp] at h
      | nil =>
        cases ord with
        | cons _ _ => simp [asUnpartitionedWindow, hp] at h
        | nil =>
          simp only [asUnpartitionedWindow, hp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [hp] at he
          exact he.symm
  | _ => simp [asUnpartitionedWindow, hp] at h

/-- Certified expansion for window frame/key/call optimization and empty identity window
elimination (`win.frame-optimize`, `win.prune`). -/
def windowFrameOptimizeRule : Expansion where
  apply _ n := match n with
    | .window w i =>
      if w.partitionBy.isEmpty && w.order.isEmpty && w.functions.isEmpty then
        .bypass i
      else
        let w' := w.optimize
        if w' == w then .keep n else .keep (.window w' i)
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | window w i =>
      dsimp only
      split
      · next hemp =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
        rcases hemp with ⟨⟨hpb, hord⟩, hfns⟩
        cases w with
        | mk pb ord fns =>
          simp only at hpb hord hfns
          subst hpb; subst hord; subst hfns
          simp [Replacement.result, Replacement.bypass, Node.exec, Window.run_empty_identity]
      · split
        · rfl
        · change w.optimize.run (read (tables db g) i) = w.run (read (tables db g) i)
          exact w.run_optimize _
    | _ => rfl

/-- Certified expansion merging stacked compatible unpartitioned windows (`win.merge`). -/
def windowMergeRule : Expansion where
  apply g n := match n with
    | .window { partitionBy := [], order := [], functions := fns₂ } i =>
      if fns₂.all WindowFn.isRowIndependent then
        match asUnpartitionedWindow (prior g i) with
        | some (fns₁, j) =>
          .keep (.window { partitionBy := [], order := [], functions := fns₁ ++ fns₂ } j)
        | none => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | window w i =>
      cases w with
      | mk pb ord fns₂ =>
        cases pb with
        | cons _ _ => rfl
        | nil =>
          cases ord with
          | cons _ _ => rfl
          | nil =>
            dsimp only
            split
            · next hind =>
              cases hp : asUnpartitionedWindow (prior g i) with
              | none => rfl
              | some fj =>
                rcases fj with ⟨fns₁, j⟩
                have h0 := read_of_asUnpartitionedWindow db g i fns₁ j hp
                change Window.run { partitionBy := [], order := [], functions := fns₁ ++ fns₂ }
                    (read (tables db g) j) =
                  Window.run { partitionBy := [], order := [], functions := fns₂ }
                    (read (tables db g) i)
                rw [h0, Window.run_merge_unpartitioned fns₁ fns₂ hind]
            · rfl
    | _ => rfl

end DAG
end SummonDB
