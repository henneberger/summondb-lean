import SummonDB.Rules.Window.Simplify
import SummonDB.Rules.Join.UniqueElim

namespace SummonDB.DAG

private def wholeCall : WindowFn → Option AggCall
  | .aggregate a (.rows none none) | .aggregate a (.range _ _) => some a
  | _ => none

private theorem wholeCall_sound (t : Table) (r : Row) (i : Nat) (f : WindowFn) (a : AggCall)
    (h : wholeCall f = some a) : f.run [] t r i = a.run t := by
  unfold wholeCall at h
  split at h
  · cases h
    have hz (n : Nat) :
        (t.zipIdx n).filterMap (fun p => some p.1) = t := by
      induction t generalizing n with
      | nil => rfl
      | cons _ _ ih => simp [List.zipIdx, ih]
    exact congrArg (AggCall.run a) (hz 0)
  · cases h
    simp [WindowFn.run, Frame.rowsAt]
  · contradiction

private theorem wholeCalls_sound (t : Table) (r : Row) (i : Nat) (fs : List WindowFn)
    (calls : List AggCall) (h : fs.mapM wholeCall = some calls) :
    fs.map (WindowFn.run [] t r i) = calls.map (fun a => a.run t) := by
  induction fs generalizing calls with
  | nil => simp at h; subst calls; rfl
  | cons f fs ih =>
    cases hf : wholeCall f <;> cases hs : fs.mapM wholeCall <;>
      simp [List.mapM_cons, hf, hs] at h
    subst calls
    simp only [List.map_cons, ih _ hs]
    exact congrArg (· :: _) (wholeCall_sound t r i _ _ hf)

theorem windowToAgg_sound (t : Table) (fs : List WindowFn) (calls : List AggCall)
    (h : fs.mapM wholeCall = some calls) :
    Window.run {functions := fs} t =
      joinRows .inner (.const true) t (Grouping.run {calls} t) := by
  rw [Window.run_unordered]
  have hg : Grouping.run {calls} t = [calls.map fun a => a.run t] := by
    simp [Grouping.run, project]
  rw [hg]
  simp only [joinRows, List.map_cons, List.map_nil, FilterLaws.filter_const_true]
  have hf (xs : Table) (row : Row) : (xs.flatMap fun a => [a ++ row]) =
      xs.map (· ++ row) := by induction xs <;> simp_all
  rw [hf]
  apply List.ext_getElem
  · simp
  · intro k hk _
    simp [wholeCalls_sound t _ _ _ _ h]

def windowToAggRule : Expansion where
  apply _ n := match n with
    | .window ⟨[], [], fs⟩ i =>
      match fs.mapM wholeCall with
      | some calls =>
        if calls.isEmpty then .keep n else
          ⟨[.join .inner (.const true) (i+1) 0, .aggregate {calls} i], 0⟩
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · split
      · split
        · rfl
        · next h _ => exact (windowToAgg_sound _ _ _ h).symm
      · rfl
    · rfl

theorem windowPrune_sound (t : Table) (w : Window) (es : List Expr) (width : Nat)
    (hw : ∀ r ∈ t, List.length r = width) (he : es.all (exprColsBelow width) = true) :
    (w.run t).map (project es) = (Window.run {w with functions := []} t).map (project es) := by
  simp only [Window.run, List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  simp only [List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, List.map_nil, List.append_nil]
  apply project_append_left
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zipIdx]
  rw [hw _ (List.mem_filter.mp ((orderRows_perm _ _).mem_iff.mp (List.getElem_mem _))).1]
  exact he

def windowPruneRule : Expansion where
  apply g n := match n with
    | .project es i =>
      match prior g i with
      | .window w j =>
        match read (tabulate rowWidthProperty.derive g) j with
        | some width =>
          if es.all (exprColsBelow width) then
            ⟨[.project es 0, .window {w with functions := []} j], 0⟩
          else .keep n
        | none => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | project es i =>
      dsimp only
      split
      · next w j hi =>
        split
        · next width hw =>
          split
          · next he =>
            simp only [Node.exec, ← prior_exec db g i, hi]
            exact (windowPrune_sound _ w es width
              (rowWidthProperty.correct db trivial g j width hw) he).symm
          · rfl
        · rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
