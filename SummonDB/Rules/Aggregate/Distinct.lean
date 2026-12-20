import SummonDB.Rules.Aggregate.UnionPushdown
import SummonDB.Semantics.Laws.Projection
import SummonDB.Metadata.Facts
import SummonDB.Metadata.Width

namespace SummonDB.DAG

def distinctGroup (width : Nat) : Grouping :=
  { keys := (List.range width).map Expr.col, calls := [] }

theorem distinctGroup_sound (width : Nat) (t : Table) (hne : width ≠ 0)
    (hw : ∀ r ∈ t, List.length r = width) :
    (distinctGroup width).run t = t.eraseDups := by
  have hn : (List.range ((List.range width).map Expr.col).length).isEmpty = false := by
    simp [hne]
  unfold Grouping.run distinctGroup
  simp only [Option.getD_none, List.flatMap_cons, List.flatMap_nil, List.append_nil, hn,
    Bool.false_eq_true, ↓reduceIte, zipIdx_proj_range, List.map_nil,
    ProjectionLaws.project_id_of_width hw]
  simp

private def widthAt (g : Graph) (i : Nat) :=
  read (tabulate rowWidthProperty.derive g) i

def distinctToGroupRule : Expansion where
  apply g n := match n with
    | .union false i j =>
      match widthAt g i with
      | some w =>
        if w ≠ 0 ∧ widthAt g j = some w then
          ⟨[.aggregate (distinctGroup w) 0, .union true i j], 0⟩
        else .keep n
      | none => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | union all i j =>
      cases all
      · dsimp only
        split
        · next w hw =>
          split
          · next h =>
            apply distinctGroup_sound w (read (tables db g) i ++ read (tables db g) j) h.1
            intro r hr
            rcases List.mem_append.mp hr with hl | hr
            · exact rowWidthProperty.correct db trivial g i w hw r hl
            · exact rowWidthProperty.correct db trivial g j w h.2 r hr
          · rfl
        · rfl
      · rfl
    | _ => rfl

private def keyFacts := rowWidthProperty.prod nodupTableProperty

def groupElimRule : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      match read (tabulate keyFacts.derive g) i with
      | (some w, true) =>
        if w ≠ 0 ∧ spec = distinctGroup w then .bypass i else .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | aggregate spec i =>
      dsimp only
      split
      · next w hw =>
        split
        · next h =>
          have hf := keyFacts.correct db ⟨trivial, trivial⟩ g i
          rw [hw] at hf
          have hn : (read (tables db g) i).Nodup := hf.2 rfl
          have hu : ∀ r ∈ read (tables db g) i, List.length r = w := hf.1 w rfl
          rw [h.2]
          exact (distinctGroup_sound w _ h.1 hu |>.trans (eraseDups_eq_self_of_nodup hn)).symm
        · rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
