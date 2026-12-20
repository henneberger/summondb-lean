import SummonDB.Rules.Decorrelation.Strategies
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Rules.Join.Elimination

namespace SummonDB.Rules.Decorrelation
open DAG

private theorem singleton_bound (rows : Table) (target : Row)
    (hd : rows.Nodup) (h : ∀ x ∈ rows, x = target) : rows.length ≤ 1 := by
  match rows with
  | [] | [_] => simp
  | x :: y :: xs =>
    have he : x = y := (h x (by simp)).trans (h y (by simp)).symm
    subst y
    simp at hd

theorem looseSemi (l r : Table) (w c : Nat) (hc : c < w)
    (hl : ∀ a ∈ l, a.length = w) (hr : ∀ b ∈ r, b.length = 1) :
    let p := Pred.eq (.col c) (.col w)
    (joinRows .inner p l (r ++ r).eraseDups).map (project (identityExprs w)) =
      joinRows .semi p l r := by
  intro p
  have huniq : UniqueKeyMatch p l (r ++ r).eraseDups := by
    intro a ha
    refine singleton_bound _ [Row.atCol a c] ((SetEq.nodup_eraseDups _).filter _) ?_
    intro b hb
    obtain ⟨hb, he⟩ := List.mem_filter.mp hb
    have hm : b ∈ r := by simpa using (SetEq.mem_eraseDups.mp hb)
    have hlen := hr b hm
    have ht : p.eval (a ++ b) = some true := by
      cases ht : p.eval (a ++ b) with
      | none => simp [test, Truth.accept, ht] at he
      | some x => cases x <;> simp [test, Truth.accept, ht] at he; rfl
    have heq := ((Pred.eq_spec _ _ _).mp ht).2
    have hca := hc.trans_eq (hl a ha).symm
    match b with
    | [] | _ :: _ :: _ => simp at hlen
    | [x] =>
      simp [Expr.eval, Row.atCol, List.getElem?_append_left hca, ← hl a ha,
        List.getElem?_append_right] at heq
      exact congrArg (fun t => [t]) heq.symm
  have hes : (identityExprs w).all (exprColsBelow w) = true := by
    simp [identityExprs, List.all_eq_true, exprColsBelow]
  rw [project_innerJoin_eq_semi_of_unique p l _ _ w hl hes huniq, materializeSemi]
  conv => rhs; rw [← List.map_id (joinRows .semi p l r)]
  apply List.map_congr_left
  intro a ha
  have hm : a ∈ l := (List.mem_filter.mp ha).1
  rw [← hl a hm, project_identityExprs]
  rfl

def looseSemiRule : Expansion where
  apply g n := match n with
    | .join .semi (.eq (.col c) (.col w)) i j =>
      let widths := DAG.read (tabulate rowWidthProperty.derive g)
      if c < w ∧ widths i = some w ∧ widths j = some 1 then
        ⟨[.project (identityExprs w) 0,
          .join .inner (.eq (.col c) (.col w)) (i+1) 0, .union false j j], 0⟩
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next c w i j =>
      dsimp only
      split
      · next h =>
        exact looseSemi _ _ w c h.1 (rowWidthProperty.correct db trivial g i w h.2.1)
          (rowWidthProperty.correct db trivial g j 1 h.2.2)
      · rfl
    · rfl

end SummonDB.Rules.Decorrelation
