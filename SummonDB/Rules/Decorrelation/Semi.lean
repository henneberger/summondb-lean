import SummonDB.Rules.Join.Elimination
import SummonDB.Metadata.Lineage.Projection
import SummonDB.Metadata.Width

namespace SummonDB.Rules.Decorrelation
open DAG

theorem countExists (l r : Table) (width : Nat) (hw : ∀ a ∈ l, a.length = width) :
    joinRows .semi (.const true) l r =
      joinRows .semi (.gt (.col width) (.lit 0)) l ((globalGroup [.count]).run r) := by
  have hc : (globalGroup [.count]).run r = [[Cell.num r.length]] := by
    simp [globalGroup, Grouping.run, project, AggCall.run, orderRows, test, Pred.eval,
      Truth.accept, Aggregate.eval, count]
  rw [hc]
  apply List.filter_congr
  intro a ha
  have hpos : test (.gt (.col width) (.lit 0)) (a ++ [Cell.num r.length]) = !r.isEmpty := by
    rw [← hw a ha]
    have hget : (a ++ [Cell.num r.length])[a.length]? = some (Cell.num r.length) := by
      simp [List.getElem?_append_right]
    change ((((a ++ [Cell.num r.length])[a.length]?).getD .null).sqlGt (Cell.num 0)).getD false = _
    rw [hget]
    cases r with
    | nil => rfl
    | cons x xs =>
      have hp : (0 : ℚ) < ((xs.length + 1 : Nat) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      simp only [List.length_cons, Option.getD, Cell.sqlGt, Cell.num, Cell.compare?,
        not_lt.mpr hp.le, ne_of_gt hp, ↓reduceIte]
      rfl
  simp only [limitRows, List.filter_cons, hpos, List.filter_nil]
  simp only [test, Pred.eval, Truth.accept, Option.getD, List.filter_true]
  cases r.isEmpty <;> rfl

theorem pulloutSingleton (p : Pred) (l : Table) (c : Row) (width : Nat)
    (hw : ∀ a ∈ l, a.length = width) :
    l.filter (test ((Lineage.projection (identityExprs width ++ c.map .lit)).predicate p)) =
      joinRows .semi p l [c] := by
  rw [Lineage.test_predicate]
  apply List.filter_congr
  intro a ha
  rw [← hw a ha]
  simp only [Function.comp_apply, project_append_lits, limitRows, List.filter_cons, List.filter_nil]
  cases test p (a ++ c) <;> rfl

def countToExists : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      match prior g j, DAG.read (tabulate rowWidthProperty.derive g) i with
      | .aggregate s b, some w =>
        if s = globalGroup [.count] ∧ p = .gt (.col w) (.lit 0) then
          .keep (.join .semi (.const true) i b)
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      cases k with
      | semi =>
        dsimp only
        split
        · next s b w hj hw =>
          split
          · next h =>
            obtain ⟨rfl, rfl⟩ := h
            change joinRows .semi (.const true) (DAG.read (tables db g) i) (DAG.read (tables db g) b) =
              joinRows .semi _ (DAG.read (tables db g) i) (DAG.read (tables db g) j)
            rw [← prior_exec db g j, hj]
            exact countExists _ _ w (rowWidthProperty.correct db trivial g i w hw)
          · rfl
        · rfl
      | _ => rfl
    | _ => rfl

def pulloutValues : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      match prior g j, DAG.read (tabulate rowWidthProperty.derive g) i with
      | .values _ [c], some w =>
        .keep (.filter ((Lineage.projection (identityExprs w ++ c.map .lit)).predicate p) i)
      | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | join k p i j =>
      cases k with
      | semi =>
        dsimp only
        split
        · next _ c w hj hw =>
          have hr : DAG.read (tables db g) j = [c] := by rw [← prior_exec db g j, hj]; rfl
          simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, read_cons, Node.exec, hr]
          exact pulloutSingleton p _ c w (rowWidthProperty.correct db trivial g i w hw)
        · rfl
      | _ => rfl
    | _ => rfl

end SummonDB.Rules.Decorrelation
