import SummonDB.Rules.Predicate.Remap
import SummonDB.Rules.Decorrelation.Eliminate
import SummonDB.Rules.Join.Existence
import SummonDB.Semantics.Observation

namespace SummonDB.Rules.Decorrelation
open DAG

theorem materializeSemi (p : Pred) (l r : Table) :
    joinRows .semi p l (r ++ r).eraseDups = joinRows .semi p l r := by
  rw [← existence_drop_distinct .semi (Or.inl rfl)]
  have hs : SetEq (r ++ r) r := by intro a; simp
  apply List.filter_congr
  intro a _
  simp only [limitRows, (SetEq.filter (fun b => test p (a ++ b)) hs).isEmpty_eq]

def semiMaterialize : Expansion where
  apply g n := match n with
    | .join .semi p i j =>
      match prior g j with
      | .tableSpool _ => .keep n
      | _ => ⟨[.join .semi p (i+2) 0, .tableSpool 0, .union false j j], 0⟩
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p i j =>
      split
      · rfl
      · exact materializeSemi p (DAG.read (tables db g) i) (DAG.read (tables db g) j)
    · rfl

def semiApply : Expansion where
  apply _ n := match n with
    | .join .semi p i j => .keep (.correlate .semi p (some 1) i j)
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p i j =>
      exact joinRows_semi_some_succ p (DAG.read (tables db g) i) (DAG.read (tables db g) j) 0
    · rfl

theorem pullupFilter (p q : Pred) (l r : Table) (w : Nat)
    (hw : ∀ a ∈ l, a.length = w) (n : Nat) :
    joinRows .semi (.and p (predShiftCols w q)) l r =
      joinRows .semi p l (r.filter (test q)) (some (n+1)) := by
  rw [joinRows_semi_some_succ]
  apply List.filter_congr
  intro a ha
  simp only [limitRows, List.filter_filter]
  have h : (fun b => test (.and p (predShiftCols w q)) (a ++ b)) =
      (fun b => test p (a ++ b) && test q b) := by
    funext b
    rw [test_and, ← hw a ha, pred_test_shiftCols_append]
  rw [h]

def lateralPullup : Expansion where
  apply g n := match n with
    | .correlate .semi p (some (_+1)) i j =>
      match prior g j, DAG.read (tabulate rowWidthProperty.derive g) i with
      | .filter q b, some w => .keep (.join .semi (.and p (predShiftCols w q)) i b)
      | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p n i j =>
      split
      · next q b w hj hw =>
        change joinRows .semi _ (DAG.read (tables db g) i) (DAG.read (tables db g) b) =
          joinRows .semi p (DAG.read (tables db g) i) (DAG.read (tables db g) j) (some (n+1))
        rw [← prior_exec db g j, hj]
        exact pullupFilter p q _ _ w (rowWidthProperty.correct db trivial g i w hw) n
      · rfl
    · rfl

end SummonDB.Rules.Decorrelation
