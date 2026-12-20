import SummonDB.Rules.Join.Elimination
import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

theorem uncollect_singleton (a : Row) (rs : Table) (c : Nat) (ord : Bool) (h : a.length ≤ c) :
    rs.flatMap (unnest (c - a.length) ord) =
      (joinRows .inner (.const true) [a] rs).flatMap (unnest c ord) := by
  rw [joinRows_inner_singleton_left, List.filter_eq_self.mpr (by intros; rfl), List.flatMap_map]
  congr 1
  funext b
  simp [unnest, Function.comp_def, Row.atCol, List.getElem?_append_right h]

def uncollectCorrelate : Expansion where
  apply g n := match n with
    | .uncollect c ord k =>
      match prior g k with
      | .correlate .inner (.const true) none i j =>
        match prior g i with
        | .values _ [a] =>
          if a.length ≤ c then .keep (.uncollect (c - a.length) ord j) else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next c ord k =>
      split
      · next i j hk =>
        split
        · next s a hi =>
          split
          · next h =>
            change (read (tables db g) j).flatMap _ = (read (tables db g) k).flatMap _
            rw [← prior_exec db g k, hk]
            simp only [Node.exec]
            rw [← prior_exec db g i, hi]
            exact uncollect_singleton a _ c ord h
          · rfl
        · rfl
      · rfl
    · rfl

def uncollectRule : Rule :=
  .ofExpansion ⟨"subq.unnest-uncollect", "decorrelation", cleanupPhases, 27,
    fun | .uncollect .. => true | _ => false⟩ uncollectCorrelate

end SummonDB.DAG
