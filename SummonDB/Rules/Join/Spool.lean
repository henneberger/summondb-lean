import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

theorem spoolSemi (p : Pred) (l r : Table) :
    joinRows .inner p (joinRows .semi p l r) r = joinRows .inner p l r := by
  simp only [joinRows, limitRows, List.filter_flatMap, List.filter_map, Function.comp_def]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases h : r.filter (fun b => test p (a ++ b)) <;> simp [h, ih]

def cteJoinFilter : Expansion where
  apply g n := match n with
    | .join .inner p i j =>
      match prior g i, prior g j with
      | .tableSpool l, .tableSpool _ =>
        ⟨[.join .inner p 0 (j+2), .tableSpool 0, .join .semi p l j],0⟩
      | _,_ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next p i j =>
      split
      · next l r hi hj =>
        change joinRows .inner p
          (joinRows .semi p (read (tables db g) l) (read (tables db g) j))
          (read (tables db g) j) =
          joinRows .inner p (read (tables db g) i) (read (tables db g) j)
        rw [spoolSemi, ← prior_exec db g i, hi]
        rfl
      · rfl
    · rfl

def cteFilterRule : Rule :=
  .ofExpansion ⟨"pred.cte-join-filter-pushdown","predicate",[.explore],28,
    fun | .join .inner .. => true | _ => false⟩ cteJoinFilter

end SummonDB.DAG
