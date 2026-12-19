import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

theorem test_const_false (r : Row) : test (.const false) r = false := rfl

theorem test_unknown (r : Row) : test .unknown r = false := rfl

private theorem limitRows_nil (fetch : Option Nat) : limitRows fetch [] = [] := by
  cases fetch <;> simp [limitRows]

theorem joinRows_inner_of_test_false (p : Pred) (hp : ∀ r, test p r = false)
    (l r : Table) (fetch : Option Nat := none) :
    joinRows .inner p l r fetch = [] := by
  unfold joinRows
  cases fetch with
  | none =>
    simp [hp]
  | some n =>
    simp [hp, limitRows_nil, extend]

theorem joinRows_semi_of_test_false (p : Pred) (hp : ∀ r, test p r = false)
    (l r : Table) (fetch : Option Nat := none) :
    joinRows .semi p l r fetch = [] := by
  unfold joinRows
  simp [hp, limitRows_nil]

theorem joinRows_anti_of_test_false (p : Pred) (hp : ∀ r, test p r = false)
    (l r : Table) (fetch : Option Nat := none) :
    joinRows .anti p l r fetch = l := by
  unfold joinRows
  simp [hp, limitRows_nil]

/-- Reduce inner, semi, and anti joins whose predicate is constant `false` or `unknown`. -/
def joinReduceRule : Expansion where
  apply _ n := match n with
    | .join .inner (.const false) _ _
    | .join .inner .unknown _ _
    | .join .semi (.const false) _ _
    | .join .semi .unknown _ _ => .keep (.values [] [])
    | .join .anti (.const false) i _
    | .join .anti .unknown i _ => .bypass i
    | n => .keep n
  sound := by
    intro db g n
    split
    · simpa [Replacement.result, Replacement.keep, tables_cons, read, Node.exec] using
        (joinRows_inner_of_test_false (.const false) test_const_false
          (read (tables db g) _) (read (tables db g) _)).symm
    · simpa [Replacement.result, Replacement.keep, tables_cons, read, Node.exec] using
        (joinRows_inner_of_test_false .unknown test_unknown
          (read (tables db g) _) (read (tables db g) _)).symm
    · simpa [Replacement.result, Replacement.keep, tables_cons, read, Node.exec] using
        (joinRows_semi_of_test_false (.const false) test_const_false
          (read (tables db g) _) (read (tables db g) _)).symm
    · simpa [Replacement.result, Replacement.keep, tables_cons, read, Node.exec] using
        (joinRows_semi_of_test_false .unknown test_unknown
          (read (tables db g) _) (read (tables db g) _)).symm
    · simpa [Replacement.result, Replacement.bypass, Node.exec] using
        (joinRows_anti_of_test_false (.const false) test_const_false
          (read (tables db g) _) (read (tables db g) _)).symm
    · simpa [Replacement.result, Replacement.bypass, Node.exec] using
        (joinRows_anti_of_test_false .unknown test_unknown
          (read (tables db g) _) (read (tables db g) _)).symm
    · rfl

theorem joinReduceRule_filter (g : Graph) (p : Pred) (i : Nat) :
    joinReduceRule.apply g (.filter p i) = .keep (.filter p i) := rfl

def joinReduce : Pass := joinReduceRule.toPass "joinReduce"

theorem joinReduce_sound (db : DB) (g : Graph) :
    eval db (joinReduce.apply g) = eval db g :=
  joinReduce.sound db g

theorem step_joinReduce_sound (db : DB) (g : Graph) :
    eval db (step joinReduce g) = eval db g :=
  step_sound joinReduce g db

theorem step_joinReduce_valid (g : Graph) (h : valid g) :
    valid (step joinReduce g) :=
  step_valid joinReduce g h

end SummonDB.DAG
