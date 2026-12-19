import SummonDB.Rewrite.Expansion

namespace SummonDB.DAG

def trivialRule : Expansion where
  apply _ n := match n with
    | .filter (.const true) i => .bypass i
    | .filter (.const false) _ | .filter .unknown _ => .keep (.values [] [])
    | n => .keep n
  sound := by
    intro db g n
    split
    · symm
      apply List.filter_eq_self.mpr
      intros
      rfl
    · change [] = List.filter _ _
      simp [test, Pred.eval, Truth.accept]
    · change [] = List.filter _ _
      simp [test, Pred.eval, Truth.accept]
    · rfl

def trivial := trivialRule.toPass "trivial"

end SummonDB.DAG
