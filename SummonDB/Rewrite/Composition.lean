import SummonDB.Rewrite.Pass
import SummonDB.Rewrite.Local

namespace SummonDB.DAG

def Local.toPass (r : Local) (name : String) : Pass where
  name := name
  run m := {m with graph := r.visit m.graph}
  preserves db m := by simp [MultiRoot.eval, evalRoots, r.correct]

def Local.batch (rules : List Local) : Local where
  apply g n := rules.foldl (fun node rule => rule.apply g node) n
  sound := by
    intro db g n
    induction rules generalizing n with
    | nil => rfl
    | cons r rs ih => rw [List.foldl_cons, ih, r.sound]

end SummonDB.DAG
