import SummonDB.Rewrite.Pass

namespace SummonDB.Tests
open DAG

structure RootFixture where
  name : String
  apply : Graph → Graph
  sound : ∀ db g, eval db (apply g) = eval db g

def RootFixture.pass (f : RootFixture) : Pass where
  name := f.name
  run m := if m.roots = [0] then .single (f.apply m.graph) else m
  preserves db m := by
    split
    · next h =>
        rw [MultiRoot.eval_single, f.sound, MultiRoot.eval, h]
        rfl
    · rfl

end SummonDB.Tests
