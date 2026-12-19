import SummonDB.Verification.Scheduling
import SummonDB.Tests.Driver
import SummonDB.Tests.PassFixture
import SummonDB

namespace SummonDB.Tests.CheckedSearch
open DAG

private def sources : Schemas := fun _ => none
private def smaller : Graph := [.filter (.const false) 0, .values [.number] [[1]]]
private def input : Graph :=
  [.filter (.const false) 0, .tableSpool 0, .values [.number] [[1]]]

private def removeSpoolFixture : RootFixture where
  name := "removeSpool"
  apply
    | .filter p 0 :: .tableSpool 0 :: tail => .filter p 0 :: tail
    | g => g
  sound := by
    intro db g
    split <;> rfl

private def removeSpool := removeSpoolFixture.pass

private def opt : Optimizer where
  stats := { rows := fun _ => 1 }
  registry := fixtureRegistry [removeSpool, DAG.trivial] (by decide)

#guard validate sources (step DAG.trivial input) == some []
#guard singletonPlan opt sources input == some smaller
#guard singletonPlan opt sources input (some 1) == some smaller
#guard singletonPlan opt sources input (some 0) == some input
#guard singletonPlan opt sources [.tableSpool 0] == none
#guard validate sources (hepGraph [removeSpool, DAG.trivial] input 1) == some []
#guard opt.objective (.single smaller) < opt.objective (.single input)

end SummonDB.Tests.CheckedSearch
