import SummonDB.Rules.Graph.Optional
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def stepPred : Pred := .eq (.col 0) (.col 1)

def OptionalWitness : Witness :=
  {id := "graph.optional-traverse-fuse", roots := [0,1,0], graph :=
    [.union true 0 1, .join (.left 1) stepPred 1 3, .join (.left 1) stepPred 1 2,
     .values [.number] [[1],[2]], .values [.number] [[3]], .values [.number] [[1],[1],[3]]]}

#guard eval Tests.db OptionalWitness.graph == [[1,1],[1,1],[2,.null],[3,3]]
#guard (optionalTraverseFuseRule.apply OptionalWitness.graph.tail (.union false 0 1)).nodes ==
  [.union false 0 1]

end SummonDB.Tests.Integration
