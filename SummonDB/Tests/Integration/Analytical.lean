import SummonDB.Tests.Integration.Harness
import SummonDB.Tests.Rules.Analytical.Acceptance

namespace SummonDB.Tests.Integration
open DAG Rules.Analytical.Acceptance

def analytical : List Witness :=
  (candidateWitnesses.map fun (id, graph) =>
    { id, graph, roots := [0, 1, 0], sources := analyticalSources, db := analyticalDB }) ++
  [ { id := "materialize.equiv-share", roots := [0, 1, 0], graph :=
      [.union true 0 1, .filter (.gt (.col 0) (.lit 1)) 1,
       .filter (.gt (.col 0) (.lit 1)) 1, .tableSpool 0, .scan "items"] }
  , { id := "materialize.spool-inline", roots := [0, 1, 0], graph := [.tableSpool 0, .scan "items"] }
  , { id := "materialize.snapshot", roots := [0, 1, 0], graph :=
      [.snapshot 0 1 3 0, .snapshot 0 1 3 0,
       .values [.number, .number] [[1, 3], [3, 7], [3, 7], [5, 10]]] }
  , { id := "merge.setop-reuse", roots := [0, 1, 0], graph := [.intersect true 0 0, .scan "items"] }
  , { id := "physical.exchange", roots := [0, 1, 0], graph :=
      [.exchange .broadcast 0, .exchange .single 0, .scan "items"] }
  , { id := "physical.shuffle-union", roots := [0, 1, 0], graph :=
      [.union true 0 1, .exchange .broadcast 1, .exchange .broadcast 0, .scan "items"] } ]

#guard analytical.all checkWitness

end SummonDB.Tests.Integration
