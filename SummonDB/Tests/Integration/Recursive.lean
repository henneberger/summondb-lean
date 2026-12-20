import SummonDB.Tests.Integration.Harness
import SummonDB.Tests.Graph.Independent
import SummonDB.Tests.Rules.Reuse.Acceptance
import SummonDB.Tests.Storage.Columnar
import SummonDB.Tests.Stream.Acceptance

namespace SummonDB.Tests.Integration
open DAG

private def fromRoots (sources : Schemas) (db : DB) (p : String × MultiRoot) : Witness :=
  { id := p.1, graph := p.2.graph, roots := p.2.roots, sources, db }

open SummonDB.Tests.Graph.Independent in
private def graphCases : List Witness :=
  (witnesses ++ [("recursive.empty-seed", wEmptySeed), ("recursive.unroll-one", wUnrollOne)]).map
    (fromRoots sources advDB)

open SummonDB.Tests.Storage.Columnar in
private def storageCases : List Witness :=
  [("storage.prewhere-order", prewhereWitness),
   ("storage.calc-prewhere-order", calcPrewhereWitness)].map (fromRoots storageSources storageDB)

open SummonDB.Tests.Stream.Acceptance in
private def streamCases : List Witness :=
  streamWitnesses.map fun (id, graph) => {id, graph, sources := streamSources, db := streamDB}

open SummonDB.Tests.Rules.Reuse.Acceptance in
def recursiveCases : List Witness :=
  graphCases ++ storageCases ++ streamCases ++
    [{id := "recursive.pred-pushdown", graph := tenantRecFiltered, sources := extSources, db := extDB}]

#guard recursiveCases.all checkWitness

open SummonDB.Tests.Storage.Columnar in
#guard checkWitness (fromRoots storageSources storageDB ("stream.calc-fuse", lateMatDiamond))

end SummonDB.Tests.Integration
