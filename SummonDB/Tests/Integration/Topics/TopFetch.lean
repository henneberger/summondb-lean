import SummonDB.Rules.Access.TopFetch
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def rows : Table := [[3,9],[1,7],[1,5],[.null,0],[1,6],[3,4]]

def TopFetchWitness : Witness :=
  {id := "access.topn-pushdown", roots := [0,1,0], graph :=
    [.sort [{col := 0, nullsFirst := true}] 1 (some 2) 0, .values [.number,.number] rows]}

#guard eval Tests.db TopFetchWitness.graph == [[1,7],[1,5]]
#guard (topFetchExpansion.apply [.values [.number,.number] rows]
  (.sort [{col := 0}] 0 none 0)).nodes == [.sort [{col := 0}] 0 none 0]

end SummonDB.Tests.Integration
