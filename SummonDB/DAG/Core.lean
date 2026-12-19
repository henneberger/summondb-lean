import SummonDB.IR.Relational.Node

namespace SummonDB.DAG

abbrev Graph := List Node

def globalGroup (fs : List Aggregate) : Grouping :=
  {calls := fs.map fun f => {fn := f}}

def globalAggregate (fs : List Aggregate) (g : Graph) : Graph :=
  .aggregate (globalGroup fs) 0 :: g

end SummonDB.DAG
