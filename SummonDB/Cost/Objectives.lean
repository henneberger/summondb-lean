import SummonDB.Cost.Model

namespace SummonDB.DAG

def score (s : Stats) (w : Weights) (fs : List Aggregate) (g : Graph) :=
  cost s w (if fs.isEmpty then g else globalAggregate fs g)

end SummonDB.DAG
