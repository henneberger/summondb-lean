import SummonDB.DAG.Evaluation

namespace SummonDB.DAG

def Equivalent (g u : Graph) := ∀ db, eval db g = eval db u

end SummonDB.DAG
