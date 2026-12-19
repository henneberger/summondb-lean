import SummonDB.DAG.Core

namespace SummonDB.DAG

def valid : Graph → Bool
  | [] => true
  | n :: g => n.refs.all (· < g.length) && valid g

end SummonDB.DAG
