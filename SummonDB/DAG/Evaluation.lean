import SummonDB.DAG.Traversal
import SummonDB.Semantics.Evaluation

namespace SummonDB.DAG

def tables (db : DB) := tabulate (Node.exec db)
def eval (db : DB) (g : Graph) := read (tables db g) 0

theorem tables_cons (db : DB) (n : Node) (g : Graph) :
    tables db (n :: g) = n.exec db (read (tables db g)) :: tables db g := rfl

end SummonDB.DAG
