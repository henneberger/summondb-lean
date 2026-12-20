import SummonDB.Cost.Operators.Relational
import SummonDB.Metadata.Derivation

namespace SummonDB.DAG

def estimate (s : Stats) (w : Weights) (g : Graph) : Estimate :=
  let es := tabulate (Node.localCost s w) g
  ⟨(read es 0).rows, (es.map Estimate.cost).sum⟩

def cost (s : Stats) (w : Weights := {}) (g : Graph) := (estimate s w g).cost

theorem cost_cons (s : Stats) (w : Weights) (n : Node) (g : Graph) :
    cost s w (n :: g) =
    (n.localCost s w (read (tabulate (Node.localCost s w) g))).cost + cost s w g := by
  simp [cost, estimate, tabulate]

theorem estimate_rows (s : Stats) (w : Weights) (g : Graph) (i : Nat) :
    (read (tabulate (Node.localCost s w) g) i).rows =
      read (tabulate (Node.cardinality s) g) i :=
  tabulate_proj_eq_cardinality s Estimate.rows (Node.localCost s w) rfl (fun _ _ => rfl) g i

end SummonDB.DAG
