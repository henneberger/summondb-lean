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
      read (tabulate (Node.cardinality s) g) i := by
  apply derive_related (Node.localCost s w) (Node.cardinality s) (fun e n => e.rows = n)
  · rfl
  · intro a b h n
    change n.cardinality s (Estimate.rows ∘ a) = n.cardinality s b
    rw [show Estimate.rows ∘ a = b from funext h]

end SummonDB.DAG
