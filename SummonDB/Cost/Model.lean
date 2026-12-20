import SummonDB.Cost.Operators.Relational
import SummonDB.Metadata.Derivation

namespace SummonDB.DAG

def estimate (s : Stats) (w : Weights) (g : Graph) : Estimate :=
  let es := tabulate (Node.localCost s w) g
  ⟨(read es 0).stats, (es.map Estimate.cost).sum⟩

def cost (s : Stats) (w : Weights := {}) (g : Graph) := (estimate s w g).cost

theorem cost_cons (s : Stats) (w : Weights) (n : Node) (g : Graph) :
    cost s w (n :: g) =
    (n.localCost s w (read (tabulate (Node.localCost s w) g))).cost + cost s w g := by
  simp [cost, estimate, tabulate]

theorem estimate_stats (s : Stats) (w : Weights) (g : Graph) (i : Nat) :
    (read (tabulate (Node.localCost s w) g) i).stats =
      read (tabulate (Node.planStats s) g) i :=
  tabulate_proj_eq_stats s Estimate.stats (Node.localCost s w) rfl (fun _ _ => rfl) g i

theorem estimate_rows (s : Stats) (w : Weights) (g : Graph) (i : Nat) (h : s.refine = none := by rfl) :
    (read (tabulate (Node.localCost s w) g) i).rows =
      read (tabulate (Node.cardinality s) g) i := by
  rw [Estimate.rows, estimate_stats, planStats_fallback s h]

end SummonDB.DAG
