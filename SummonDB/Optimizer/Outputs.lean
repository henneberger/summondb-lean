import SummonDB.Optimizer

namespace SummonDB
open DAG

namespace Optimizer

theorem outputs_correct (o : Optimizer) (m : MultiRoot) (w : Option Nat) :
    (o.outputs m w).Equivalent m ∧ (m.valid → (o.outputs m w).valid) :=
  path_correct o.passes m _ (optimize_mem _ _ _ _)

theorem outputs_le (o : Optimizer) (m : MultiRoot) (w : Option Nat) :
    o.objective (o.outputs m w) ≤ o.objective m :=
  optimize_le o.objective _ _ _

theorem outputs_optimal (o : Optimizer) (m u : MultiRoot)
    (h : DP.Path (o.passes.map MultiRoot.step) m u) :
    o.objective (o.outputs m) ≤ o.objective u :=
  optimal o.objective _ _ _ h

end Optimizer
end SummonDB
