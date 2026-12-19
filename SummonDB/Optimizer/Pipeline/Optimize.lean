import SummonDB.Optimizer.Result.Core

namespace SummonDB.Optimizer
open DAG

def optimize (o : Optimizer) (q : OptimizationRequest) : Option (OptimizationResult o q) :=
  (CertifiedPlan.check q.sources q.plan).map fun checked =>
    let p := checked.val
    let start := Candidate.initial o q p
    let stages := Candidate.steps o q p
    let score := fun x : Candidate o q p => x.price
    let w := q.strategy.width
    let run := DP.choose score stages start w
    { input := p, original := checked.property, selected := run.plan, certificate := run.certificate
      reachable := DP.choose_mem score stages start w
      noWorse := DP.choose_le score stages start w
      bound := by
        have h := DP.choose_lowerBound score stages start w
        rw [DP.choose_cost] at h
        exact h
      exactComplete := by
        intro h
        change (DP.choose score stages start q.strategy.width).certificate.complete
        rw [h]
        exact DP.choose_exact_complete _ _ _
      optimal := fun hc y hy => DP.choose_complete_optimal score stages start y w hc hy }

theorem optimize_isSome (o : Optimizer) (q : OptimizationRequest) :
    (o.optimize q).isSome = (q.plan.validate q.sources).isSome := by
  rw [optimize, ← CertifiedPlan.check_isSome]
  cases CertifiedPlan.check q.sources q.plan <;> rfl

end SummonDB.Optimizer
