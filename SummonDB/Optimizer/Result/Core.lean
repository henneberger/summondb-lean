import SummonDB.Optimizer.Pipeline.Candidate

namespace SummonDB
open DAG Optimizer

structure OptimizationResult (o : Optimizer) (q : OptimizationRequest) where
  input : CertifiedPlan q.sources
  original : input.dag = q.plan
  selected : Candidate o q input
  certificate : DP.Certificate
  reachable : DP.Reaches (Candidate.steps o q input) (Candidate.initial o q input) selected
  noWorse : selected.price ≤ (Candidate.initial o q input).price
  bound : certificate.lowerBound = if certificate.complete then some selected.price else none
  exactComplete : q.strategy = .exact → certificate.complete
  optimal : certificate.complete → ∀ y,
    DP.Reaches (Candidate.steps o q input) (Candidate.initial o q input) y → selected.price ≤ y.price

namespace OptimizationResult
variable {o : Optimizer} {q : OptimizationRequest} (r : OptimizationResult o q)

def plan := r.selected.logical.output.dag
def policy := r.selected.policy
def resources := r.selected.resources
def cost := r.selected.price

/-- A lookup reuses the selected candidate's cache, including after logical rewrites. -/
def statsAt (i : Nat) := (read r.selected.estimates.entries i).stats

theorem statsAt_eq (i : Nat) :
    r.statsAt i = read (tabulate (Node.planStats o.stats) r.plan.graph) i := by
  rw [statsAt, r.selected.estimates.correct, Cost.resourceEstimate_stats]
  rfl

theorem sound : Refines (fun db => db.Conforms q.sources) .bag r.plan q.plan := by
  rw [← r.original]
  exact r.selected.logical.preserves

/-- Retain the selected logical and physical plans, with no rows or stale estimates. -/
def preparedPlan (binding : Option Cell := none) : PreparedPlan q.sources :=
  ⟨q.plan, r.plan, r.sound, binding, q.disabled, o.registry.rules.map (·.id), r.policy⟩

theorem valid : r.plan.valid := r.selected.logical.output.valid

theorem typed : r.plan.validate q.sources = q.plan.validate q.sources := by
  rw [← r.original, r.input.typed, plan, r.selected.logical.output.typed, r.selected.logical.schemaEq]

theorem priced : r.cost = o.objective r.plan r.policy := r.selected.price_correct

theorem cost_le : r.cost ≤ o.objective q.plan := by
  have h := r.noWorse
  rw [← r.original]
  exact h.trans (Candidate.prepare_price_le_default o q (Alternative.identity r.input) _)

theorem lowerBound_sound {n : Nat} (h : r.certificate.lowerBound = some n)
    (y : Candidate o q r.input)
    (hy : DP.Reaches (Candidate.steps o q r.input) (Candidate.initial o q r.input) y) :
    n ≤ o.objective y.logical.output.dag y.policy := by
  rw [r.bound] at h
  split at h
  · next hc =>
    cases h
    exact (r.optimal hc y hy).trans_eq y.price_correct
  · contradiction

theorem exact_minimum (h : q.strategy = .exact) (y : Candidate o q r.input)
    (hy : DP.Reaches (Candidate.steps o q r.input) (Candidate.initial o q r.input) y) :
    r.cost ≤ o.objective y.logical.output.dag y.policy :=
  (r.optimal (r.exactComplete h) y hy).trans_eq y.price_correct

end OptimizationResult
end SummonDB
