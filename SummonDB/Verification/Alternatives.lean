import SummonDB.Optimizer

namespace SummonDB.Verification
variable {α : Type}

/-- Small-plan oracle, without memoization, scoring or pruning. -/
def enumerate : List (α → List α) → α → List α
  | [], x => [x]
  | f :: fs, x => (x :: f x).flatMap (enumerate fs)

theorem enumerate_iff (fs : List (α → List α)) (x y : α) :
    y ∈ enumerate fs x ↔ DP.Reaches fs x y := by
  induction fs generalizing x with
  | nil => simp [enumerate, DP.Reaches]
  | cons f fs ih => simp [enumerate, List.flatMap_cons, ih, DP.Reaches]

open Optimizer

theorem exact_matches_enumeration {o : Optimizer} {q : OptimizationRequest}
    (r : OptimizationResult o q) (h : q.strategy = .exact) :
    let xs := enumerate (Candidate.steps o q r.input) (Candidate.initial o q r.input)
    r.selected ∈ xs ∧ ∀ y ∈ xs, r.cost ≤ y.price := by
  exact ⟨(enumerate_iff _ _ _).mpr r.reachable,
    fun y hy => r.optimal (r.exactComplete h) y ((enumerate_iff _ _ _).mp hy)⟩

end SummonDB.Verification
