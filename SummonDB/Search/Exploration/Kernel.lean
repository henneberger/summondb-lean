import SummonDB.Search.Pruning.Partition
import SummonDB.Search.Certificate.Metrics

namespace SummonDB.DP

variable {α : Type}

/-- Shared exploration kernel. Each expansion reports its distinct frontier and raw
    generation count, permitting both deterministic and finite-choice rules. -/
def traceKernel {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat)
    (lb : Option (List β → α → Nat)) :
    Nat → List β → List α → List α × List StepMetrics × BranchBound × Nat
  | _, [], xs => (xs, [], .noneDropped, 0)
  | 0, f :: fs, xs =>
    let remBound := match lb with
      | none => .unknown
      | some bound => xs.foldl (fun b s => b.meet (.atLeast (bound (f :: fs) s))) .noneDropped
    (xs, [], remBound, (f :: fs).length)
  | k + 1, f :: fs, xs =>
    let expansion := expand f xs
    let deduped := expansion.1
    let splitFrontier := partitionBeam c width deduped
    let kept := splitFrontier.1
    let dropped := splitFrontier.2
    let exact := dropped.isEmpty
    let m : StepMetrics := {
      inputStates := xs.length
      generatedCandidates := expansion.2
      dedupedStates := deduped.length
      memoHits := xs.length + expansion.2 - deduped.length
      keptStates := kept.length
      droppedStates := deduped.length - kept.length
      exact := exact
    }
    let stepBound : BranchBound :=
      if exact then .noneDropped
      else match lb with
        | none => .unknown
        | some bound => dropped.foldl (fun b s => b.meet (.atLeast (bound fs s))) .noneDropped
    let res := traceKernel expand c width lb k fs kept
    (res.1, m :: res.2.1, stepBound.meet res.2.2.1, res.2.2.2)

/-- Build a `Certificate` from a `traceKernel` output. -/
def Certificate.ofTrace (width : Option Nat) (initialStates incumbentCost : Nat)
    (frontier : List α) (steps : List StepMetrics) (branchBound : BranchBound)
    (stepsRemaining : Nat) : Certificate where
  width := width
  stepsExecuted := steps.length
  stepsRemaining := stepsRemaining
  initialStates := initialStates
  maxPreTrimFrontier := steps.foldl (fun acc m => max acc m.dedupedStates) 0
  maxKeptFrontier := steps.foldl (fun acc m => max acc m.keptStates) initialStates
  finalFrontier := frontier.length
  totalGenerated := steps.foldl (fun acc m => acc + m.generatedCandidates) 0
  totalMemoHits := steps.foldl (fun acc m => acc + m.memoHits) 0
  totalDropped := steps.foldl (fun acc m => acc + m.droppedStates) 0
  complete := decide (stepsRemaining = 0) && steps.all StepMetrics.exact
  lowerBound := branchBound.toLowerBound incumbentCost
  steps := steps

def finish (c : α → Nat) (x : α) (width : Option Nat)
    (res : List α × List StepMetrics × BranchBound × Nat) : RunResult α :=
  let chosen := pick c res.1 x
  {
    plan := chosen.2
    cost := chosen.1
    frontier := res.1
    certificate := Certificate.ofTrace width 1 chosen.1 res.1 res.2.1 res.2.2.1 res.2.2.2
  }

theorem traceKernel_complete_branchBound {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat)
    (lb : Option (List β → α → Nat))
    (k : Nat) (fs : List β) (xs : List α)
    (hrem : (traceKernel expand c width lb k fs xs).2.2.2 = 0)
    (hex : (traceKernel expand c width lb k fs xs).2.1.all StepMetrics.exact = true) :
    (traceKernel expand c width lb k fs xs).2.2.1 = .noneDropped := by
  induction k generalizing fs xs with
  | zero =>
    cases fs with
    | nil => rfl
    | cons f fs => simp [traceKernel, partitionBeam] at hrem
  | succ k ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simp only [traceKernel, partitionBeam, List.all_cons, Bool.and_eq_true] at hex hrem ⊢
      obtain ⟨h0, hrest⟩ := hex
      rw [if_pos h0, BranchBound.meet_noneDropped_left]
      exact ih fs _ hrem hrest

theorem traceKernel_incomplete_no_lb {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat)
    (k : Nat) (fs : List β) (xs : List α)
    (hinc : (traceKernel expand c width none k fs xs).2.2.2 ≠ 0 ∨
      (traceKernel expand c width none k fs xs).2.1.all StepMetrics.exact = false) :
    (traceKernel expand c width none k fs xs).2.2.1 = .unknown := by
  induction k generalizing fs xs with
  | zero =>
    cases fs with
    | nil => simp [traceKernel, partitionBeam] at hinc
    | cons f fs => rfl
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, partitionBeam] at hinc
    | cons f fs =>
      simp only [traceKernel, partitionBeam, List.all_cons] at hinc ⊢
      by_cases h0 : (width.elim [] (beamDropped c · (expand f xs).1)).isEmpty = true
      · rw [if_pos h0, BranchBound.meet_noneDropped_left]
        apply ih
        rcases hinc with hrem | hall
        · exact .inl hrem
        · rw [h0, Bool.true_and] at hall
          exact .inr hall
      · rw [if_neg h0, BranchBound.meet_unknown_left]

end SummonDB.DP
