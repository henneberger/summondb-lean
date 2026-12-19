import SummonDB.Search.Bounded

namespace SummonDB.DP

variable {α : Type}

/-! ### Per-step frontier measurements and completeness certificates via `DP.states` -/

/-- Per-pass frontier and memo measurements around a single-pass `DP.states` transition. -/
structure StepMetrics where
  /-- Frontier size entering this pass. -/
  inputStates : Nat
  /-- Number of generated alternatives before deduplication. -/
  generatedCandidates : Nat
  /-- Distinct states after memo deduplication (`(DP.states id [f] xs).length`), before trimming. -/
  dedupedStates : Nat
  /-- Duplicate states collapsed by memo deduplication (`inputStates + generatedCandidates - dedupedStates`). -/
  memoHits : Nat
  /-- Distinct states retained after trimming (`(DP.states trim [f] xs).length`). -/
  keptStates : Nat
  /-- Distinct states discarded by beam trimming (`dedupedStates - keptStates`). -/
  droppedStates : Nat
  /-- `true` iff the full deduplicated frontier fit without discarding any state. -/
  exact : Bool
  deriving DecidableEq, Repr

/-- Completeness, bound, and frontier-measurement certificate for a `DP.states` / `DP.solve` run. -/
structure Certificate where
  /-- Configured beam width (`none` means exact unbounded DP). -/
  width : Option Nat
  /-- Number of passes executed. -/
  stepsExecuted : Nat
  /-- Number of passes left unexecuted (`0` for a full run; `> 0` for a cancelled prefix). -/
  stepsRemaining : Nat
  /-- Frontier size at search entry (`1` for `[x]`). -/
  initialStates : Nat
  /-- Peak pre-trim deduplicated frontier size across all executed steps (`0` if no steps ran). -/
  maxPreTrimFrontier : Nat
  /-- Peak retained post-trim frontier size across initial and executed frontiers. -/
  maxKeptFrontier : Nat
  /-- Final frontier size (`frontier.length`). -/
  finalFrontier : Nat
  /-- Total candidate transitions evaluated across all executed steps. -/
  totalGenerated : Nat
  /-- Total memo deduplication hits across all executed steps. -/
  totalMemoHits : Nat
  /-- Total distinct states discarded by beam trimming across all executed steps. -/
  totalDropped : Nat
  /-- `true` iff all passes completed (`stepsRemaining = 0`) and zero distinct states were dropped. -/
  complete : Bool
  /-- Certified lower bound on the global optimum across all reachable states, if known. -/
  lowerBound : Option Nat
  /-- Per-pass frontier measurements in pass order. -/
  steps : List StepMetrics
  deriving DecidableEq, Repr

/-- Certified output wrapping the exact `DP.states` frontier and `DP.solve` incumbent. -/
structure RunResult (α : Type) where
  plan : α
  cost : Nat
  frontier : List α
  certificate : Certificate

def Certificate.absGap (incumbentCost : Nat) (cert : Certificate) : Option Nat :=
  DP.absGap incumbentCost cert.lowerBound

def Certificate.relativeGap (incumbentCost : Nat) (cert : Certificate) : RelativeGap :=
  RelativeGap.ofBounds incumbentCost cert.lowerBound

def RunResult.absGap (r : RunResult α) : Option Nat :=
  r.certificate.absGap r.cost

def RunResult.relativeGap (r : RunResult α) : RelativeGap :=
  r.certificate.relativeGap r.cost

end SummonDB.DP
