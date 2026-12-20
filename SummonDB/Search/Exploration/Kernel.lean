import SummonDB.Search.Pruning.Partition
import SummonDB.Search.Certificate.Metrics

namespace SummonDB.DP

variable {α : Type}

/-- Lower bound over branches dropped on a single beam-trimming step. -/
def evalStepBound {β : Type} (lb : Option (List β → α → Nat))
    (exact : Bool) (rem : List β) (dropped : List α) : BranchBound :=
  if exact then .noneDropped
  else match lb with
    | none => .unknown
    | some bound => dropped.foldl (fun b s => b.meet (.atLeast (bound rem s))) .noneDropped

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
      scoreCalls := width.elim 0 (fun _ => deduped.length)
      exact := exact
    }
    let stepBound := evalStepBound lb exact fs dropped
    let res := traceKernel expand c width lb k fs kept
    (res.1, m :: res.2.1, stepBound.meet res.2.2.1, res.2.2.2)

/-- Build a `Certificate` from a `traceKernel` output. -/
def Certificate.ofTrace (width : Option Nat) (initialStates incumbentCost : Nat)
    (frontier : List α) (steps : List StepMetrics) (branchBound : BranchBound)
    (stepsRemaining : Nat)
    (discardedBound : BranchBound := branchBound)
    (pendingBound : BranchBound := if stepsRemaining = 0 then .noneDropped else branchBound) :
    Certificate where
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
  totalScoreCalls := steps.foldl (fun acc m => acc + m.scoreCalls) 0 + (1 + frontier.length)
  pendingBranches := if stepsRemaining = 0 then 0 else frontier.length
  discardedBound := discardedBound
  pendingBound := pendingBound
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
      simp only [traceKernel, evalStepBound, partitionBeam, List.all_cons, Bool.and_eq_true] at hex hrem ⊢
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
      simp only [traceKernel, evalStepBound, partitionBeam, List.all_cons] at hinc ⊢
      by_cases h0 : (width.elim [] (beamDropped c · (expand f xs).1)).isEmpty = true
      · rw [if_pos h0, BranchBound.meet_noneDropped_left]
        apply ih
        rcases hinc with hrem | hall
        · exact .inl hrem
        · rw [h0, Bool.true_and] at hall
          exact .inr hall
      · rw [if_neg h0, BranchBound.meet_unknown_left]

/-! ### Resumable budget checkpoint over the same exploration kernel -/

/-- Lower bound over currently pending branches `(rem, xs)`. -/
def evalPendingBound {β : Type} (lb : Option (List β → α → Nat))
    (rem : List β) (xs : List α) : BranchBound :=
  match rem with
  | [] => .noneDropped
  | _ :: _ =>
    match lb with
    | none => .unknown
    | some bound => xs.foldl (fun b s => b.meet (.atLeast (bound rem s))) .noneDropped

/-- Resumable checkpoint state of the shared exploration kernel, tracking discarded
    and pending branches separately. -/
structure KernelState (α β : Type) where
  frontier : List α
  remaining : List β
  steps : List StepMetrics
  discardedBound : BranchBound
  pendingBound : BranchBound

namespace KernelState

def init {β : Type} (lb : Option (List β → α → Nat))
    (fs : List β) (xs : List α) : KernelState α β where
  frontier := xs
  remaining := fs
  steps := []
  discardedBound := .noneDropped
  pendingBound := evalPendingBound lb fs xs

def branchBound {β : Type} (st : KernelState α β) : BranchBound :=
  st.discardedBound.meet st.pendingBound

def pendingBranches {β : Type} (st : KernelState α β) : Nat :=
  if st.remaining.isEmpty then 0 else st.frontier.length

def finish {β : Type} (c : α → Nat) (x : α) (width : Option Nat)
    (st : KernelState α β) : RunResult α :=
  let chosen := pick c st.frontier x
  {
    plan := chosen.2
    cost := chosen.1
    frontier := st.frontier
    certificate := Certificate.ofTrace width 1 chosen.1 st.frontier st.steps
      st.branchBound st.remaining.length st.discardedBound st.pendingBound
  }

end KernelState

/-- Advance a `KernelState` by up to `k` scheduled stages, returning a resumable checkpoint. -/
def resumeKernel {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat)
    (lb : Option (List β → α → Nat)) :
    Nat → KernelState α β → KernelState α β
  | 0, st => st
  | k + 1, st =>
    match st.remaining with
    | [] => st
    | f :: fs =>
      let expansion := expand f st.frontier
      let deduped := expansion.1
      let splitFrontier := partitionBeam c width deduped
      let kept := splitFrontier.1
      let dropped := splitFrontier.2
      let exact := dropped.isEmpty
      let m : StepMetrics := {
        inputStates := st.frontier.length
        generatedCandidates := expansion.2
        dedupedStates := deduped.length
        memoHits := st.frontier.length + expansion.2 - deduped.length
        keptStates := kept.length
        droppedStates := deduped.length - kept.length
        scoreCalls := width.elim 0 (fun _ => deduped.length)
        exact := exact
      }
      let stepBound := evalStepBound lb exact fs dropped
      let next : KernelState α β := {
        frontier := kept
        remaining := fs
        steps := st.steps ++ [m]
        discardedBound := st.discardedBound.meet stepBound
        pendingBound := evalPendingBound lb fs kept
      }
      resumeKernel expand c width lb k next

theorem resumeKernel_zero {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat) (lb : Option (List β → α → Nat))
    (st : KernelState α β) :
    resumeKernel expand c width lb 0 st = st := rfl

theorem resumeKernel_nil {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat) (lb : Option (List β → α → Nat))
    (k : Nat) (st : KernelState α β) (h : st.remaining = []) :
    resumeKernel expand c width lb k st = st := by
  cases k with
  | zero => rfl
  | succ k => simp [resumeKernel, h]

/-- Resuming from a `k₁`-step checkpoint for `k₂` more steps is identical to an
    uninterrupted `(k₁ + k₂)`-step run. -/
theorem resumeKernel_add {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat) (lb : Option (List β → α → Nat))
    (k₁ k₂ : Nat) (st : KernelState α β) :
    resumeKernel expand c width lb (k₁ + k₂) st =
      resumeKernel expand c width lb k₂ (resumeKernel expand c width lb k₁ st) := by
  induction k₁ generalizing st with
  | zero => simp [resumeKernel]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    cases h : st.remaining with
    | nil =>
      rw [resumeKernel_nil _ _ _ _ _ _ h, resumeKernel_nil _ _ _ _ _ _ h,
        resumeKernel_nil _ _ _ _ _ _ h]
    | cons f fs =>
      simp only [resumeKernel, h]
      exact ih _

theorem resumeKernel_remaining {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat) (lb : Option (List β → α → Nat))
    (k : Nat) (st : KernelState α β) :
    (resumeKernel expand c width lb k st).remaining = st.remaining.drop k := by
  induction k generalizing st with
  | zero => simp [resumeKernel]
  | succ k ih =>
    cases h : st.remaining with
    | nil => simp [resumeKernel, h]
    | cons f fs =>
      simp only [resumeKernel, h, List.drop_succ_cons]
      exact ih _

theorem resumeKernel_steps_length {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat) (lb : Option (List β → α → Nat))
    (k : Nat) (st : KernelState α β) :
    (resumeKernel expand c width lb k st).steps.length =
      st.steps.length + min k st.remaining.length := by
  induction k generalizing st with
  | zero => simp [resumeKernel]
  | succ k ih =>
    cases h : st.remaining with
    | nil => simp [resumeKernel, h]
    | cons f fs =>
      simp only [resumeKernel, h, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem resumeKernel_eq_traceKernel_aux {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat) (lb : Option (List β → α → Nat))
    (k : Nat) (fs : List β) (xs : List α)
    (accSteps : List StepMetrics) (accDisc : BranchBound) :
    let st : KernelState α β := ⟨xs, fs, accSteps, accDisc, evalPendingBound lb fs xs⟩
    let r := resumeKernel expand c width lb k st
    let t := traceKernel expand c width lb k fs xs
    r.frontier = t.1 ∧
    r.steps = accSteps ++ t.2.1 ∧
    r.branchBound = accDisc.meet t.2.2.1 ∧
    r.remaining.length = t.2.2.2 := by
  induction k generalizing fs xs accSteps accDisc with
  | zero =>
    cases fs with
    | nil =>
      simp [resumeKernel, traceKernel, KernelState.branchBound, evalPendingBound,
        BranchBound.meet_noneDropped_right]
    | cons f fs =>
      cases lb <;> simp [resumeKernel, traceKernel, KernelState.branchBound, evalPendingBound]
  | succ k ih =>
    cases fs with
    | nil =>
      simp [resumeKernel, traceKernel, KernelState.branchBound, evalPendingBound,
        BranchBound.meet_noneDropped_right]
    | cons f fs =>
      simp only [resumeKernel, traceKernel]
      have h := ih fs (partitionBeam c width (expand f xs).1).1
        (accSteps ++ [{
          inputStates := xs.length
          generatedCandidates := (expand f xs).2
          dedupedStates := (expand f xs).1.length
          memoHits := xs.length + (expand f xs).2 - (expand f xs).1.length
          keptStates := (partitionBeam c width (expand f xs).1).1.length
          droppedStates := (expand f xs).1.length - (partitionBeam c width (expand f xs).1).1.length
          scoreCalls := width.elim 0 (fun _ => (expand f xs).1.length)
          exact := (partitionBeam c width (expand f xs).1).2.isEmpty
        }])
        (accDisc.meet (evalStepBound lb (partitionBeam c width (expand f xs).1).2.isEmpty fs
          (partitionBeam c width (expand f xs).1).2))
      obtain ⟨hf, hs, hb, hr⟩ := h
      refine ⟨hf, ?_, ?_, hr⟩
      · simpa [List.append_assoc] using hs
      · rw [hb, BranchBound.meet_assoc]

/-- `resumeKernel` from `KernelState.init` agrees identically with `traceKernel`. -/
theorem resumeKernel_eq_traceKernel {β : Type} (expand : β → List α → List α × Nat)
    (c : α → Nat) (width : Option Nat) (lb : Option (List β → α → Nat))
    (k : Nat) (fs : List β) (xs : List α) :
    let r := resumeKernel expand c width lb k (.init lb fs xs)
    let t := traceKernel expand c width lb k fs xs
    r.frontier = t.1 ∧
    r.steps = t.2.1 ∧
    r.branchBound = t.2.2.1 ∧
    r.remaining.length = t.2.2.2 := by
  simpa [KernelState.init, BranchBound.meet_noneDropped_left] using
    resumeKernel_eq_traceKernel_aux expand c width lb k fs xs [] .noneDropped

theorem resumeKernel_eq_of_score_eq {β : Type} (expand : β → List α → List α × Nat)
    {c₁ c₂ : α → Nat} (h : ∀ a, c₁ a = c₂ a) (width : Option Nat)
    (lb : Option (List β → α → Nat)) (k : Nat) (st : KernelState α β) :
    resumeKernel expand c₁ width lb k st = resumeKernel expand c₂ width lb k st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    cases hr : st.remaining with
    | nil => simp [resumeKernel, hr]
    | cons f fs =>
      simp only [resumeKernel, hr]
      have hp : partitionBeam c₁ width (expand f st.frontier).1 =
          partitionBeam c₂ width (expand f st.frontier).1 := by
        cases width with
        | none => rfl
        | some w =>
          simp [partitionBeam, beam_eq_of_score_eq h, beamDropped_eq_of_score_eq h]
      rw [hp]
      exact ih _

end SummonDB.DP
