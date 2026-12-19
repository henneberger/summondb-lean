import SummonDB.Search.Bounded
import SummonDB.Search.DAG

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

/-! ### Fold helpers for metrics and branch bounds -/

private theorem foldl_meet_le_of_mem {β : Type} (f : β → Nat) (xs : List β) (init : BranchBound)
    {s : β} (hs : s ∈ xs) :
    BranchBound.Le (xs.foldl (fun b a => b.meet (.atLeast (f a))) init) (.atLeast (f s)) := by
  induction xs generalizing init with
  | nil => cases hs
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hs with rfl | htl
    · have hbase : BranchBound.Le (init.meet (.atLeast (f s))) (.atLeast (f s)) :=
        BranchBound.meet_le_right_rel init (.atLeast (f s))
      have hfold : ∀ (ys : List β) (acc : BranchBound),
          BranchBound.Le (ys.foldl (fun b u => b.meet (.atLeast (f u))) acc) acc := by
        intro ys
        induction ys with
        | nil => intro acc; exact BranchBound.Le.refl acc
        | cons y ys ihy =>
          intro acc
          simp only [List.foldl_cons]
          exact BranchBound.Le.trans (ihy _) (BranchBound.meet_le_left_rel acc _)
      exact BranchBound.Le.trans (hfold tl _) hbase
    · exact ih _ htl

private theorem foldl_max_le_iff (f : StepMetrics → Nat) (xs : List StepMetrics) (init w : Nat) :
    xs.foldl (fun acc m => max acc (f m)) init ≤ w ↔ init ≤ w ∧ ∀ m ∈ xs, f m ≤ w := by
  induction xs generalizing init with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem foldl_add_eq_zero_iff (f : StepMetrics → Nat) (xs : List StepMetrics) (init : Nat) :
    xs.foldl (fun acc m => acc + f m) init = 0 ↔ init = 0 ∧ ∀ m ∈ xs, f m = 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons, ih, Nat.add_eq_zero_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-! ### Tracing the single `DP.states` transition -/

section Trace

variable [DecidableEq α] [Hashable α]

def partitionBeam (c : α → Nat) (width : Option Nat) (xs : List α) :=
  (width.elim id (beam c) xs, width.elim [] (beamDropped c · xs))

private def partitionBeamImpl (c : α → Nat) (width : Option Nat) (xs : List α) :=
  match width with
  | none => (xs, [])
  | some w =>
    let ranked := rankedByCost c xs
    ((ranked.take w).map Prod.snd, (ranked.drop w).map Prod.snd)

@[csimp] private theorem partitionBeam_eq : @partitionBeam = @partitionBeamImpl := by
  funext α c width xs
  cases width <;> rfl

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

def unaryStep (f : α → α) (xs : List α) := (states id [f] xs, xs.length)

abbrev tracePrefix := traceKernel (@unaryStep α _ _)

/-- Build a `Certificate` from a `tracePrefix` output. -/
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

/-- Run up to `maxSteps` passes of `DP.states` / `DP.solve` and return the incumbent, frontier,
    measured frontier sizes, and completeness/bound certificate. -/
def runPrefix (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat := none) (maxSteps : Nat := fs.length)
    (lb : Option (List (α → α) → α → Nat) := none) : RunResult α :=
  let res := traceKernel unaryStep c width lb maxSteps fs [x]
  finish c x width res

/-- Run the full schedule through `DP.states` / `DP.solve` with frontier measurements and a
    completeness/bound certificate. -/
def run (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat := none)
    (lb : Option (List (α → α) → α → Nat) := none) : RunResult α :=
  runPrefix c fs x width fs.length lb

/-! ### Exact equivalence with existing `DP.states` and `DP.solve` -/

theorem tracePrefix_frontier (c : α → Nat) (width : Option Nat)
    (lb : Option (List (α → α) → α → Nat))
    (k : Nat) (fs : List (α → α)) (xs : List α) :
    (traceKernel unaryStep c width lb k fs xs).1 = states (width.elim id (beam c)) (fs.take k) xs := by
  induction k generalizing fs xs with
  | zero =>
    cases fs <;> rfl
  | succ k ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simpa [traceKernel, unaryStep, partitionBeam, states, List.take] using ih fs ((width.elim id (beam c)) (states id [f] xs))

theorem tracePrefix_steps_length (c : α → Nat) (width : Option Nat)
    (lb : Option (List (α → α) → α → Nat))
    (k : Nat) (fs : List (α → α)) (xs : List α) :
    (traceKernel unaryStep c width lb k fs xs).2.1.length = min k fs.length := by
  induction k generalizing fs xs with
  | zero =>
    cases fs <;> simp [traceKernel, unaryStep, partitionBeam]
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, unaryStep, partitionBeam]
    | cons f fs =>
      simp only [traceKernel, unaryStep, partitionBeam, List.length_cons, ih]
      omega

theorem tracePrefix_remaining (c : α → Nat) (width : Option Nat)
    (lb : Option (List (α → α) → α → Nat))
    (k : Nat) (fs : List (α → α)) (xs : List α) :
    (traceKernel unaryStep c width lb k fs xs).2.2.2 = fs.length - k := by
  induction k generalizing fs xs with
  | zero =>
    cases fs <;> simp [traceKernel, unaryStep, partitionBeam]
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, unaryStep, partitionBeam]
    | cons f fs =>
      simp only [traceKernel, unaryStep, partitionBeam, ih, List.length_cons]
      omega

theorem tracePrefix_step_spec (c : α → Nat) (width : Option Nat)
    (lb : Option (List (α → α) → α → Nat))
    (k : Nat) (fs : List (α → α)) (xs : List α)
    (i : Nat) (hi : i < (traceKernel unaryStep c width lb k fs xs).2.1.length) :
    let m := (traceKernel unaryStep c width lb k fs xs).2.1[i]
    let enter := states (width.elim id (beam c)) (fs.take i) xs
    let f := fs[i]'(by rw [tracePrefix_steps_length] at hi; omega)
    let deduped := states id [f] enter
    let kept := states (width.elim id (beam c)) (fs.take (i + 1)) xs
    m.inputStates = enter.length ∧
    m.generatedCandidates = enter.length ∧
    m.dedupedStates = deduped.length ∧
    m.memoHits = 2 * enter.length - deduped.length ∧
    m.keptStates = kept.length ∧
    m.droppedStates = deduped.length - kept.length ∧
    (m.exact = true ↔ m.droppedStates = 0) ∧
    (∀ w, width = some w → (m.exact = true ↔ deduped.length ≤ w)) := by
  induction k generalizing fs xs i with
  | zero =>
    cases fs <;> simp [traceKernel, unaryStep, partitionBeam] at hi
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, unaryStep, partitionBeam] at hi
    | cons f fs =>
      cases i with
      | zero =>
        simp only [traceKernel, unaryStep, partitionBeam, List.getElem_cons_zero, List.take_zero, List.take_succ_cons, two_mul,
          states]
        refine ⟨trivial, trivial, trivial, trivial, rfl, rfl, ?_, ?_⟩
        · cases width with
          | none => simp
          | some w =>
            simp only [Option.elim_some, List.isEmpty_iff, beamDropped_eq_nil_iff, beam_length]
            omega
        · intro w hw
          subst hw
          simp only [Option.elim_some, List.isEmpty_iff, beamDropped_eq_nil_iff]
      | succ j =>
        have hj : j < (traceKernel unaryStep c width lb k fs ((width.elim id (beam c)) (states id [f] xs))).2.1.length := by
          simpa [traceKernel, unaryStep, partitionBeam] using hi
        simpa [traceKernel, unaryStep, partitionBeam, states, List.take_succ_cons] using
          ih fs ((width.elim id (beam c)) (states id [f] xs)) j hj

theorem tracePrefix_steps_exact_iff_beamFits (c : α → Nat) (w : Nat)
    (lb : Option (List (α → α) → α → Nat))
    (fs : List (α → α)) (xs : List α) :
    (traceKernel unaryStep c (some w) lb fs.length fs xs).2.1.all StepMetrics.exact = true ↔
      BeamFrontierFits c w fs xs := by
  induction fs generalizing xs with
  | nil => simp [traceKernel, unaryStep, partitionBeam, BeamFrontierFits]
  | cons f fs ih =>
    simp only [List.length_cons, traceKernel, unaryStep, partitionBeam, List.all_cons, Bool.and_eq_true,
      Option.elim_some, List.isEmpty_iff, beamDropped_eq_nil_iff, BeamFrontierFits]
    exact and_congr_right fun _ => ih (beam c w (states id [f] xs))

theorem tracePrefix_steps_exact_none (c : α → Nat)
    (lb : Option (List (α → α) → α → Nat))
    (k : Nat) (fs : List (α → α)) (xs : List α) :
    (traceKernel unaryStep c none lb k fs xs).2.1.all StepMetrics.exact = true := by
  induction k generalizing fs xs with
  | zero =>
    cases fs <;> simp [traceKernel, unaryStep, partitionBeam]
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, unaryStep, partitionBeam]
    | cons f fs =>
      simpa [traceKernel, unaryStep, partitionBeam] using ih fs (states id [f] xs)

omit [DecidableEq α] [Hashable α] in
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

omit [DecidableEq α] [Hashable α] in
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

theorem tracePrefix_bound_sound (c : α → Nat) (width : Option Nat)
    (lb : Option (List (α → α) → α → Nat))
    (hlb : ∀ bound, lb = some bound → AdmissibleBound c bound)
    (k : Nat) (fs : List (α → α)) (xs : List α)
    {x y : α} (hx : x ∈ xs) (hp : Path fs x y) :
    y ∈ (traceKernel unaryStep c width lb k fs xs).1 ∨
      BranchBound.Le (traceKernel unaryStep c width lb k fs xs).2.2.1 (.atLeast (c y)) := by
  induction k generalizing fs xs x with
  | zero =>
    cases fs with
    | nil =>
      change y = x at hp
      subst y
      exact .inl hx
    | cons f fs =>
      right
      simp only [traceKernel, unaryStep, partitionBeam]
      cases h : lb with
      | none => simp [BranchBound.Le]
      | some bound =>
        have hadm : bound (f :: fs) x ≤ c y := hlb bound h (f :: fs) x y hp
        exact BranchBound.Le.trans (foldl_meet_le_of_mem (bound (f :: fs)) xs .noneDropped hx) hadm
  | succ k ih =>
    cases fs with
    | nil =>
      change y = x at hp
      subst y
      exact .inl hx
    | cons f fs =>
      simp only [traceKernel, unaryStep, partitionBeam]
      have hstep : ∃ s ∈ states id [f] xs, Path fs s y := by
        rcases hp with hkeep | happly
        · exact ⟨x, (mem_unique _ _).mpr (List.mem_append_left _ hx), hkeep⟩
        · exact ⟨f x, (mem_unique _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hx)), happly⟩
      obtain ⟨s, hs_dedup, hs_path⟩ := hstep
      cases width with
      | none =>
        have hs_kept : s ∈ (Option.elim none id (beam c)) (states id [f] xs) := hs_dedup
        rcases ih fs _ hs_kept hs_path with hfront | hbound
        · exact .inl hfront
        · exact .inr (BranchBound.Le.trans (BranchBound.meet_le_right_rel _ _) hbound)
      | some w =>
        rcases beam_or_dropped c w (states id [f] xs) s hs_dedup with hs_kept | hs_drop
        · rcases ih fs _ hs_kept hs_path with hfront | hbound
          · exact .inl hfront
          · exact .inr (BranchBound.Le.trans (BranchBound.meet_le_right_rel _ _) hbound)
        · right
          have hne : (beamDropped c w (states id [f] xs)).isEmpty = false := by
            rw [List.isEmpty_eq_false_iff_exists_mem]
            exact ⟨s, hs_drop⟩
          simp only [Option.elim_some, hne, Bool.false_eq_true, ↓reduceIte]
          cases h : lb with
          | none =>
            rw [BranchBound.meet_unknown_left]
            simp [BranchBound.Le]
          | some bound =>
            have hadm : BranchBound.Le (.atLeast (bound fs s)) (.atLeast (c y)) :=
              hlb bound h fs s y hs_path
            have hstep_le :=
              BranchBound.Le.trans (foldl_meet_le_of_mem (bound fs) _ .noneDropped hs_drop) hadm
            exact BranchBound.Le.trans (BranchBound.meet_le_left_rel _ _) hstep_le

/-! ### Top-level `runPrefix` and `run` theorems -/

theorem runPrefix_frontier (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).frontier = states (width.elim id (beam c)) (fs.take k) [x] :=
  tracePrefix_frontier c width lb k fs [x]

theorem run_frontier (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat)) :
    (run c fs x width lb).frontier = states (width.elim id (beam c)) fs [x] := by
  simpa [run, List.take_length] using runPrefix_frontier c fs x width fs.length lb

theorem runPrefix_plan (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).plan = solve c (fs.take k) x width := by
  simp only [runPrefix, finish, solve, tracePrefix_frontier]

theorem run_plan (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat)) :
    (run c fs x width lb).plan = solve c fs x width := by
  simpa [run, List.take_length] using runPrefix_plan c fs x width fs.length lb

theorem runPrefix_cost (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).cost = c (runPrefix c fs x width k lb).plan :=
  (pick_spec c _ x).2.1

theorem run_cost (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat)) :
    (run c fs x width lb).cost = c (solve c fs x width) := by
  rw [run, runPrefix_cost, ← run, run_plan]

theorem runPrefix_mem (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    Path fs x (runPrefix c fs x width k lb).plan := by
  rw [runPrefix_plan]
  exact solve_prefix_mem c fs x width k

theorem runPrefix_le_input (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).cost ≤ c x := by
  rw [runPrefix_cost, runPrefix_plan]
  exact solve_le c (fs.take k) x width

theorem runPrefix_mono (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat))
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    (runPrefix c fs x width k₂ lb).cost ≤ (runPrefix c fs x width k₁ lb).cost := by
  rw [runPrefix_cost, runPrefix_cost, runPrefix_plan, runPrefix_plan]
  exact solve_prefix_mono c fs x width hk

theorem runPrefix_stepsExecuted (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).certificate.stepsExecuted = min k fs.length :=
  tracePrefix_steps_length c width lb k fs [x]

theorem runPrefix_stepsRemaining (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).certificate.stepsRemaining = fs.length - k :=
  tracePrefix_remaining c width lb k fs [x]

theorem runPrefix_finalFrontier (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).certificate.finalFrontier =
      (states (width.elim id (beam c)) (fs.take k) [x]).length := by
  unfold runPrefix finish Certificate.ofTrace
  simp [tracePrefix_frontier]

theorem runPrefix_frontier_nodup (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).frontier.Nodup := by
  rw [runPrefix_frontier]
  exact states_width_nodup c width (fs.take k) [x] (List.nodup_singleton x)

theorem runPrefix_totalDropped_zero_iff (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).certificate.totalDropped = 0 ↔
      (runPrefix c fs x width k lb).certificate.steps.all StepMetrics.exact = true := by
  unfold runPrefix finish Certificate.ofTrace
  simp only [foldl_add_eq_zero_iff, true_and, List.all_eq_true]
  constructor
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (tracePrefix_step_spec c width lb k fs [x] i hi).2.2.2.2.2.2.1.mpr (h _ hm)
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (tracePrefix_step_spec c width lb k fs [x] i hi).2.2.2.2.2.2.1.mp (h _ hm)

theorem run_complete_of_none (c : α → Nat) (fs : List (α → α)) (x : α)
    (lb : Option (List (α → α) → α → Nat)) :
    (run c fs x none lb).certificate.complete = true := by
  unfold run runPrefix finish Certificate.ofTrace
  simp [tracePrefix_remaining, tracePrefix_steps_exact_none]

theorem run_complete_iff_fits (c : α → Nat) (fs : List (α → α)) (x : α) (w : Nat)
    (lb : Option (List (α → α) → α → Nat)) :
    (run c fs x (some w) lb).certificate.complete = true ↔ ExactFrontierFits w fs [x] := by
  unfold run runPrefix finish Certificate.ofTrace
  simp only [Bool.and_eq_true, decide_eq_true_eq, tracePrefix_remaining, Nat.sub_self, true_and]
  exact (tracePrefix_steps_exact_iff_beamFits c w lb fs [x]).trans
    (beamFrontierFits_iff_exactFrontierFits c w fs [x])

theorem run_complete_iff_maxPreTrimFrontier_le (c : α → Nat) (fs : List (α → α)) (x : α) (w : Nat)
    (lb : Option (List (α → α) → α → Nat)) :
    (run c fs x (some w) lb).certificate.complete = true ↔
      (run c fs x (some w) lb).certificate.maxPreTrimFrontier ≤ w := by
  unfold run runPrefix finish Certificate.ofTrace
  simp only [Bool.and_eq_true, decide_eq_true_eq, tracePrefix_remaining, Nat.sub_self, true_and,
    foldl_max_le_iff, Nat.zero_le, List.all_eq_true]
  constructor
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hspec := tracePrefix_step_spec c (some w) lb fs.length fs [x] i hi
    rw [hspec.2.2.1]
    exact (hspec.2.2.2.2.2.2.2 w rfl).mp (h _ hm)
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hspec := tracePrefix_step_spec c (some w) lb fs.length fs [x] i hi
    have hle := h _ hm
    rw [hspec.2.2.1] at hle
    exact (hspec.2.2.2.2.2.2.2 w rfl).mpr hle

private theorem tracePrefix_eq_of_le (c : α → Nat) (width : Option Nat)
    (lb : Option (List (α → α) → α → Nat))
    (fs : List (α → α)) (k : Nat) (xs : List α) (hk : fs.length ≤ k) :
    traceKernel unaryStep c width lb k fs xs = traceKernel unaryStep c width lb fs.length fs xs := by
  induction fs generalizing k xs with
  | nil => simp [traceKernel, unaryStep, partitionBeam]
  | cons f fs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk ⊢
      simp only [traceKernel, unaryStep, partitionBeam, ih k' _ (by omega)]

theorem runPrefix_complete_iff (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat)) :
    (runPrefix c fs x width k lb).certificate.complete = true ↔
      fs.length ≤ k ∧ width.elim True (fun w => ExactFrontierFits w fs [x]) := by
  unfold runPrefix finish Certificate.ofTrace
  simp only [Bool.and_eq_true, decide_eq_true_eq, tracePrefix_remaining, Nat.sub_eq_zero_iff_le]
  constructor
  · rintro ⟨hk, hex⟩
    refine ⟨hk, ?_⟩
    cases width with
    | none => trivial
    | some w =>
      rw [tracePrefix_eq_of_le c (some w) lb fs k [x] hk] at hex
      exact (beamFrontierFits_iff_exactFrontierFits c w fs [x]).mp
        ((tracePrefix_steps_exact_iff_beamFits c w lb fs [x]).mp hex)
  · rintro ⟨hk, hfit⟩
    refine ⟨hk, ?_⟩
    cases width with
    | none => exact tracePrefix_steps_exact_none c lb k fs [x]
    | some w =>
      rw [tracePrefix_eq_of_le c (some w) lb fs k [x] hk]
      exact (tracePrefix_steps_exact_iff_beamFits c w lb fs [x]).mpr
        ((beamFrontierFits_iff_exactFrontierFits c w fs [x]).mpr hfit)

theorem run_complete_exact_states (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat))
    (hc : (run c fs x width lb).certificate.complete = true) (y : α) :
    y ∈ (run c fs x width lb).frontier ↔ y ∈ states id fs [x] := by
  rw [run_frontier]
  cases width with
  | none => rfl
  | some w =>
    exact states_beam_mem_iff_of_fits c w fs [x] ((run_complete_iff_fits c fs x w lb).mp hc) y

theorem run_complete_perm_exact (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat))
    (hc : (run c fs x width lb).certificate.complete = true) :
    List.Perm (run c fs x width lb).frontier (states id fs [x]) := by
  rw [run_frontier]
  cases width with
  | none => exact List.Perm.refl _
  | some w =>
    exact states_beam_perm_of_fits c w fs [x] (List.nodup_singleton x)
      ((run_complete_iff_fits c fs x w lb).mp hc)

theorem run_complete_optimal (c : α → Nat) (fs : List (α → α)) (x y : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat))
    (hc : (run c fs x width lb).certificate.complete = true) (hp : Path fs x y) :
    (run c fs x width lb).cost ≤ c y := by
  rw [run_cost]
  cases width with
  | none => exact optimal c fs x y hp
  | some w => exact solve_optimal_of_fits c w fs x y ((run_complete_iff_fits c fs x w lb).mp hc) hp

theorem run_complete_eq_exact_cost (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (lb : Option (List (α → α) → α → Nat))
    (hc : (run c fs x width lb).certificate.complete = true) :
    c (solve c fs x width) = c (solve c fs x none) := by
  cases width with
  | none => rfl
  | some w =>
    exact solve_cost_eq_exact_of_fits c w fs x ((run_complete_iff_fits c fs x w lb).mp hc)

theorem runPrefix_complete_lowerBound (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat))
    (hc : (runPrefix c fs x width k lb).certificate.complete = true) :
    (runPrefix c fs x width k lb).certificate.lowerBound = some (runPrefix c fs x width k lb).cost ∧
    (runPrefix c fs x width k lb).absGap = some 0 ∧
    (runPrefix c fs x width k lb).relativeGap = .exact := by
  unfold runPrefix finish Certificate.ofTrace at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hbb := traceKernel_complete_branchBound unaryStep c width lb k fs [x] hc.1 hc.2
  have hlo : (runPrefix c fs x width k lb).certificate.lowerBound =
      some (runPrefix c fs x width k lb).cost := by
    unfold runPrefix finish Certificate.ofTrace
    simp [hbb, BranchBound.toLowerBound]
  refine ⟨hlo, ?_, ?_⟩
  · simp [RunResult.absGap, Certificate.absGap, hlo, absGap]
  · simp [RunResult.relativeGap, Certificate.relativeGap, hlo, RelativeGap.ofBounds_exact]

theorem runPrefix_incomplete_no_lb_unknown (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat)
    (hinc : (runPrefix c fs x width k none).certificate.complete = false) :
    (runPrefix c fs x width k none).certificate.lowerBound = none ∧
    (runPrefix c fs x width k none).absGap = none ∧
    (runPrefix c fs x width k none).relativeGap = .unknown := by
  unfold runPrefix finish Certificate.ofTrace at hinc
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hinc
  have hbb := traceKernel_incomplete_no_lb unaryStep c width k fs [x] hinc
  have hlo : (runPrefix c fs x width k none).certificate.lowerBound = none := by
    unfold runPrefix finish Certificate.ofTrace
    simp [hbb, BranchBound.toLowerBound]
  refine ⟨hlo, ?_, ?_⟩
  · simp [RunResult.absGap, Certificate.absGap, hlo, absGap]
  · simp [RunResult.relativeGap, Certificate.relativeGap, hlo, RelativeGap.ofBounds_none]

/-- Soundness of certified lower bounds: whenever `lb` is admissible (or `none`) and a lower bound
    `lo` is reported, every reachable state `y` in the full schedule `fs` has cost at least `lo`. -/
theorem runPrefix_lowerBound_sound (c : α → Nat) (fs : List (α → α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (List (α → α) → α → Nat))
    (hlb : ∀ bound, lb = some bound → AdmissibleBound c bound)
    {lo : Nat} (hlo : (runPrefix c fs x width k lb).certificate.lowerBound = some lo) :
    ∀ y, Path fs x y → lo ≤ c y := by
  intro y hp
  have hspec := pick_spec c (traceKernel unaryStep c width lb k fs [x]).1 x
  have hlo' : (traceKernel unaryStep c width lb k fs [x]).2.2.1.toLowerBound
      (pick c (traceKernel unaryStep c width lb k fs [x]).1 x).1 = some lo := hlo
  rcases tracePrefix_bound_sound c width lb hlb k fs [x] (by simp) hp with hfront | hle
  · have h1 : lo ≤ (pick c (traceKernel unaryStep c width lb k fs [x]).1 x).1 :=
      BranchBound.toLowerBound_le_incumbent hlo'
    have h2 : (pick c (traceKernel unaryStep c width lb k fs [x]).1 x).1 ≤ c y := by
      rw [hspec.2.1]
      exact hspec.2.2 y (List.mem_cons_of_mem _ hfront)
    exact Nat.le_trans h1 h2
  · exact BranchBound.toLowerBound_le_of_le hlo' hle

end Trace

end SummonDB.DP

/-! ### DAG-level certified search over `Pass` schedules -/

namespace SummonDB.DAG

/-- Execute up to `maxSteps` passes on DAG `g` via the single `DP.states` / `DP.solve` engine,
    returning frontier measurements and a completeness/bound certificate. -/
def searchPrefix (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat := none) (maxSteps : Nat := rs.length)
    (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat) := none) : DP.RunResult MultiRoot :=
  DP.runPrefix c (rs.map MultiRoot.step) g width maxSteps lb

/-- Execute the full pass schedule `rs` on DAG `g` with frontier measurements and a completeness
    certificate via `DP.states` / `DP.solve`. -/
def search (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat := none)
    (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat) := none) : DP.RunResult MultiRoot :=
  DP.run c (rs.map MultiRoot.step) g width lb

theorem searchPrefix_plan_eq_solve (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    (searchPrefix c g rs width k lb).plan = DP.solve c ((rs.take k).map MultiRoot.step) g width := by
  unfold searchPrefix
  rw [DP.runPrefix_plan, List.map_take]

theorem search_plan_eq_solve (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    (search c g rs width lb).plan = DP.solve c (rs.map MultiRoot.step) g width :=
  DP.run_plan c (rs.map MultiRoot.step) g width lb

theorem search_reachable (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    Reachable rs g (search c g rs width lb).plan :=
  DP.runPrefix_mem c (rs.map MultiRoot.step) g width (rs.map MultiRoot.step).length lb

theorem search_sound (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (db : DB) : MultiRoot.eval db (search c g rs width lb).plan = MultiRoot.eval db g :=
  (path_correct rs g _ (search_reachable c g rs width lb)).1 db

theorem search_valid (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hg : MultiRoot.valid g) : MultiRoot.valid (search c g rs width lb).plan :=
  (path_correct rs g _ (search_reachable c g rs width lb)).2 hg

theorem search_le_input (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    c (search c g rs width lb).plan ≤ c g := by
  have := DP.runPrefix_le_input c (rs.map MultiRoot.step) g width (rs.map MultiRoot.step).length lb
  rwa [DP.runPrefix_cost] at this

theorem search_complete_iff_fits (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Nat)
    (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    (search c g rs (some w) lb).certificate.complete = true ↔
      DP.ExactFrontierFits w (rs.map MultiRoot.step) [g] :=
  DP.run_complete_iff_fits c (rs.map MultiRoot.step) g w lb

theorem searchPrefix_reachable (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    Reachable rs g (searchPrefix c g rs width k lb).plan :=
  DP.runPrefix_mem c (rs.map MultiRoot.step) g width k lb

theorem searchPrefix_sound (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (db : DB) : MultiRoot.eval db (searchPrefix c g rs width k lb).plan = MultiRoot.eval db g :=
  (path_correct rs g _ (searchPrefix_reachable c g rs width k lb)).1 db

theorem searchPrefix_valid (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hg : MultiRoot.valid g) : MultiRoot.valid (searchPrefix c g rs width k lb).plan :=
  (path_correct rs g _ (searchPrefix_reachable c g rs width k lb)).2 hg

theorem searchPrefix_le_input (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat)) :
    c (searchPrefix c g rs width k lb).plan ≤ c g := by
  have := DP.runPrefix_le_input c (rs.map MultiRoot.step) g width k lb
  rwa [DP.runPrefix_cost] at this

theorem searchPrefix_mono (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    c (searchPrefix c g rs width k₂ lb).plan ≤ c (searchPrefix c g rs width k₁ lb).plan := by
  have := DP.runPrefix_mono c (rs.map MultiRoot.step) g width lb hk
  rwa [DP.runPrefix_cost, DP.runPrefix_cost] at this

theorem search_complete_optimal (c : MultiRoot → Nat) (g u : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hc : (search c g rs width lb).certificate.complete = true) (h : Reachable rs g u) :
    c (search c g rs width lb).plan ≤ c u := by
  have := DP.run_complete_optimal c (rs.map MultiRoot.step) g u width lb hc h
  rwa [DP.run_cost, ← search_plan_eq_solve c g rs width lb] at this

theorem search_complete_eq_exact_cost (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hc : (search c g rs width lb).certificate.complete = true) :
    c (DP.solve c (rs.map MultiRoot.step) g width) = c (DP.solve c (rs.map MultiRoot.step) g none) :=
  DP.run_complete_eq_exact_cost c (rs.map MultiRoot.step) g width lb hc

theorem search_fits_eq_exact_cost (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass) (w : Nat)
    (hfit : DP.ExactFrontierFits w (rs.map MultiRoot.step) [g]) :
    c (DP.solve c (rs.map MultiRoot.step) g (some w)) = c (DP.solve c (rs.map MultiRoot.step) g none) :=
  DP.solve_cost_eq_exact_of_fits c w (rs.map MultiRoot.step) g hfit

theorem searchPrefix_lowerBound_sound (c : MultiRoot → Nat) (g : MultiRoot) (rs : List Pass)
    (width : Option Nat) (k : Nat) (lb : Option (List (MultiRoot → MultiRoot) → MultiRoot → Nat))
    (hlb : ∀ bound, lb = some bound → DP.AdmissibleBound c bound)
    {lo : Nat} (hlo : (searchPrefix c g rs width k lb).certificate.lowerBound = some lo) :
    ∀ u, Reachable rs g u → lo ≤ c u :=
  DP.runPrefix_lowerBound_sound c (rs.map MultiRoot.step) g width k lb hlb hlo

end SummonDB.DAG
