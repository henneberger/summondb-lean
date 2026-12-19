import SummonDB.Cost.Accounting
import SummonDB.Cost.Objectives

namespace SummonDB.Cost

open DAG

/-- Accounting mode selecting how a DAG is aggregated into a `ResourceVector`. -/
inductive AccountingMode where
  | allNodes
  | serial
  | shared (overhead : SharingOverhead := {})
  | parallel
  deriving Repr, DecidableEq

/-- Aggregate a DAG's resource profile under `mode`. -/
def planResources (mode : AccountingMode) (s : Stats) (w : Weights := {})
    (sz : RowSizing := {}) (g : Graph) : ResourceVector :=
  match mode with
  | .allNodes => dagAllResources s w sz g
  | .serial => serialResources s w sz g
  | .shared ov => sharedResources s w sz ov g
  | .parallel => parallelResources s w sz g

/-- Apply optional memory-grant spill modeling and DOP parallelism adjustment to a plan's resources. -/
def planResourcesWithEnv (mode : AccountingMode) (s : Stats) (w : Weights := {})
    (sz : RowSizing := {}) (grant : Option MemoryGrant := none)
    (dop : Option DOPConfig := none) (g : Graph) : ResourceVector :=
  let base := planResources mode s w sz g
  let afterDop := match dop with | none => base | some cfg => applyDOP cfg base
  match grant with | none => afterDop | some mg => applyMemoryGrant mg afterDop

/-- Generalized weighted scalar score supporting global aggregates (`fs`) while preserving
    exact compatibility with `DAG.score` under `.allNodes` and `ResourceWeights.legacy`. -/
def weightedScore (mode : AccountingMode) (s : Stats) (w : Weights := {})
    (sz : RowSizing := {}) (rw : ResourceWeights := .legacy)
    (fs : List Aggregate := []) (g : Graph) : Nat :=
  rw.price (planResources mode s w sz (if fs.isEmpty then g else globalAggregate fs g))

/-- Exact compatibility with existing default `DAG.score` API. -/
theorem weightedScore_legacy_eq_score (s : Stats) (w : Weights) (sz : RowSizing)
    (fs : List Aggregate) (g : Graph) :
    weightedScore .allNodes s w sz .legacy fs g = DAG.score s w fs g := by
  simp only [weightedScore, planResources, ResourceWeights.price_legacy,
    dagAllResources_work_eq_cost, DAG.score]

theorem weightedScore_mono_resourceWeights (mode : AccountingMode) (s : Stats) (w : Weights)
    (sz : RowSizing) {rw₁ rw₂ : ResourceWeights} (h : rw₁ ≤ rw₂)
    (fs : List Aggregate) (g : Graph) :
    weightedScore mode s w sz rw₁ fs g ≤ weightedScore mode s w sz rw₂ fs g :=
  ResourceWeights.price_mono_weights h _

theorem weightedScore_sharedBase_le_serial (s : Stats) (w : Weights) (sz : RowSizing)
    (rw : ResourceWeights) (fs : List Aggregate) (g : Graph) :
    weightedScore (.shared .zero) s w sz rw fs g ≤ weightedScore .serial s w sz rw fs g :=
  ResourceWeights.price_mono_resource rw (sharedBase_le_serial s w sz _)

theorem weightedScore_allNodes_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (rw : ResourceWeights) (fs : List Aggregate) (g : Graph) :
    weightedScore .allNodes s w₁ sz rw fs g ≤ weightedScore .allNodes s w₂ sz rw fs g :=
  ResourceWeights.price_mono_resource rw (dagAllResources_mono_weights s hw sz _)

theorem weightedScore_serial_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (rw : ResourceWeights) (fs : List Aggregate) (g : Graph) :
    weightedScore .serial s w₁ sz rw fs g ≤ weightedScore .serial s w₂ sz rw fs g :=
  ResourceWeights.price_mono_resource rw (serialResources_mono_weights s hw sz _)

theorem weightedScore_shared_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (ov : SharingOverhead) (rw : ResourceWeights)
    (fs : List Aggregate) (g : Graph) :
    weightedScore (.shared ov) s w₁ sz rw fs g ≤ weightedScore (.shared ov) s w₂ sz rw fs g :=
  ResourceWeights.price_mono_resource rw (sharedResources_mono_weights s hw sz ov _)

/-- Resource constraints defining feasible execution plans. -/
structure ResourceBudget where
  maxWork : Option Nat := none
  maxBytes : Option Nat := none
  maxPeakMemory : Option Nat := none
  maxSpillBytes : Option Nat := none
  maxLatency : Option Nat := none
  maxStartup : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

private def checkBound (limit : Option Nat) (val : Nat) : Bool :=
  match limit with
  | none => true
  | some hi => decide (val ≤ hi)

private theorem checkBound_antitone (limit : Option Nat) {a b : Nat} (hle : a ≤ b)
    (hb : checkBound limit b = true) : checkBound limit a = true := by
  cases limit with
  | none => rfl
  | some hi =>
    simp only [checkBound, decide_eq_true_eq] at hb ⊢
    exact Nat.le_trans hle hb

/-- True iff `r` satisfies every active constraint in `b`. -/
def ResourceBudget.satisfies (b : ResourceBudget) (r : ResourceVector) : Bool :=
  checkBound b.maxWork r.work &&
  checkBound b.maxBytes r.bytes &&
  checkBound b.maxPeakMemory r.peakMemory &&
  checkBound b.maxSpillBytes r.spillBytes &&
  checkBound b.maxLatency r.latency &&
  checkBound b.maxStartup r.startup

/-- Feasibility is downward-closed under Pareto dominance. -/
theorem ResourceBudget.satisfies_antitone (b : ResourceBudget) {r₁ r₂ : ResourceVector}
    (hle : r₁ ≤ r₂) (h2 : b.satisfies r₂ = true) : b.satisfies r₁ = true := by
  rcases hle with ⟨hw, _, _, hb, hp, hsp, hst, hl, _, _⟩
  simp only [satisfies, Bool.and_eq_true] at h2 ⊢
  rcases h2 with ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
  exact ⟨⟨⟨⟨⟨checkBound_antitone _ hw c1, checkBound_antitone _ hb c2⟩,
            checkBound_antitone _ hp c3⟩, checkBound_antitone _ hsp c4⟩,
          checkBound_antitone _ hl c5⟩, checkBound_antitone _ hst c6⟩

/-- Constrained objective: returns `some (rw.price r)` when `r` satisfies `b`, else `none`. -/
def constrainedScore (b : ResourceBudget) (rw : ResourceWeights) (r : ResourceVector) :
    Option Nat :=
  if b.satisfies r then some (rw.price r) else none

theorem constrainedScore_mono (b : ResourceBudget) (rw : ResourceWeights)
    {r₁ r₂ : ResourceVector} (hle : r₁ ≤ r₂) {c₂ : Nat}
    (h2 : constrainedScore b rw r₂ = some c₂) :
    ∃ c₁, constrainedScore b rw r₁ = some c₁ ∧ c₁ ≤ c₂ := by
  unfold constrainedScore at h2 ⊢
  split at h2
  · next hsat2 =>
    have hsat1 := b.satisfies_antitone hle hsat2
    rw [if_pos hsat1]
    cases h2
    exact ⟨rw.price r₁, rfl, ResourceWeights.price_mono_resource rw hle⟩
  · contradiction

/-- Executable Pareto dominance (`a ≤ b` componentwise). -/
def dominates (a b : ResourceVector) : Bool := a.leBool b

/-- Executable strict Pareto dominance (`a ≤ b` and `a ≠ b`). -/
def strictlyDominates (a b : ResourceVector) : Bool := a.leBool b && decide (a ≠ b)

theorem dominates_iff_le (a b : ResourceVector) : dominates a b = true ↔ a ≤ b :=
  ResourceVector.leBool_eq_true_iff a b

theorem strictlyDominates_iff (a b : ResourceVector) :
    strictlyDominates a b = true ↔ a ≤ b ∧ a ≠ b := by
  simp only [strictlyDominates, Bool.and_eq_true, ResourceVector.leBool_eq_true_iff,
    decide_eq_true_eq]

theorem strictlyDominates_irrefl (a : ResourceVector) : strictlyDominates a a = false := by
  simp [strictlyDominates]

theorem strictlyDominates_trans {a b c : ResourceVector}
    (h1 : strictlyDominates a b = true) (h2 : strictlyDominates b c = true) :
    strictlyDominates a c = true := by
  rw [strictlyDominates_iff] at h1 h2 ⊢
  refine ⟨ResourceVector.le_trans h1.1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h1.2 (ResourceVector.le_antisymm h1.1 h2.1)

/-- Pareto dominance implies lower or equal price under EVERY nonnegative weight vector. -/
theorem dominates_price_le {a b : ResourceVector} (h : dominates a b = true)
    (rw : ResourceWeights) : rw.price a ≤ rw.price b :=
  ResourceWeights.price_mono_resource rw ((dominates_iff_le a b).mp h)

/-- Sum of all 10 resource dimensions (used as a strict termination measure for Pareto dominance). -/
def sumDims (r : ResourceVector) : Nat :=
  r.work + r.seqIO + r.randIO + r.bytes + r.peakMemory +
  r.spillBytes + r.startup + r.latency + r.materialization + r.maintenance

theorem sumDims_lt_of_strictlyDominates {a b : ResourceVector}
    (h : strictlyDominates a b = true) : sumDims a < sumDims b := by
  rw [strictlyDominates_iff] at h
  rcases h with ⟨⟨w, s, r, bys, p, sp, st, l, m, mn⟩, hne⟩
  cases a; cases b
  dsimp only [sumDims] at *
  by_contra hnot
  apply hne
  congr <;> omega

/-- Pareto frontier: retains all alternatives in `xs` not strictly dominated by any other alternative. -/
def paretoFrontier {α : Type} (res : α → ResourceVector) (xs : List α) : List α :=
  xs.filter fun x => !(xs.any fun y => strictlyDominates (res y) (res x))

theorem paretoFrontier_subset {α : Type} (res : α → ResourceVector) (xs : List α) {x : α}
    (hx : x ∈ paretoFrontier res xs) : x ∈ xs :=
  (List.mem_filter.mp hx).1

theorem paretoFrontier_no_strict_dom {α : Type} (res : α → ResourceVector) (xs : List α)
    {x y : α} (hx : x ∈ paretoFrontier res xs) (hy : y ∈ xs) :
    strictlyDominates (res y) (res x) = false := by
  have hnot := (List.mem_filter.mp hx).2
  simp only [Bool.not_eq_true', List.any_eq_false] at hnot
  exact Bool.eq_false_iff.mpr (hnot y hy)

/-- Frontier completeness: every alternative in `xs` is weakly dominated by some survivor in
    `paretoFrontier res xs`. -/
theorem paretoFrontier_complete {α : Type} (res : α → ResourceVector) (xs : List α) :
    ∀ x ∈ xs, ∃ y ∈ paretoFrontier res xs, res y ≤ res x := by
  suffices ∀ (n : Nat) (x : α), sumDims (res x) ≤ n → x ∈ xs →
      ∃ y ∈ paretoFrontier res xs, res y ≤ res x by
    intro x hx
    exact this (sumDims (res x)) x (Nat.le_refl _) hx
  intro n
  induction n with
  | zero =>
    intro x hsum hx
    by_cases hdom : xs.any (fun y => strictlyDominates (res y) (res x)) = true
    · rcases List.any_eq_true.mp hdom with ⟨z, _, hz⟩
      have hlt := sumDims_lt_of_strictlyDominates hz
      omega
    · refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, ResourceVector.le_refl _⟩
      simp [hdom]
  | succ n ih =>
    intro x hsum hx
    by_cases hdom : xs.any (fun y => strictlyDominates (res y) (res x)) = true
    · rcases List.any_eq_true.mp hdom with ⟨z, hzMem, hzDom⟩
      have hlt := sumDims_lt_of_strictlyDominates hzDom
      have hle : sumDims (res z) ≤ n := by omega
      rcases ih z hle hzMem with ⟨y, hyMem, hyLe⟩
      exact ⟨y, hyMem, ResourceVector.le_trans hyLe ((strictlyDominates_iff _ _).mp hzDom).1⟩
    · refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, ResourceVector.le_refl _⟩
      simp [hdom]

/-- Admissibility of Pareto pruning: for EVERY nonnegative weight vector `rw`, the Pareto frontier
    retains an alternative whose weighted price is no worse than any alternative in `xs`. -/
theorem paretoFrontier_preserves_min_price {α : Type} (res : α → ResourceVector) (xs : List α)
    (rw : ResourceWeights) (x : α) (hx : x ∈ xs) :
    ∃ y ∈ paretoFrontier res xs, rw.price (res y) ≤ rw.price (res x) := by
  rcases paretoFrontier_complete res xs x hx with ⟨y, hy, hle⟩
  exact ⟨y, hy, ResourceWeights.price_mono_resource rw hle⟩

/-- Incomparable alternatives are both retained on the Pareto frontier. -/
theorem paretoFrontier_retains_incomparable {α : Type} (res : α → ResourceVector) (a b : α)
    (hab : ¬ (res a ≤ res b)) (hba : ¬ (res b ≤ res a)) :
    a ∈ paretoFrontier res [a, b] ∧ b ∈ paretoFrontier res [a, b] := by
  have h1 : strictlyDominates (res a) (res b) = false := by
    cases h : strictlyDominates (res a) (res b)
    · rfl
    · exact absurd ((strictlyDominates_iff _ _).mp h).1 hab
  have h2 : strictlyDominates (res b) (res a) = false := by
    cases h : strictlyDominates (res b) (res a)
    · rfl
    · exact absurd ((strictlyDominates_iff _ _).mp h).1 hba
  simp [paretoFrontier, strictlyDominates_irrefl, h1, h2]

/-- Admissible lower-bound contract for branch-and-bound / DP search pruning (Owner 07). -/
def LowerBound {α : Type} (cost : α → Nat) (lb : α → Nat) : Prop :=
  ∀ x, lb x ≤ cost x

theorem prune_admissible_strict {α : Type} {cost lb : α → Nat}
    (hlb : LowerBound cost lb) {incumbent : Nat} {x : α} (h : incumbent < lb x) :
    incumbent < cost x :=
  Nat.lt_of_lt_of_le h (hlb x)

theorem prune_admissible_weak {α : Type} {cost lb : α → Nat}
    (hlb : LowerBound cost lb) {incumbent : Nat} {x : α} (h : incumbent ≤ lb x) :
    incumbent ≤ cost x :=
  Nat.le_trans h (hlb x)

/-- Root node local resources: an exact lower bound on whole-graph resource consumption. -/
def rootLocalResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {}) :
    Graph → ResourceVector
  | [] => .zero
  | n :: g => (headLocalResources s w sz n g).resources

theorem rootLocal_le_dagAll (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    rootLocalResources s w sz g ≤ dagAllResources s w sz g := by
  cases g with
  | nil => exact ResourceVector.le_refl _
  | cons n g => exact ResourceVector.le_serial_left _ _

theorem rootLocal_le_serial (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    rootLocalResources s w sz g ≤ serialResources s w sz g := by
  cases g with
  | nil => exact ResourceVector.le_refl _
  | cons n g =>
    simp only [rootLocalResources, serialResources, serialFrom_cons, rootDemand, ↓reduceIte,
      ResourceVector.repeatSerial_one]
    exact ResourceVector.le_serial_left _ _

theorem rootLocal_le_shared (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (g : Graph) :
    rootLocalResources s w sz g ≤ sharedResources s w sz ov g := by
  cases g with
  | nil => exact ResourceVector.le_refl _
  | cons n g =>
    simp only [rootLocalResources, sharedResources, sharedFrom_cons, rootDemand, ↓reduceIte,
      sharedNodeResources, Nat.one_ne_zero]
    exact ResourceVector.le_serial_left _ _

/-- Root-local weighted price is an admissible lower bound for `allNodes`, `serial`, and `shared`. -/
def rootPriceLowerBound (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (rw : ResourceWeights) (g : Graph) : Nat :=
  rw.price (rootLocalResources s w sz g)

theorem rootPriceLowerBound_admissible_allNodes (s : Stats) (w : Weights) (sz : RowSizing)
    (rw : ResourceWeights) :
    LowerBound (fun g => rw.price (dagAllResources s w sz g)) (rootPriceLowerBound s w sz rw) :=
  fun g => ResourceWeights.price_mono_resource rw (rootLocal_le_dagAll s w sz g)

theorem rootPriceLowerBound_admissible_serial (s : Stats) (w : Weights) (sz : RowSizing)
    (rw : ResourceWeights) :
    LowerBound (fun g => rw.price (serialResources s w sz g)) (rootPriceLowerBound s w sz rw) :=
  fun g => ResourceWeights.price_mono_resource rw (rootLocal_le_serial s w sz g)

theorem rootPriceLowerBound_admissible_shared (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (rw : ResourceWeights) :
    LowerBound (fun g => rw.price (sharedResources s w sz ov g)) (rootPriceLowerBound s w sz rw) :=
  fun g => ResourceWeights.price_mono_resource rw (rootLocal_le_shared s w sz ov g)

/-- Partial-plan branch-and-bound pruning admissibility for serial completions. -/
theorem branchAndBound_serial_admissible (rw : ResourceWeights) (incumbent : Nat)
    (partialRes rest : ResourceVector) (h : incumbent < rw.price partialRes) :
    incumbent < rw.price (partialRes.serial rest) :=
  Nat.lt_of_lt_of_le h (ResourceWeights.price_le_price_serial_left rw partialRes rest)

/-- Partial-plan branch-and-bound pruning admissibility for concurrent completions. -/
theorem branchAndBound_concurrent_admissible (rw : ResourceWeights) (incumbent : Nat)
    (partialRes rest : ResourceVector) (h : incumbent < rw.price partialRes) :
    incumbent < rw.price (partialRes.concurrent rest) :=
  Nat.lt_of_lt_of_le h (ResourceWeights.price_le_price_concurrent_left rw partialRes rest)

/-- Hardware timing calibration (nanoseconds per resource unit).
    All timing predictions are explicitly conditional on a `HardwareCalibration`. -/
structure HardwareCalibration where
  nsPerWork : Nat := 10
  nsPerSeqIO : Nat := 50000
  nsPerRandIO : Nat := 200000
  nsPerByte : Nat := 1
  nsPerSpillByte : Nat := 5
  nsPerStartup : Nat := 10
  nsPerLatency : Nat := 10
  deriving Repr, DecidableEq

def HardwareCalibration.toWeights (cal : HardwareCalibration) : ResourceWeights where
  work := cal.nsPerWork
  seqIO := cal.nsPerSeqIO
  randIO := cal.nsPerRandIO
  bytes := cal.nsPerByte
  peakMemory := 0
  spillBytes := cal.nsPerSpillByte
  startup := cal.nsPerStartup
  latency := cal.nsPerLatency
  materialization := 0
  maintenance := 0

/-- Calibrated hardware execution time estimate in nanoseconds (conditional on `cal`). -/
def estimatedTimeNs (cal : HardwareCalibration) (r : ResourceVector) : Nat :=
  cal.toWeights.price r

theorem estimatedTimeNs_zero (cal : HardwareCalibration) :
    estimatedTimeNs cal ResourceVector.zero = 0 :=
  ResourceWeights.price_zero _

theorem estimatedTimeNs_mono (cal : HardwareCalibration) {r₁ r₂ : ResourceVector} (h : r₁ ≤ r₂) :
    estimatedTimeNs cal r₁ ≤ estimatedTimeNs cal r₂ :=
  ResourceWeights.price_mono_resource _ h

end SummonDB.Cost
