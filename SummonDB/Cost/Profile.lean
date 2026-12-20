import SummonDB.Cost.Pricing.Weights

namespace SummonDB.Cost

/-! ### Memory Grant Spill Modeling and Feedback (`cost.memory-grant-feedback`) -/

/-- Memory grant constraining live peak memory and triggering external spill when exceeded. -/
structure MemoryGrant where
  grantBytes : Nat
  spillPageBytes : Nat := 4096
  spillWorkPerPage : Nat := 8
  deriving Repr, DecidableEq

/-- Apply a memory grant to a resource vector. Excess peak memory spills to disk,
    incurring sequential I/O (write + read), extra bytes moved, and serialization work. -/
def applyMemoryGrant (g : MemoryGrant) (r : ResourceVector) : ResourceVector :=
  if r.peakMemory ≤ g.grantBytes then
    r
  else
    let excess := r.peakMemory - g.grantBytes
    let pages := ceilDiv excess (max 1 g.spillPageBytes)
    let spillWork := pages * g.spillWorkPerPage
    { r with
      peakMemory := g.grantBytes
      spillBytes := r.spillBytes + excess
      bytes := r.bytes + 2 * excess
      seqIO := r.seqIO + 2 * pages
      work := r.work + spillWork
      latency := r.latency + spillWork + 2 * pages }

theorem applyMemoryGrant_no_spill (g : MemoryGrant) (r : ResourceVector)
    (h : r.peakMemory ≤ g.grantBytes) : applyMemoryGrant g r = r := by
  simp [applyMemoryGrant, h]

theorem applyMemoryGrant_peak_le (g : MemoryGrant) (r : ResourceVector) :
    (applyMemoryGrant g r).peakMemory ≤ g.grantBytes := by
  unfold applyMemoryGrant
  split
  · assumption
  · exact Nat.le_refl _

theorem applyMemoryGrant_spill_pos (g : MemoryGrant) (r : ResourceVector)
    (h : g.grantBytes < r.peakMemory) :
    r.spillBytes < (applyMemoryGrant g r).spillBytes := by
  unfold applyMemoryGrant
  rw [if_neg (Nat.not_le_of_gt h)]
  dsimp
  omega

theorem applyMemoryGrant_spill_antitone {g₁ g₂ : MemoryGrant}
    (h : g₁.grantBytes ≤ g₂.grantBytes) (r : ResourceVector) :
    (applyMemoryGrant g₂ r).spillBytes ≤ (applyMemoryGrant g₁ r).spillBytes := by
  unfold applyMemoryGrant
  split
  · split
    · exact Nat.le_refl _
    · dsimp; exact Nat.le_add_right _ _
  · next h2 =>
    have h1 : ¬ r.peakMemory ≤ g₁.grantBytes := by omega
    rw [if_neg h1]
    dsimp
    omega

/-- Monotonicity of `applyMemoryGrant` in the input `ResourceVector`:
    higher input resource consumption never produces lower post-grant resource consumption. -/
theorem applyMemoryGrant_mono (g : MemoryGrant) {r₁ r₂ : ResourceVector} (h : r₁ ≤ r₂) :
    applyMemoryGrant g r₁ ≤ applyMemoryGrant g r₂ := by
  rcases h with ⟨hw, hs, hr, hb, hp, hsp, hst, hl, hm, hmn⟩
  unfold applyMemoryGrant
  split
  · next h1 =>
    split
    · exact ⟨hw, hs, hr, hb, hp, hsp, hst, hl, hm, hmn⟩
    · refine ⟨Nat.le_trans hw (Nat.le_add_right _ _),
              Nat.le_trans hs (Nat.le_add_right _ _),
              hr,
              Nat.le_trans hb (Nat.le_add_right _ _),
              h1,
              Nat.le_trans hsp (Nat.le_add_right _ _),
              hst,
              by dsimp only; omega,
              hm,
              hmn⟩
  · next h1 =>
    have h2 : ¬ r₂.peakMemory ≤ g.grantBytes := by omega
    rw [if_neg h2]
    dsimp only
    have hex : r₁.peakMemory - g.grantBytes ≤ r₂.peakMemory - g.grantBytes := by omega
    have hpg : ceilDiv (r₁.peakMemory - g.grantBytes) (max 1 g.spillPageBytes) ≤
        ceilDiv (r₂.peakMemory - g.grantBytes) (max 1 g.spillPageBytes) :=
      ceilDiv_mono_left hex
    have hsw : ceilDiv (r₁.peakMemory - g.grantBytes) (max 1 g.spillPageBytes) * g.spillWorkPerPage ≤
        ceilDiv (r₂.peakMemory - g.grantBytes) (max 1 g.spillPageBytes) * g.spillWorkPerPage :=
      Nat.mul_le_mul_right _ hpg
    exact ⟨Nat.add_le_add hw hsw,
           Nat.add_le_add hs (Nat.mul_le_mul_left 2 hpg),
           hr,
           Nat.add_le_add hb (Nat.mul_le_mul_left 2 hex),
           Nat.le_refl _,
           Nat.add_le_add hsp hex,
           hst,
           by dsimp only; omega,
           hm,
           hmn⟩

/-! #### Exact sorted percentile helper for history-based grant smoothing -/

private def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem insertNat_mem (x y : Nat) (xs : List Nat) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons z zs ih =>
    unfold insertNat
    split
    · simp [or_assoc]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩

private theorem sortNat_mem (xs : List Nat) (y : Nat) : y ∈ sortNat xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih =>
    simp [sortNat, insertNat_mem, ih]

private theorem insertNat_length (x : Nat) (xs : List Nat) :
    (insertNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertNat
    split <;> simp [ih]

private theorem sortNat_length (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_length, ih]

/-- Nearest-rank percentile (`pct ∈ [0, 100]`) over a list of `Nat` observations.
    Returns `0` on an empty history; otherwise selects the sorted element at index
    `min (n - 1) ((n - 1) * pct / 100)`. -/
def percentile (pct : Nat) (samples : List Nat) : Nat :=
  let sorted := sortNat samples
  match h : sorted.length with
  | 0 => 0
  | n + 1 =>
    let idx := min n (n * min pct 100 / 100)
    sorted[idx]'(by omega)

theorem percentile_nil (pct : Nat) : percentile pct [] = 0 := rfl

theorem percentile_mem {pct : Nat} {samples : List Nat} (hne : samples ≠ []) :
    percentile pct samples ∈ samples := by
  unfold percentile
  dsimp only
  split
  · next hlen =>
    rw [sortNat_length, List.length_eq_zero_iff] at hlen
    exact absurd hlen hne
  · next n hlen =>
    have hmem : (sortNat samples)[min n (n * min pct 100 / 100)]'(by omega) ∈ sortNat samples :=
      List.getElem_mem _
    exact (sortNat_mem samples _).mp hmem

theorem percentile_le_of_all_le {pct M : Nat} {samples : List Nat}
    (h : ∀ x ∈ samples, x ≤ M) :
    percentile pct samples ≤ M := by
  by_cases hne : samples = []
  · subst hne; simp [percentile_nil]
  · exact h _ (percentile_mem hne)

theorem le_percentile_of_all_ge {pct m : Nat} {samples : List Nat}
    (hne : samples ≠ []) (h : ∀ x ∈ samples, m ≤ x) :
    m ≤ percentile pct samples :=
  h _ (percentile_mem hne)

/-- Memory grant feedback controller (`cost.memory-grant-feedback`).
    Adjusts future memory grants based on observed peak memory (single observation or
    percentile-smoothed execution history) within `[minGrant, maxGrant]`. -/
structure MemoryGrantFeedback where
  minGrant : Nat
  maxGrant : Nat
  headroomPct : Nat := 10
  hBounds : minGrant ≤ maxGrant
  deriving Repr

def MemoryGrantFeedback.adjust (fb : MemoryGrantFeedback) (observedPeak : Nat) : Nat :=
  let target := observedPeak + observedPeak * fb.headroomPct / 100
  min fb.maxGrant (max fb.minGrant target)

theorem MemoryGrantFeedback.adjust_bounds (fb : MemoryGrantFeedback) (observedPeak : Nat) :
    fb.minGrant ≤ fb.adjust observedPeak ∧ fb.adjust observedPeak ≤ fb.maxGrant := by
  unfold adjust
  constructor
  · exact Nat.le_min.mpr ⟨fb.hBounds, Nat.le_max_left _ _⟩
  · exact Nat.min_le_left _ _

theorem MemoryGrantFeedback.adjust_prevents_spill (fb : MemoryGrantFeedback)
    (observedPeak : Nat) (h : observedPeak ≤ fb.maxGrant) :
    observedPeak ≤ fb.adjust observedPeak := by
  unfold adjust
  have ht : observedPeak ≤ observedPeak + observedPeak * fb.headroomPct / 100 :=
    Nat.le_add_right _ _
  exact Nat.le_min.mpr ⟨h, Nat.le_trans ht (Nat.le_max_right _ _)⟩

/-- Percentile-smoothed grant adjustment over recent peak-memory observations (`pct ∈ [0, 100]`). -/
def MemoryGrantFeedback.adjustPercentile (fb : MemoryGrantFeedback)
    (history : List Nat) (pct : Nat := 90) : Nat :=
  fb.adjust (percentile pct history)

theorem MemoryGrantFeedback.adjustPercentile_bounds (fb : MemoryGrantFeedback)
    (history : List Nat) (pct : Nat) :
    fb.minGrant ≤ fb.adjustPercentile history pct ∧
      fb.adjustPercentile history pct ≤ fb.maxGrant :=
  fb.adjust_bounds (percentile pct history)

/-- If an execution's peak memory does not exceed the history percentile (and that percentile
    fits within `fb.maxGrant`), the percentile-adjusted grant prevents spill. -/
theorem MemoryGrantFeedback.adjustPercentile_prevents_spill (fb : MemoryGrantFeedback)
    (history : List Nat) (pct observedPeak : Nat)
    (hlePct : observedPeak ≤ percentile pct history)
    (hMax : percentile pct history ≤ fb.maxGrant) :
    observedPeak ≤ fb.adjustPercentile history pct :=
  Nat.le_trans hlePct (fb.adjust_prevents_spill (percentile pct history) hMax)

/-- Oscillation-damped grant update: if the percentile target is within `deadbandPct` of
    `prevGrant`, retains `prevGrant` (clamped to `[minGrant, maxGrant]`). -/
def MemoryGrantFeedback.stabilize (fb : MemoryGrantFeedback) (prevGrant : Nat)
    (history : List Nat) (pct : Nat := 90) (deadbandPct : Nat := 10) : Nat :=
  let clampedPrev := min fb.maxGrant (max fb.minGrant prevGrant)
  let target := fb.adjustPercentile history pct
  let delta := if target ≥ clampedPrev then target - clampedPrev else clampedPrev - target
  if delta * 100 ≤ clampedPrev * deadbandPct then clampedPrev else target

theorem MemoryGrantFeedback.stabilize_bounds (fb : MemoryGrantFeedback)
    (prevGrant : Nat) (history : List Nat) (pct deadbandPct : Nat) :
    fb.minGrant ≤ fb.stabilize prevGrant history pct deadbandPct ∧
      fb.stabilize prevGrant history pct deadbandPct ≤ fb.maxGrant := by
  unfold stabilize
  dsimp only
  have hprev : fb.minGrant ≤ min fb.maxGrant (max fb.minGrant prevGrant) ∧
      min fb.maxGrant (max fb.minGrant prevGrant) ≤ fb.maxGrant :=
    ⟨Nat.le_min.mpr ⟨fb.hBounds, Nat.le_max_left _ _⟩, Nat.min_le_left _ _⟩
  split_ifs
  · exact hprev
  · exact fb.adjustPercentile_bounds history pct
  · exact hprev
  · exact fb.adjustPercentile_bounds history pct

/-- Persisted memory-grant feedback entry keyed by plan signature and statistics epoch. -/
structure PersistedGrantFeedback where
  planSignature : Nat
  statsEpoch : Nat
  grantBytes : Nat
  validated : Bool := true
  deriving Repr, DecidableEq

def PersistedGrantFeedback.isValid (p : PersistedGrantFeedback) (sig epoch : Nat) : Bool :=
  p.validated && p.planSignature == sig && p.statsEpoch == epoch

/-- Resolve the active grant: uses the persisted grant only when valid for `(sig, epoch)`,
    falling back to `initialGrant` when the plan or statistics have changed. -/
def PersistedGrantFeedback.effectiveGrant (p : PersistedGrantFeedback)
    (initialGrant sig epoch : Nat) : Nat :=
  if p.isValid sig epoch then p.grantBytes else initialGrant

theorem PersistedGrantFeedback.effectiveGrant_invalidated (p : PersistedGrantFeedback)
    (initialGrant sig epoch : Nat)
    (h : p.validated = false ∨ p.planSignature ≠ sig ∨ p.statsEpoch ≠ epoch) :
    p.effectiveGrant initialGrant sig epoch = initialGrant := by
  unfold effectiveGrant isValid
  rcases h with h | h | h
  · simp [h]
  · simp [beq_false_of_ne h]
  · simp [beq_false_of_ne h]

/-! ### Degree of Parallelism Modeling and Feedback (`cost.dop-feedback`) -/

/-- Degree-of-parallelism (DOP) execution configuration (`cost.dop-feedback`). -/
structure DOPConfig where
  dop : Nat := 1
  startupPerWorker : Nat := 4
  exchangeWorkPerWorker : Nat := 2
  exchangeBytesPerWorker : Nat := 64
  deriving Repr, DecidableEq

/-- Model parallel execution of a resource vector under `cfg`.
    At `dop ≤ 1`, returns `r` unchanged. For `dop > 1`, parallelizable latency divides by `dop`,
    while startup, exchange work/bytes, and worker memory scale with extra workers (`dop - 1`). -/
def applyDOP (cfg : DOPConfig) (r : ResourceVector) : ResourceVector :=
  if cfg.dop ≤ 1 then
    r
  else
    let extra := cfg.dop - 1
    let startOver := extra * cfg.startupPerWorker
    let exchWork := extra * cfg.exchangeWorkPerWorker
    let exchBytes := extra * cfg.exchangeBytesPerWorker
    { r with
      work := r.work + startOver + exchWork
      bytes := r.bytes + exchBytes
      startup := r.startup + startOver
      latency := ceilDiv r.latency cfg.dop + startOver + exchWork
      peakMemory := r.peakMemory + exchBytes }

theorem applyDOP_one (cfg : DOPConfig) (h : cfg.dop ≤ 1) (r : ResourceVector) :
    applyDOP cfg r = r := by
  simp [applyDOP, h]

theorem applyDOP_work_ge (cfg : DOPConfig) (r : ResourceVector) :
    r.work ≤ (applyDOP cfg r).work := by
  unfold applyDOP
  split
  · exact Nat.le_refl _
  · dsimp; omega

theorem applyDOP_peakMemory_ge (cfg : DOPConfig) (r : ResourceVector) :
    r.peakMemory ≤ (applyDOP cfg r).peakMemory := by
  unfold applyDOP
  split
  · exact Nat.le_refl _
  · dsimp; omega

/-- Monotonicity of `applyDOP` in the input `ResourceVector`. -/
theorem applyDOP_mono (cfg : DOPConfig) {r₁ r₂ : ResourceVector} (h : r₁ ≤ r₂) :
    applyDOP cfg r₁ ≤ applyDOP cfg r₂ := by
  rcases h with ⟨hw, hs, hr, hb, hp, hsp, hst, hl, hm, hmn⟩
  unfold applyDOP
  split
  · exact ⟨hw, hs, hr, hb, hp, hsp, hst, hl, hm, hmn⟩
  · have hlat := ceilDiv_mono_left (d := cfg.dop) hl
    exact ⟨by dsimp only; omega, hs, hr, by dsimp only; omega, by dsimp only; omega, hsp,
           by dsimp only; omega, by dsimp only; omega, hm, hmn⟩

/-- DOP feedback controller (`cost.dop-feedback`).
    Caps parallelism when startup/exchange overhead dominates latency, or scales up toward `maxDop`
    while respecting a memory cap per worker. -/
structure DOPFeedback where
  minDop : Nat := 1
  maxDop : Nat := 16
  startupPerWorker : Nat := 4
  exchangeWorkPerWorker : Nat := 2
  exchangeBytesPerWorker : Nat := 64
  hMinPos : 1 ≤ minDop := by omega
  hBounds : minDop ≤ maxDop := by omega
  deriving Repr

def DOPFeedback.eval (fb : DOPFeedback) (r : ResourceVector) (d : Nat) : ResourceVector :=
  applyDOP { dop := d, startupPerWorker := fb.startupPerWorker,
             exchangeWorkPerWorker := fb.exchangeWorkPerWorker,
             exchangeBytesPerWorker := fb.exchangeBytesPerWorker } r

def DOPFeedback.feasibleDops (fb : DOPFeedback) (r : ResourceVector)
    (memCap : Option Nat := none) : List Nat :=
  ((List.range (fb.maxDop - fb.minDop + 1)).map (· + fb.minDop)).filter fun d =>
    match memCap with
    | none => true
    | some cap => decide ((fb.eval r d).peakMemory ≤ cap)

/-- Choose the lowest-latency DOP in `[minDop, maxDop]` whose peak memory fits `memCap` (if given). -/
def DOPFeedback.choose (fb : DOPFeedback) (r : ResourceVector)
    (memCap : Option Nat := none) : Nat :=
  (fb.feasibleDops r memCap).foldl (fun best d =>
    if (fb.eval r d).latency < (fb.eval r best).latency then d else best) fb.minDop

private theorem foldl_mem_or_init {α : Type} (f : α → α → α) (hchoice : ∀ a b, f a b = a ∨ f a b = b)
    (xs : List α) (init : α) :
    xs.foldl f init = init ∨ xs.foldl f init ∈ xs := by
  induction xs generalizing init with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (f init x) with h | h
    · rw [h]
      rcases hchoice init x with h1 | h2
      · left; exact h1
      · right; simp [h2]
    · right; exact List.mem_cons_of_mem x h

private theorem foldl_min_le {α : Type} (score : α → Nat) (xs : List α) (init : α) :
    let res := xs.foldl (fun best x => if score x < score best then x else best) init
    score res ≤ score init ∧ ∀ x ∈ xs, score res ≤ score x := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep := ih (if score y < score init then y else init)
    have hnext : score (if score y < score init then y else init) ≤ score init ∧
        score (if score y < score init then y else init) ≤ score y := by
      split <;> omega
    refine ⟨Nat.le_trans hstep.1 hnext.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans hstep.1 hnext.2
    · exact hstep.2 x hmem

theorem DOPFeedback.choose_bounds (fb : DOPFeedback) (r : ResourceVector)
    (memCap : Option Nat := none) :
    fb.minDop ≤ fb.choose r memCap ∧ fb.choose r memCap ≤ fb.maxDop := by
  unfold choose
  have hmem := foldl_mem_or_init
    (fun best d => if (fb.eval r d).latency < (fb.eval r best).latency then d else best)
    (fun a b => by dsimp; split <;> [right; left] <;> rfl)
    (fb.feasibleDops r memCap) fb.minDop
  rcases hmem with h | h
  · rw [h]; exact ⟨Nat.le_refl _, fb.hBounds⟩
  · unfold feasibleDops at h
    have h1 := (List.mem_filter.mp h).1
    rcases List.mem_map.mp h1 with ⟨k, hk, heq⟩
    have hk' := List.mem_range.mp hk
    have hb := fb.hBounds
    unfold feasibleDops
    rw [← heq]
    omega

/-- Optimality of `DOPFeedback.choose`: achieves latency `≤` every feasible DOP in `[minDop, maxDop]`. -/
theorem DOPFeedback.choose_latency_le (fb : DOPFeedback) (r : ResourceVector)
    (memCap : Option Nat) {d : Nat} (hd : d ∈ fb.feasibleDops r memCap) :
    (fb.eval r (fb.choose r memCap)).latency ≤ (fb.eval r d).latency :=
  (foldl_min_le (fun x => (fb.eval r x).latency) (fb.feasibleDops r memCap) fb.minDop).2 d hd

/-- Memory-cap soundness: if `minDop` fits `cap`, the chosen DOP also fits `cap`. -/
theorem DOPFeedback.choose_mem_feasible (fb : DOPFeedback) (r : ResourceVector) (cap : Nat)
    (hmin : (fb.eval r fb.minDop).peakMemory ≤ cap) :
    (fb.eval r (fb.choose r (some cap))).peakMemory ≤ cap := by
  unfold choose
  have hmem := foldl_mem_or_init
    (fun best d => if (fb.eval r d).latency < (fb.eval r best).latency then d else best)
    (fun a b => by dsimp; split <;> [right; left] <;> rfl)
    (fb.feasibleDops r (some cap)) fb.minDop
  rcases hmem with h | h
  · rw [h]; exact hmin
  · unfold feasibleDops at h
    have hf := (List.mem_filter.mp h).2
    simpa [decide_eq_true_eq] using hf

/-! #### Conservative step-down and regression-revert DOP feedback loop -/

/-- Runtime state for repeating-query DOP feedback (`cost.dop-feedback`). -/
structure DOPFeedbackState where
  currentDop : Nat
  lastValidatedDop : Nat
  baselineLatency : Nat
  planSignature : Nat := 0
  statsEpoch : Nat := 0
  hintCap : Option Nat := none
  deriving Repr, DecidableEq

/-- Effective upper bound respecting both governance `maxDop` and any query-level hint cap. -/
def DOPFeedback.effectiveMax (fb : DOPFeedback) (hintCap : Option Nat) : Nat :=
  match hintCap with
  | none => fb.maxDop
  | some cap => max fb.minDop (min fb.maxDop cap)

theorem DOPFeedback.minDop_le_effectiveMax (fb : DOPFeedback) (hintCap : Option Nat) :
    fb.minDop ≤ fb.effectiveMax hintCap := by
  unfold effectiveMax
  cases hintCap with
  | none => exact fb.hBounds
  | some cap => exact Nat.le_max_left _ _

theorem DOPFeedback.effectiveMax_le_maxDop (fb : DOPFeedback) (hintCap : Option Nat) :
    fb.effectiveMax hintCap ≤ fb.maxDop := by
  unfold effectiveMax
  cases hintCap with
  | none => exact Nat.le_refl _
  | some cap => exact Nat.max_le.mpr ⟨fb.hBounds, Nat.min_le_left _ _⟩

def DOPFeedback.clampDop (fb : DOPFeedback) (hintCap : Option Nat) (d : Nat) : Nat :=
  min (fb.effectiveMax hintCap) (max fb.minDop d)

theorem DOPFeedback.clampDop_bounds (fb : DOPFeedback) (hintCap : Option Nat) (d : Nat) :
    fb.minDop ≤ fb.clampDop hintCap d ∧ fb.clampDop hintCap d ≤ fb.effectiveMax hintCap := by
  unfold clampDop
  constructor
  · exact Nat.le_min.mpr ⟨fb.minDop_le_effectiveMax hintCap, Nat.le_max_left _ _⟩
  · exact Nat.min_le_left _ _

/-- Conservative DOP feedback step:
    - If `observedLatency` exceeds `baselineLatency * (1 + tolerancePct / 100)`, reverts
      immediately to `lastValidatedDop` (clamped to `[minDop, effectiveMax]`).
    - Otherwise validates `currentDop` and steps down conservatively by `step` (default 2,
      clamped to `≥ minDop`). -/
def DOPFeedback.stepDown (fb : DOPFeedback) (st : DOPFeedbackState)
    (observedLatency : Nat) (tolerancePct : Nat := 5) (step : Nat := 2) : DOPFeedbackState :=
  let limit := st.baselineLatency + st.baselineLatency * tolerancePct / 100
  if observedLatency > limit then
    let reverted := fb.clampDop st.hintCap st.lastValidatedDop
    { st with currentDop := reverted }
  else
    let validated := fb.clampDop st.hintCap st.currentDop
    let candidate := if validated > fb.minDop + step then validated - step else fb.minDop
    let nextDop := fb.clampDop st.hintCap candidate
    { st with currentDop := nextDop, lastValidatedDop := validated }

theorem DOPFeedback.stepDown_bounds (fb : DOPFeedback) (st : DOPFeedbackState)
    (observedLatency tolerancePct step : Nat) :
    let next := fb.stepDown st observedLatency tolerancePct step
    fb.minDop ≤ next.currentDop ∧ next.currentDop ≤ fb.effectiveMax st.hintCap := by
  unfold stepDown
  dsimp only
  split
  · exact fb.clampDop_bounds st.hintCap st.lastValidatedDop
  · exact fb.clampDop_bounds st.hintCap _

theorem DOPFeedback.stepDown_reverts_on_regression (fb : DOPFeedback) (st : DOPFeedbackState)
    (observedLatency tolerancePct step : Nat)
    (hreg : observedLatency > st.baselineLatency + st.baselineLatency * tolerancePct / 100) :
    (fb.stepDown st observedLatency tolerancePct step).currentDop =
      fb.clampDop st.hintCap st.lastValidatedDop := by
  simp [stepDown, hreg]

theorem DOPFeedback.stepDown_monotone_when_ok (fb : DOPFeedback) (st : DOPFeedbackState)
    (observedLatency tolerancePct step : Nat)
    (hok : observedLatency ≤ st.baselineLatency + st.baselineLatency * tolerancePct / 100)
    (hcur : fb.minDop ≤ st.currentDop) (hmax : st.currentDop ≤ fb.effectiveMax st.hintCap) :
    (fb.stepDown st observedLatency tolerancePct step).currentDop ≤ st.currentDop := by
  unfold stepDown
  dsimp only
  rw [if_neg (Nat.not_lt.mpr hok)]
  have hval : fb.clampDop st.hintCap st.currentDop = st.currentDop := by
    unfold clampDop; omega
  rw [hval]
  dsimp only [clampDop]
  split <;> omega

/-- Resolve persisted DOP feedback: returns `st.currentDop` (clamped) if `(sig, epoch)` matches,
    otherwise falls back to `initialDop` (clamped). -/
def DOPFeedback.effectivePersistedDop (fb : DOPFeedback) (st : DOPFeedbackState)
    (initialDop sig epoch : Nat) : Nat :=
  if st.planSignature == sig && st.statsEpoch == epoch then
    fb.clampDop st.hintCap st.currentDop
  else
    fb.clampDop st.hintCap initialDop

theorem DOPFeedback.effectivePersistedDop_invalidated (fb : DOPFeedback) (st : DOPFeedbackState)
    (initialDop sig epoch : Nat) (h : st.planSignature ≠ sig ∨ st.statsEpoch ≠ epoch) :
    fb.effectivePersistedDop st initialDop sig epoch = fb.clampDop st.hintCap initialDop := by
  unfold effectivePersistedDop
  rcases h with h | h
  · simp [beq_false_of_ne h]
  · simp [beq_false_of_ne h]

end SummonDB.Cost
