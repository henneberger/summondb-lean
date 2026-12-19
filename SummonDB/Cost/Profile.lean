import SummonDB.Cost.Pricing.Weights

namespace SummonDB.Cost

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

/-- Memory grant feedback controller (`cost.memory-grant-feedback`).
    Adjusts future memory grants based on observed peak memory within `[minGrant, maxGrant]`. -/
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

end SummonDB.Cost
