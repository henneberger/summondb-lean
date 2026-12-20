import SummonDB.Cost.Accounting.Policy
import SummonDB.Cost.Pricing.Plans

namespace SummonDB.Cost

open DAG

/-!
## Observation-Keyed Feedback Snapshots, Deterministic Pricing, and Cache Invalidation

Unifies `cost.memory-grant-feedback` and `cost.dop-feedback` under an explicit
`ObservationKey` and fixed `FeedbackSnapshot` so that:
1. Pricing under a fixed snapshot is deterministic and monotone for supported weights.
2. Cached policy prices agree identically with the uncached objective when the
   `ObservationKey` and cached `tabulate` estimates match (interface for Owner 00).
3. Any feedback snapshot update (incrementing `feedbackEpoch`, changing `statsEpoch`,
   `planSignature`, or `policyTag`) strictly invalidates dependent cached prices.
-/

/-- Explicit observation identity keying feedback-dependent prices and caches. -/
structure ObservationKey where
  planSignature : Nat
  statsEpoch : Nat
  feedbackEpoch : Nat
  policyTag : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Apply an optional DOP configuration followed by an optional memory grant. -/
def applyEnv (dop : Option DOPConfig) (grant : Option MemoryGrant)
    (r : ResourceVector) : ResourceVector :=
  let afterDop := match dop with | none => r | some cfg => applyDOP cfg r
  match grant with | none => afterDop | some mg => applyMemoryGrant mg afterDop

theorem applyEnv_none (r : ResourceVector) : applyEnv none none r = r := rfl

theorem applyEnv_mono (dop : Option DOPConfig) (grant : Option MemoryGrant)
    {r₁ r₂ : ResourceVector} (h : r₁ ≤ r₂) :
    applyEnv dop grant r₁ ≤ applyEnv dop grant r₂ := by
  unfold applyEnv
  have h1 : (match dop with | none => r₁ | some cfg => applyDOP cfg r₁) ≤
            (match dop with | none => r₂ | some cfg => applyDOP cfg r₂) := by
    cases dop with
    | none => exact h
    | some cfg => exact applyDOP_mono cfg h
  cases grant with
  | none => exact h1
  | some mg => exact applyMemoryGrant_mono mg h1

/-- Fixed observation snapshot carrying statistics epoch, feedback epoch, memory pressure,
    and persisted memory-grant / DOP feedback controllers. -/
structure FeedbackSnapshot where
  statsEpoch : Nat := 0
  feedbackEpoch : Nat := 0
  memoryPressure : MemoryPressure := .none
  grantController : MemoryGrantFeedback :=
    { minGrant := 65536, maxGrant := 1048576, headroomPct := 10, hBounds := by omega }
  dopController : DOPFeedback := {}
  persistedGrant : Option PersistedGrantFeedback := none
  dopState : Option DOPFeedbackState := none
  initialGrant : Nat := 262144
  initialDop : Nat := 1
  spillPageBytes : Nat := 4096
  spillWorkPerPage : Nat := 8
  deriving Repr

namespace FeedbackSnapshot

/-- Compute the observation key for a `(planSignature, policyTag)` under `snap`. -/
def observationKey (snap : FeedbackSnapshot) (planSig : Nat) (policyTag : Nat := 0) :
    ObservationKey :=
  { planSignature := planSig
    statsEpoch := snap.statsEpoch
    feedbackEpoch := snap.feedbackEpoch
    policyTag := policyTag }

/-- Resolve the effective `MemoryGrant` for `planSig` under `snap`:
    uses `persistedGrant` iff valid for `(planSig, snap.statsEpoch)`, otherwise `initialGrant`,
    then applies `snap.memoryPressure` within `[minGrant, maxGrant]`. -/
def resolveGrant (snap : FeedbackSnapshot) (planSig : Nat) : MemoryGrant :=
  let rawGrant := match snap.persistedGrant with
    | none => snap.initialGrant
    | some pg => pg.effectiveGrant snap.initialGrant planSig snap.statsEpoch
  let effective := snap.grantController.applyPressure snap.memoryPressure rawGrant
  { grantBytes := effective
    spillPageBytes := snap.spillPageBytes
    spillWorkPerPage := snap.spillWorkPerPage }

/-- Resolve the fixed `DOPConfig` for `planSig` under `snap`:
    uses persisted `dopState` iff valid for `(planSig, snap.statsEpoch)`, otherwise `initialDop`
    (clamped to `[minDop, effectiveMax]`). -/
def resolveDOPConfig (snap : FeedbackSnapshot) (planSig : Nat) : DOPConfig :=
  let d := match snap.dopState with
    | none => snap.dopController.clampDop none snap.initialDop
    | some st => snap.dopController.effectivePersistedDop st snap.initialDop planSig snap.statsEpoch
  { dop := d
    startupPerWorker := snap.dopController.startupPerWorker
    exchangeWorkPerWorker := snap.dopController.exchangeWorkPerWorker
    exchangeBytesPerWorker := snap.dopController.exchangeBytesPerWorker }

/-- Resolve a memory-grant-guarded `DOPConfig` that caps DOP so peak memory fits
    inside `snap.resolveGrant planSig` whenever `minDop` fits. -/
def resolveGuardedDOPConfig (snap : FeedbackSnapshot) (planSig : Nat)
    (base : ResourceVector) : DOPConfig :=
  let resolved := snap.resolveDOPConfig planSig
  let mg := snap.resolveGrant planSig
  let cappedFb : DOPFeedback :=
    { minDop := snap.dopController.minDop
      maxDop := max snap.dopController.minDop resolved.dop
      startupPerWorker := snap.dopController.startupPerWorker
      exchangeWorkPerWorker := snap.dopController.exchangeWorkPerWorker
      exchangeBytesPerWorker := snap.dopController.exchangeBytesPerWorker
      hMinPos := snap.dopController.hMinPos
      hBounds := Nat.le_max_left _ _ }
  cappedFb.guardedForGrant base mg

theorem resolveGrant_bounds (snap : FeedbackSnapshot) (planSig : Nat) :
    snap.grantController.minGrant ≤ (snap.resolveGrant planSig).grantBytes ∧
      (snap.resolveGrant planSig).grantBytes ≤ snap.grantController.maxGrant :=
  snap.grantController.applyPressure_bounds snap.memoryPressure _

theorem resolveDOPConfig_bounds (snap : FeedbackSnapshot) (planSig : Nat) :
    snap.dopController.minDop ≤ (snap.resolveDOPConfig planSig).dop ∧
      (snap.resolveDOPConfig planSig).dop ≤ snap.dopController.maxDop := by
  unfold resolveDOPConfig
  dsimp only
  cases snap.dopState with
  | none =>
    have hb := snap.dopController.clampDop_bounds none snap.initialDop
    exact ⟨hb.1, Nat.le_trans hb.2 (snap.dopController.effectiveMax_le_maxDop none)⟩
  | some st =>
    dsimp only [DOPFeedback.effectivePersistedDop]
    split
    · have hb := snap.dopController.clampDop_bounds st.hintCap st.currentDop
      exact ⟨hb.1, Nat.le_trans hb.2 (snap.dopController.effectiveMax_le_maxDop st.hintCap)⟩
    · have hb := snap.dopController.clampDop_bounds st.hintCap snap.initialDop
      exact ⟨hb.1, Nat.le_trans hb.2 (snap.dopController.effectiveMax_le_maxDop st.hintCap)⟩

/-- Apply the fixed-snapshot DOP and memory grant to a base `ResourceVector`. -/
def applyFixed (snap : FeedbackSnapshot) (planSig : Nat) (base : ResourceVector) :
    ResourceVector :=
  applyEnv (some (snap.resolveDOPConfig planSig)) (some (snap.resolveGrant planSig)) base

/-- Apply the memory-grant-guarded DOP and memory grant to a base `ResourceVector`. -/
def applyGuarded (snap : FeedbackSnapshot) (planSig : Nat) (base : ResourceVector) :
    ResourceVector :=
  applyEnv (some (snap.resolveGuardedDOPConfig planSig base)) (some (snap.resolveGrant planSig)) base

theorem applyFixed_mono (snap : FeedbackSnapshot) (planSig : Nat)
    {r₁ r₂ : ResourceVector} (h : r₁ ≤ r₂) :
    snap.applyFixed planSig r₁ ≤ snap.applyFixed planSig r₂ :=
  applyEnv_mono _ _ h

/-- Guarded snapshot execution avoids spill whenever `minDop` fits the resolved grant. -/
theorem applyGuarded_no_spill (snap : FeedbackSnapshot) (planSig : Nat) (base : ResourceVector)
    (hmin : (snap.dopController.eval base snap.dopController.minDop).peakMemory ≤
      (snap.resolveGrant planSig).grantBytes) :
    snap.applyGuarded planSig base =
      applyDOP (snap.resolveGuardedDOPConfig planSig base) base := by
  unfold applyGuarded applyEnv resolveGuardedDOPConfig
  dsimp only
  apply DOPFeedback.guardedForGrant_no_spill
  exact hmin

/-- Multi-root policy resources under a fixed feedback snapshot (uncached). -/
def policyResources (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (m : MultiRoot) (charge : Charge) : ResourceVector :=
  snap.applyFixed planSig (chargeMultiRootPlan s w sz ov m charge)

/-- Multi-root policy resources under a fixed feedback snapshot reusing cached `tabulate` estimates. -/
def policyResourcesCached (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) : ResourceVector :=
  snap.applyFixed planSig (chargeMultiRootCached s w sz ov m entries he charge)

/-- Scalar objective for a multi-root policy under a fixed feedback snapshot. -/
def pricePolicy (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (charge : Charge) : Nat :=
  rw.price (snap.policyResources planSig s w sz ov m charge)

/-- Cached scalar objective reusing `tabulate` estimates. -/
def pricePolicyCached (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) : Nat :=
  rw.price (snap.policyResourcesCached planSig s w sz ov m entries he charge)

/-- Deterministic agreement: cached estimate pricing equals uncached objective identically. -/
theorem pricePolicyCached_eq_pricePolicy (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) :
    snap.pricePolicyCached planSig s w sz ov rw m entries he charge =
      snap.pricePolicy planSig s w sz ov rw m charge := by
  unfold pricePolicyCached pricePolicy policyResourcesCached policyResources
  rw [chargeMultiRootCached_eq_plan]

/-- Monotonicity of feedback-snapshot pricing in `ResourceWeights`. -/
theorem pricePolicy_mono_resourceWeights (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    {rw₁ rw₂ : ResourceWeights} (hrw : rw₁ ≤ rw₂) (m : MultiRoot) (charge : Charge) :
    snap.pricePolicy planSig s w sz ov rw₁ m charge ≤
      snap.pricePolicy planSig s w sz ov rw₂ m charge :=
  ResourceWeights.price_mono_weights hrw _

/-- Monotonicity of feedback-snapshot pricing in policy `Charge`. -/
theorem pricePolicy_mono_charge (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) {c₁ c₂ : Charge} (hc : Charge.le c₁ c₂) :
    snap.pricePolicy planSig s w sz ov rw m c₁ ≤
      snap.pricePolicy planSig s w sz ov rw m c₂ :=
  ResourceWeights.price_mono_resource rw
    (snap.applyFixed_mono planSig (chargeMultiRootPlan_mono_charge s w sz ov m hc))

/-- Monotonicity of feedback-snapshot pricing in `SharingOverhead`. -/
theorem pricePolicy_mono_overhead (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing)
    {ov₁ ov₂ : SharingOverhead} (hov : SharingOverhead.le ov₁ ov₂)
    (rw : ResourceWeights) (m : MultiRoot) (charge : Charge) :
    snap.pricePolicy planSig s w sz ov₁ rw m charge ≤
      snap.pricePolicy planSig s w sz ov₂ rw m charge :=
  ResourceWeights.price_mono_resource rw
    (snap.applyFixed_mono planSig
      (chargeMultiRootCached_mono_overhead s w sz hov m _ rfl charge))

/-- Monotonicity of default-policy feedback-snapshot pricing in legacy `Weights`. -/
theorem pricePolicy_default_mono_weights (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂) (sz : RowSizing)
    (ov : SharingOverhead) (rw : ResourceWeights) (m : MultiRoot) :
    snap.pricePolicy planSig s w₁ sz ov rw m defaultCharge ≤
      snap.pricePolicy planSig s w₂ sz ov rw m defaultCharge := by
  unfold pricePolicy policyResources
  rw [chargeMultiRootPlan_default, chargeMultiRootPlan_default]
  exact ResourceWeights.price_mono_resource rw
    (snap.applyFixed_mono planSig (multiRootSharedResources_mono_weights s hw sz ov m))

/-- Update persisted memory-grant feedback, strictly bumping `feedbackEpoch`. -/
def withUpdatedGrant (snap : FeedbackSnapshot) (pg : PersistedGrantFeedback) : FeedbackSnapshot :=
  { snap with persistedGrant := some pg, feedbackEpoch := snap.feedbackEpoch + 1 }

/-- Update persisted DOP feedback state, strictly bumping `feedbackEpoch`. -/
def withUpdatedDOP (snap : FeedbackSnapshot) (st : DOPFeedbackState) : FeedbackSnapshot :=
  { snap with dopState := some st, feedbackEpoch := snap.feedbackEpoch + 1 }

/-- Update system memory pressure, strictly bumping `feedbackEpoch`. -/
def withUpdatedPressure (snap : FeedbackSnapshot) (p : MemoryPressure) : FeedbackSnapshot :=
  { snap with memoryPressure := p, feedbackEpoch := snap.feedbackEpoch + 1 }

/-- Bump `statsEpoch` (e.g. after statistics refresh), invalidating stale persisted feedback. -/
def withUpdatedStatsEpoch (snap : FeedbackSnapshot) (newStatsEpoch : Nat) : FeedbackSnapshot :=
  { snap with statsEpoch := newStatsEpoch, feedbackEpoch := snap.feedbackEpoch + 1 }

theorem observationKey_ne_of_feedbackEpoch_ne {snap₁ snap₂ : FeedbackSnapshot}
    (planSig policyTag : Nat) (h : snap₁.feedbackEpoch ≠ snap₂.feedbackEpoch) :
    snap₁.observationKey planSig policyTag ≠ snap₂.observationKey planSig policyTag := by
  intro heq
  apply h
  exact congrArg ObservationKey.feedbackEpoch heq

theorem withUpdatedGrant_key_ne (snap : FeedbackSnapshot) (pg : PersistedGrantFeedback)
    (planSig policyTag : Nat) :
    (snap.withUpdatedGrant pg).observationKey planSig policyTag ≠
      snap.observationKey planSig policyTag :=
  observationKey_ne_of_feedbackEpoch_ne planSig policyTag (by simp [withUpdatedGrant])

theorem withUpdatedDOP_key_ne (snap : FeedbackSnapshot) (st : DOPFeedbackState)
    (planSig policyTag : Nat) :
    (snap.withUpdatedDOP st).observationKey planSig policyTag ≠
      snap.observationKey planSig policyTag :=
  observationKey_ne_of_feedbackEpoch_ne planSig policyTag (by simp [withUpdatedDOP])

theorem withUpdatedPressure_key_ne (snap : FeedbackSnapshot) (p : MemoryPressure)
    (planSig policyTag : Nat) :
    (snap.withUpdatedPressure p).observationKey planSig policyTag ≠
      snap.observationKey planSig policyTag :=
  observationKey_ne_of_feedbackEpoch_ne planSig policyTag (by simp [withUpdatedPressure])

end FeedbackSnapshot

/-! ### Price Cache Entry and Agreement / Invalidation Theorems (Interface for Owner 00) -/

/-- Cached resource vector and scalar price tagged with its exact `ObservationKey`. -/
structure PriceCacheEntry where
  key : ObservationKey
  resources : ResourceVector
  price : Nat
  deriving Repr, DecidableEq

namespace PriceCacheEntry

/-- Build a cache entry from a fixed feedback snapshot and cached `tabulate` estimates. -/
def build (snap : FeedbackSnapshot) (planSig policyTag : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) : PriceCacheEntry :=
  let res := snap.policyResourcesCached planSig s w sz ov m entries he charge
  { key := snap.observationKey planSig policyTag
    resources := res
    price := rw.price res }

/-- Look up a cached price only if `entry.key` matches the requested `ObservationKey`. -/
def lookup (entry : PriceCacheEntry) (key : ObservationKey) : Option Nat :=
  if entry.key == key then some entry.price else none

/-- Objective and cache agreement theorem (for Owner 00):
    a cache entry built from `snap` and cached `tabulate` estimates returns `some` of the
    exact uncached `snap.pricePolicy` objective on a matching `ObservationKey`. -/
theorem lookup_agrees_with_objective (snap : FeedbackSnapshot) (planSig policyTag : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) :
    (PriceCacheEntry.build snap planSig policyTag s w sz ov rw m entries he charge).lookup
      (snap.observationKey planSig policyTag) =
    some (snap.pricePolicy planSig s w sz ov rw m charge) := by
  unfold build lookup
  simp only [beq_self_eq_true, ↓reduceIte]
  exact congrArg some
    (snap.pricePolicyCached_eq_pricePolicy planSig s w sz ov rw m entries he charge)

/-- General cache invalidation theorem: any change to the `ObservationKey` invalidates
    the cached price (`lookup` returns `none`). -/
theorem lookup_invalidated_of_key_ne (entry : PriceCacheEntry) {key : ObservationKey}
    (hne : entry.key ≠ key) :
    entry.lookup key = none := by
  unfold lookup
  simp [beq_false_of_ne hne]

/-- Snapshot-update invalidation: updating grant feedback invalidates previously cached prices. -/
theorem lookup_invalidated_by_grant_update (snap : FeedbackSnapshot)
    (pg : PersistedGrantFeedback) (planSig policyTag : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) :
    (PriceCacheEntry.build snap planSig policyTag s w sz ov rw m entries he charge).lookup
      ((snap.withUpdatedGrant pg).observationKey planSig policyTag) = none :=
  lookup_invalidated_of_key_ne _ (Ne.symm (snap.withUpdatedGrant_key_ne pg planSig policyTag))

/-- Snapshot-update invalidation: updating DOP feedback invalidates previously cached prices. -/
theorem lookup_invalidated_by_dop_update (snap : FeedbackSnapshot)
    (st : DOPFeedbackState) (planSig policyTag : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) :
    (PriceCacheEntry.build snap planSig policyTag s w sz ov rw m entries he charge).lookup
      ((snap.withUpdatedDOP st).observationKey planSig policyTag) = none :=
  lookup_invalidated_of_key_ne _ (Ne.symm (snap.withUpdatedDOP_key_ne st planSig policyTag))

/-- Snapshot-update invalidation: updating memory pressure invalidates previously cached prices. -/
theorem lookup_invalidated_by_pressure_update (snap : FeedbackSnapshot)
    (p : MemoryPressure) (planSig policyTag : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) :
    (PriceCacheEntry.build snap planSig policyTag s w sz ov rw m entries he charge).lookup
      ((snap.withUpdatedPressure p).observationKey planSig policyTag) = none :=
  lookup_invalidated_of_key_ne _ (Ne.symm (snap.withUpdatedPressure_key_ne p planSig policyTag))

end PriceCacheEntry

end SummonDB.Cost
