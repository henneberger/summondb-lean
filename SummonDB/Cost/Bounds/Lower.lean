import SummonDB.Cost.Pricing.Plans
import SummonDB.Cost.Accounting.Policy
import SummonDB.Cost.Pricing.Feedback

namespace SummonDB.Cost

open DAG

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

/-! ### Future-cost-premise admissible pruning contracts (Interface for Owner 07) -/

/-- Reachability-parameterized lower bound: `lb x` bounds every state `y` reachable from `x`. -/
def LowerBoundFrom {α : Type} (reaches : α → α → Prop) (cost : α → Nat) (lb : α → Nat) : Prop :=
  ∀ x y, reaches x y → lb x ≤ cost y

/-- Strict branch-and-bound pruning parameterized by an explicit future-cost premise
    (`lb x + minFuture x ≤ cost y` for every reachable completion `y`). -/
theorem prune_future_admissible_strict {α : Type} (reaches : α → α → Prop)
    (cost lb minFuture : α → Nat) {incumbent : Nat} {x : α}
    (hFuture : ∀ y, reaches x y → lb x + minFuture x ≤ cost y)
    (hPrune : incumbent < lb x + minFuture x) :
    ∀ y, reaches x y → incumbent < cost y :=
  fun y hy => Nat.lt_of_lt_of_le hPrune (hFuture y hy)

/-- Weak branch-and-bound pruning parameterized by an explicit future-cost premise. -/
theorem prune_future_admissible_weak {α : Type} (reaches : α → α → Prop)
    (cost lb minFuture : α → Nat) {incumbent : Nat} {x : α}
    (hFuture : ∀ y, reaches x y → lb x + minFuture x ≤ cost y)
    (hPrune : incumbent ≤ lb x + minFuture x) :
    ∀ y, reaches x y → incumbent ≤ cost y :=
  fun y hy => Nat.le_trans hPrune (hFuture y hy)

/-- Resource-monotone branch-and-bound pruning: if every reachable completion `y` has
    resources `≥ partialRes x`, pruning whenever `incumbent < rw.price (partialRes x)`
    is admissible for every nonnegative weight vector `rw`. -/
theorem prune_resource_future_admissible {α : Type} (reaches : α → α → Prop)
    (res partialRes : α → ResourceVector) (rw : ResourceWeights) {incumbent : Nat} {x : α}
    (hFuture : ∀ y, reaches x y → partialRes x ≤ res y)
    (hPrune : incumbent < rw.price (partialRes x)) :
    ∀ y, reaches x y → incumbent < rw.price (res y) :=
  fun y hy => Nat.lt_of_lt_of_le hPrune (ResourceWeights.price_mono_resource rw (hFuture y hy))

/-- Componentwise serial future-cost pruning (valid for ALL `rw`, including `rw.peakMemory > 0`):
    if every reachable completion decomposes as `(partialRes x).serial rest` with `futureLB ≤ rest`,
    then `rw.price ((partialRes x).serial futureLB)` is an admissible lower bound. -/
theorem prune_serial_componentwise_future_admissible {α : Type} (reaches : α → α → Prop)
    (res partialRes futureLB : α → ResourceVector) (rw : ResourceWeights)
    {incumbent : Nat} {x : α}
    (hFuture : ∀ y, reaches x y → ∃ rest, res y = (partialRes x).serial rest ∧ futureLB x ≤ rest)
    (hPrune : incumbent < rw.price ((partialRes x).serial (futureLB x))) :
    ∀ y, reaches x y → incumbent < rw.price (res y) := by
  intro y hy
  rcases hFuture y hy with ⟨rest, hEq, hLe⟩
  rw [hEq]
  exact Nat.lt_of_lt_of_le hPrune
    (ResourceWeights.price_mono_resource rw
      (ResourceVector.serial_le_serial (ResourceVector.le_refl _) hLe))

/-- Additive serial future-cost pruning under `rw.peakMemory = 0`:
    when peak memory is unpriced, `rw.price (a.serial b) = rw.price a + rw.price b`, so
    an additive future price lower bound `minFuture` can be summed directly with `rw.price (partialRes x)`. -/
theorem prune_serial_additive_future_admissible {α : Type} (reaches : α → α → Prop)
    (res partialRes : α → ResourceVector) (rw : ResourceWeights)
    (hPeakZero : rw.peakMemory = 0) (minFuture : α → Nat)
    {incumbent : Nat} {x : α}
    (hFuture : ∀ y, reaches x y →
      ∃ rest, res y = (partialRes x).serial rest ∧ minFuture x ≤ rw.price rest)
    (hPrune : incumbent < rw.price (partialRes x) + minFuture x) :
    ∀ y, reaches x y → incumbent < rw.price (res y) := by
  intro y hy
  rcases hFuture y hy with ⟨rest, hEq, hLe⟩
  rw [hEq, ResourceWeights.price_serial_eq_add_of_peak_zero rw hPeakZero]
  omega

/-! ### Single-root and Multi-root structural lower bounds -/

/-- Root node local resources: an exact lower bound on whole-graph resource consumption. -/
def rootLocalResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {}) :
    Graph → ResourceVector
  | [] => .zero
  | n :: g => (headLocalResources s w sz n g).resources

/-- Local resources of node at offset `i` in `g`. -/
def nodeLocalResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (g : Graph) (i : Nat) : ResourceVector :=
  (read (tabulate (Node.resourceEstimate s w sz) g) i).resources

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
      sharedNodeResources_one_consumer]
    exact ResourceVector.le_serial_left _ _

private theorem nodeLocal_le_sharedFrom (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (d : Nat → Nat) (g : Graph) (i c : Nat)
    (hget : (directCountsFrom d g)[i]? = some c) (hc : 0 < c) :
    nodeLocalResources s w sz g i ≤ sharedFrom s w sz ov d g := by
  induction g generalizing d i with
  | nil => simp [directCountsFrom] at hget
  | cons n g ih =>
    cases i with
    | zero =>
      simp only [directCountsFrom, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rw [sharedFrom_cons]
      have hloc : nodeLocalResources s w sz (n :: g) 0 = (headLocalResources s w sz n g).resources := by
        simp [nodeLocalResources, headLocalResources, tabulate, DAG.read]
      rw [hloc]
      exact ResourceVector.le_trans
        (loc_le_sharedNodeResources ov _ _ hc)
        (ResourceVector.le_serial_left _ _)
    | succ k =>
      simp only [directCountsFrom, List.getElem?_cons_succ] at hget
      rw [sharedFrom_cons]
      have hnode : nodeLocalResources s w sz (n :: g) (k + 1) = nodeLocalResources s w sz g k := by
        simp [nodeLocalResources, tabulate, DAG.read_cons]
      rw [hnode]
      exact ResourceVector.le_trans (ih (stepDirectDemand d n) k hget) (ResourceVector.le_serial_right _ _)

private theorem nodeLocal_le_serialFrom (s : Stats) (w : Weights) (sz : RowSizing)
    (d : Nat → Nat) (g : Graph) (i : Nat) (hlt : i < g.length) (hpos : 0 < d i) :
    nodeLocalResources s w sz g i ≤ serialFrom s w sz d g := by
  induction g generalizing d i with
  | nil => simp at hlt
  | cons n g ih =>
    cases i with
    | zero =>
      rw [serialFrom_cons]
      have hloc : nodeLocalResources s w sz (n :: g) 0 = (headLocalResources s w sz n g).resources := by
        simp [nodeLocalResources, headLocalResources, tabulate, DAG.read]
      rw [hloc]
      have h1 : 1 ≤ d 0 := hpos
      have hrep := ResourceVector.repeatSerial_le_repeatSerial h1
        (ResourceVector.le_refl (headLocalResources s w sz n g).resources)
      rw [ResourceVector.repeatSerial_one] at hrep
      exact ResourceVector.le_trans hrep (ResourceVector.le_serial_left _ _)
    | succ k =>
      rw [serialFrom_cons]
      have hnode : nodeLocalResources s w sz (n :: g) (k + 1) = nodeLocalResources s w sz g k := by
        simp [nodeLocalResources, tabulate, DAG.read_cons]
      rw [hnode]
      have hk : k < g.length := by simp at hlt; omega
      have hstep : 0 < stepPathDemand d n k := by unfold stepPathDemand; omega
      exact ResourceVector.le_trans (ih (stepPathDemand d n) k hk hstep) (ResourceVector.le_serial_right _ _)

/-- Any live node's local resources lower-bound the entire multi-root shared plan. -/
theorem nodeLocal_le_multiRootShared (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (i c : Nat)
    (hget : (multiRootDirectCounts m)[i]? = some c) (hc : 0 < c) :
    nodeLocalResources s w sz m.graph i ≤ multiRootSharedResources s w sz ov m :=
  nodeLocal_le_sharedFrom s w sz ov (multiRootDemand m.roots) m.graph i c hget hc

/-- Any in-bounds root's local resources lower-bound the multi-root shared plan (for any `ov`). -/
theorem rootLocal_le_multiRootShared (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) {r : Nat}
    (hr : r ∈ m.roots) (hlt : r < m.graph.length) :
    nodeLocalResources s w sz m.graph r ≤ multiRootSharedResources s w sz ov m := by
  have hpos : 0 < multiRootDemand m.roots r := multiRootDemand_mem_pos hr
  rcases directCountsFrom_getElem?_pos (multiRootDemand m.roots) m.graph r hlt hpos with ⟨c, hget, hc⟩
  exact nodeLocal_le_multiRootShared s w sz ov m r c hget hc

/-- Any in-bounds root's local resources lower-bound the multi-root serial (recomputation) plan. -/
theorem rootLocal_le_multiRootSerial (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) {r : Nat} (hr : r ∈ m.roots) (hlt : r < m.graph.length) :
    nodeLocalResources s w sz m.graph r ≤ multiRootSerialResources s w sz m :=
  nodeLocal_le_serialFrom s w sz (multiRootDemand m.roots) m.graph r hlt (multiRootDemand_mem_pos hr)

/-- Multi-root price lower bound: maximum local root price over all in-bounds roots in `m.roots`. -/
def multiRootPriceLowerBound (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (rw : ResourceWeights) (m : MultiRoot) : Nat :=
  m.roots.foldl (fun acc r =>
    if r < m.graph.length then max acc (rw.price (nodeLocalResources s w sz m.graph r))
    else acc) 0

private theorem foldl_max_le {α : Type} (f : α → Nat) (xs : List α) (init bound : Nat)
    (hinit : init ≤ bound) (hxs : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hxs x List.mem_cons_self⟩
    · intro y hy
      exact hxs y (List.mem_cons_of_mem x hy)

/-- `multiRootPriceLowerBound` is an admissible lower bound for multi-root shared accounting. -/
theorem multiRootPriceLowerBound_admissible_shared (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (rw : ResourceWeights) :
    LowerBound (fun m => rw.price (multiRootSharedResources s w sz ov m))
      (multiRootPriceLowerBound s w sz rw) := by
  intro m
  unfold multiRootPriceLowerBound
  have hstep :
      (m.roots.foldl (fun acc r =>
        if r < m.graph.length then max acc (rw.price (nodeLocalResources s w sz m.graph r))
        else acc) 0) =
      (m.roots.foldl (fun acc r =>
        max acc (if r < m.graph.length then rw.price (nodeLocalResources s w sz m.graph r) else 0)) 0) := by
    have hfun : (fun acc r =>
        if r < m.graph.length then max acc (rw.price (nodeLocalResources s w sz m.graph r))
        else acc) =
      (fun acc r =>
        max acc (if r < m.graph.length then rw.price (nodeLocalResources s w sz m.graph r) else 0)) := by
      funext acc r
      split <;> simp
    rw [hfun]
  rw [hstep]
  apply foldl_max_le
  · exact Nat.zero_le _
  · intro r hr
    split
    · next hlt =>
      exact ResourceWeights.price_mono_resource rw (rootLocal_le_multiRootShared s w sz ov m hr hlt)
    · exact Nat.zero_le _

/-- `multiRootPriceLowerBound` is an admissible lower bound for multi-root serial accounting. -/
theorem multiRootPriceLowerBound_admissible_serial (s : Stats) (w : Weights) (sz : RowSizing)
    (rw : ResourceWeights) :
    LowerBound (fun m => rw.price (multiRootSerialResources s w sz m))
      (multiRootPriceLowerBound s w sz rw) := by
  intro m
  unfold multiRootPriceLowerBound
  have hfun : (fun acc r =>
      if r < m.graph.length then max acc (rw.price (nodeLocalResources s w sz m.graph r))
      else acc) =
    (fun acc r =>
      max acc (if r < m.graph.length then rw.price (nodeLocalResources s w sz m.graph r) else 0)) := by
    funext acc r
    split <;> simp
  rw [hfun]
  apply foldl_max_le
  · exact Nat.zero_le _
  · intro r hr
    split
    · next hlt =>
      exact ResourceWeights.price_mono_resource rw (rootLocal_le_multiRootSerial s w sz m hr hlt)
    · exact Nat.zero_le _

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

/-- Policy-space lower bound: if every node's physical `charge` is bounded below by `nodeLB`,
    then `rw.price (chargePlan s w sz g nodeLB)` lower-bounds `rw.price (chargePlan s w sz g charge)`. -/
theorem policyLowerBound_allNodes_admissible (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) (rw : ResourceWeights) (nodeLB charge : Charge) (h : Charge.le nodeLB charge) :
    rw.price (chargePlan s w sz g nodeLB) ≤ rw.price (chargePlan s w sz g charge) :=
  ResourceWeights.price_mono_resource rw (chargePlan_mono s w sz g h)

/-- Multi-root policy-space lower bound: if `Charge.le nodeLB charge`, then pricing `nodeLB`
    lower-bounds pricing `charge` under multi-root shared accounting. -/
theorem policyLowerBound_multiRoot_admissible (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (rw : ResourceWeights) (nodeLB charge : Charge)
    (h : Charge.le nodeLB charge) :
    rw.price (chargeMultiRootPlan s w sz ov m nodeLB) ≤
      rw.price (chargeMultiRootPlan s w sz ov m charge) :=
  ResourceWeights.price_mono_resource rw (chargeMultiRootPlan_mono_charge s w sz ov m h)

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

/-! ### Sound lower bounds under DOP and memory-grant feedback snapshots (Interface for Owner 07) -/

/-- For ANY `ResourceWeights` (including `peakMemory > 0` and `latency > 0`), applying a fixed
    `(dop, grant)` environment to a componentwise lower bound `lb ≤ base` yields a sound lower
    bound on the environment-adjusted price of `base`. -/
theorem applyEnv_price_lowerBound (dop : Option DOPConfig) (grant : Option MemoryGrant)
    (rw : ResourceWeights) {lb base : ResourceVector} (h : lb ≤ base) :
    rw.price (applyEnv dop grant lb) ≤ rw.price (applyEnv dop grant base) :=
  ResourceWeights.price_mono_resource rw (applyEnv_mono dop grant h)

/-- Under a fixed `FeedbackSnapshot`, applying `snap.applyFixed planSig` to a lower-bound
    `Charge` (`Charge.le nodeLB charge`) yields a sound lower bound on `snap.pricePolicy`
    for EVERY `ResourceWeights` vector. -/
theorem policyLowerBound_feedback_admissible (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (m : MultiRoot) (rw : ResourceWeights) (nodeLB charge : Charge)
    (h : Charge.le nodeLB charge) :
    snap.pricePolicy planSig s w sz ov rw m nodeLB ≤
      snap.pricePolicy planSig s w sz ov rw m charge :=
  snap.pricePolicy_mono_charge planSig s w sz ov rw m h

/-- Unadjusted lower-bound preservation across `applyEnv`: when `rw.latency = 0` (so DOP cannot
    lower price) and `rw.peakMemory = 0` (so memory-grant capping cannot lower price),
    the unadjusted price `rw.price r` is a sound lower bound on `rw.price (applyEnv dop grant r)`. -/
theorem price_le_applyEnv_of_lat_peak_zero (dop : Option DOPConfig) (grant : Option MemoryGrant)
    (rw : ResourceWeights) (hLat : rw.latency = 0) (hPeak : rw.peakMemory = 0)
    (r : ResourceVector) :
    rw.price r ≤ rw.price (applyEnv dop grant r) := by
  unfold applyEnv
  dsimp only
  set afterDop : ResourceVector := match dop with | none => r | some cfg => applyDOP cfg r
  have h1 : rw.price r ≤ rw.price afterDop := by
    cases dop with
    | none => exact Nat.le_refl _
    | some cfg => exact applyDOP_price_ge_of_latency_zero cfg rw hLat r
  have h2 : rw.price afterDop ≤
      rw.price (match grant with | none => afterDop | some mg => applyMemoryGrant mg afterDop) := by
    cases grant with
    | none => exact Nat.le_refl _
    | some mg => exact applyMemoryGrant_price_ge_of_peak_zero mg rw hPeak afterDop
  exact Nat.le_trans h1 h2

/-- Multi-root structural lower bound lifted to feedback-snapshot pricing when
    `rw.latency = 0` and `rw.peakMemory = 0`. -/
theorem multiRootPriceLowerBound_feedback_admissible (snap : FeedbackSnapshot) (planSig : Nat)
    (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (rw : ResourceWeights) (hLat : rw.latency = 0) (hPeak : rw.peakMemory = 0) :
    LowerBound (fun m => snap.pricePolicy planSig s w sz ov rw m defaultCharge)
      (multiRootPriceLowerBound s w sz rw) := by
  intro m
  dsimp only [FeedbackSnapshot.pricePolicy, FeedbackSnapshot.policyResources, FeedbackSnapshot.applyFixed]
  rw [chargeMultiRootPlan_default]
  exact Nat.le_trans
    (multiRootPriceLowerBound_admissible_shared s w sz ov rw m)
    (price_le_applyEnv_of_lat_peak_zero _ _ rw hLat hPeak _)

end SummonDB.Cost
