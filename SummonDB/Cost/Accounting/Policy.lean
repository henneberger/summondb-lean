import SummonDB.Cost.Accounting.MultiRoot

namespace SummonDB.Cost
open DAG

/-- Local pricing sees the same relative input estimates as the logical node.
Only the charge may vary with implementation. Cardinalities remain unchanged. -/
abbrev Charge := Nat → DAG.Node → (Nat → ResourceEstimate) → ResourceEstimate → ResourceVector

/-- Pointwise order on `Charge` functions with fixed estimates. -/
def Charge.le (c₁ c₂ : Charge) : Prop :=
  ∀ offset n get e, c₁ offset n get e ≤ c₂ offset n get e

/-- Default logical charge: uses each node's logical `ResourceEstimate.resources`. -/
def defaultCharge : Charge := fun _ _ _ e => e.resources

private def account (charge : Charge) : Nat → Graph → List ResourceEstimate → ResourceVector
  | offset, n :: g, e :: es =>
    (charge offset n (read es) e).serial (account charge (offset + 1) g es)
  | _, _, _ => .zero

private def accountShared (ov : SharingOverhead) (charge : Charge) :
    Nat → Graph → List ResourceEstimate → List Nat → ResourceVector
  | offset, n :: g, e :: es, counts =>
    let loc := charge offset n (read es) e
    (sharedNodeResources ov e.rows loc (counts.headD 0)).serial
      (accountShared ov charge (offset + 1) g es counts.tail)
  | _, _, _, _ => .zero

private def accountSerial (charge : Charge) :
    Nat → Graph → List ResourceEstimate → List Nat → ResourceVector
  | offset, n :: g, e :: es, counts =>
    let loc := charge offset n (read es) e
    (loc.repeatSerial (counts.headD 0)).serial
      (accountSerial charge (offset + 1) g es counts.tail)
  | _, _, _, _ => .zero

def chargeCached (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph)
    (entries : List ResourceEstimate) (_h : entries = tabulate (Node.resourceEstimate s w sz) g)
    (charge : Charge) : ResourceVector :=
  account charge 0 g entries

def chargePlan (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) : Charge → ResourceVector :=
  let estimates := tabulate (Node.resourceEstimate s w sz) g
  chargeCached s w sz g estimates rfl

theorem chargePlan_default (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    chargePlan s w sz g (fun _ _ _ e => e.resources) = dagAllResources s w sz g := by
  suffices ∀ offset, account (fun _ _ _ e => e.resources) offset g
      (tabulate (Node.resourceEstimate s w sz) g) = dagAllResources s w sz g from this 0
  induction g with
  | nil => intro; rfl
  | cons n g ih =>
    intro offset
    rw [dagAllResources_cons, tabulate, account, ih]
    rfl

private theorem account_mono {c₁ c₂ : Charge} (h : Charge.le c₁ c₂)
    (offset : Nat) (g : Graph) (es : List ResourceEstimate) :
    account c₁ offset g es ≤ account c₂ offset g es := by
  induction g generalizing offset es with
  | nil => exact ResourceVector.le_refl _
  | cons n g ih =>
    cases es with
    | nil => exact ResourceVector.le_refl _
    | cons e es =>
      exact ResourceVector.serial_le_serial (h offset n (read es) e) (ih (offset + 1) es)

/-- Monotonicity of `allNodes` policy charging with fixed cached estimates. -/
theorem chargeCached_mono (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph)
    (entries : List ResourceEstimate) (he : entries = tabulate (Node.resourceEstimate s w sz) g)
    {c₁ c₂ : Charge} (hc : Charge.le c₁ c₂) :
    chargeCached s w sz g entries he c₁ ≤ chargeCached s w sz g entries he c₂ :=
  account_mono hc 0 g entries

/-- Monotonicity of `allNodes` policy charging. -/
theorem chargePlan_mono (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph)
    {c₁ c₂ : Charge} (hc : Charge.le c₁ c₂) :
    chargePlan s w sz g c₁ ≤ chargePlan s w sz g c₂ :=
  chargeCached_mono s w sz g _ rfl hc

/-- Multi-root shared policy-aware charging reusing cached estimates (0 re-estimation calls).
    Combines per-node physical producer `charge` with `SharingOverhead` materialization and
    per-consumer read charges driven by `multiRootDirectCounts m`. -/
def chargeMultiRootCached (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (m : MultiRoot) (entries : List ResourceEstimate)
    (_h : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) : ResourceVector :=
  accountShared ov charge 0 m.graph entries (multiRootDirectCounts m)

def chargeMultiRootPlan (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (m : MultiRoot) : Charge → ResourceVector :=
  let estimates := tabulate (Node.resourceEstimate s w sz) m.graph
  chargeMultiRootCached s w sz ov m estimates rfl

/-- Multi-root serial (recomputation) policy-aware charging reusing cached estimates. -/
def chargeMultiRootSerialCached (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) (entries : List ResourceEstimate)
    (_h : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    (charge : Charge) : ResourceVector :=
  accountSerial charge 0 m.graph entries (multiRootPathCounts m)

def chargeMultiRootSerialPlan (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) : Charge → ResourceVector :=
  let estimates := tabulate (Node.resourceEstimate s w sz) m.graph
  chargeMultiRootSerialCached s w sz m estimates rfl

theorem chargeMultiRootCached_eq_plan (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph) (charge : Charge) :
    chargeMultiRootCached s w sz ov m entries he charge =
      chargeMultiRootPlan s w sz ov m charge := by
  subst he; rfl

theorem chargeMultiRootSerialCached_eq_plan (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph) (charge : Charge) :
    chargeMultiRootSerialCached s w sz m entries he charge =
      chargeMultiRootSerialPlan s w sz m charge := by
  subst he; rfl

/-- Default policy compatibility: under `defaultCharge`, multi-root policy charging equals
    `multiRootSharedResources`. -/
theorem chargeMultiRootPlan_default (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) :
    chargeMultiRootPlan s w sz ov m defaultCharge = multiRootSharedResources s w sz ov m := by
  suffices ∀ offset d, accountShared ov defaultCharge offset m.graph
      (tabulate (Node.resourceEstimate s w sz) m.graph) (directCountsFrom d m.graph) =
      sharedFrom s w sz ov d m.graph from this 0 (multiRootDemand m.roots)
  induction m.graph with
  | nil => intro _ _; rfl
  | cons n g ih =>
    intro offset d
    rw [sharedFrom_cons, tabulate, directCountsFrom, accountShared, List.headD_cons, List.tail_cons, ih]
    rfl

/-- Single-output reduction: on `MultiRoot.single g` under `defaultCharge`, multi-root policy
    charging equals single-root `sharedResources`. -/
theorem chargeMultiRootPlan_default_single (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (g : Graph) :
    chargeMultiRootPlan s w sz ov (.single g) defaultCharge = sharedResources s w sz ov g := by
  rw [chargeMultiRootPlan_default, multiRootSharedResources_single]

/-- Default policy compatibility for serial recomputation. -/
theorem chargeMultiRootSerialPlan_default (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) :
    chargeMultiRootSerialPlan s w sz m defaultCharge = multiRootSerialResources s w sz m := by
  suffices ∀ offset d, accountSerial defaultCharge offset m.graph
      (tabulate (Node.resourceEstimate s w sz) m.graph) (pathCountsFrom d m.graph) =
      serialFrom s w sz d m.graph from this 0 (multiRootDemand m.roots)
  induction m.graph with
  | nil => intro _ _; rfl
  | cons n g ih =>
    intro offset d
    rw [serialFrom_cons, tabulate, pathCountsFrom, accountSerial, List.headD_cons, List.tail_cons, ih]
    rfl

/-- Empty roots produce zero resources for any policy `charge` and `SharingOverhead`. -/
theorem chargeMultiRootPlan_empty_roots (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (g : Graph) (charge : Charge) :
    chargeMultiRootPlan s w sz ov ⟨g, []⟩ charge = .zero := by
  unfold chargeMultiRootPlan chargeMultiRootCached
  rw [multiRootDirectCounts_empty_roots]
  suffices ∀ offset es, accountShared ov charge offset g es (List.replicate g.length 0) = .zero from
    this 0 _
  induction g with
  | nil => intro _ _; rfl
  | cons n g ih =>
    intro offset es
    cases es with
    | nil => rfl
    | cons e es =>
      simp only [List.length_cons, List.replicate_succ, accountShared, List.headD_cons,
        List.tail_cons, sharedNodeResources_zero_consumers, ResourceVector.serial_zero_left]
      exact ih (offset + 1) es

/-- Under zero sharing overhead, multi-root policy charging never exceeds `allNodes` `chargePlan`. -/
theorem chargeMultiRootPlan_zero_le_chargePlan (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) (charge : Charge) :
    chargeMultiRootPlan s w sz .zero m charge ≤ chargePlan s w sz m.graph charge := by
  unfold chargeMultiRootPlan chargeMultiRootCached chargePlan chargeCached
  suffices ∀ offset es counts,
      accountShared .zero charge offset m.graph es counts ≤ account charge offset m.graph es from
    this 0 _ _
  induction m.graph with
  | nil => intro _ _ _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro offset es counts
    cases es with
    | nil => exact ResourceVector.le_refl _
    | cons e es =>
      simp only [accountShared, account, sharedNodeResources_zero_overhead]
      apply ResourceVector.serial_le_serial
      · split
        · exact ResourceVector.zero_le _
        · exact ResourceVector.le_refl _
      · exact ih (offset + 1) es counts.tail

/-- Single-output / all-live reduction to `chargePlan`: when `ov = .zero` and every node is
    reachable from `m.roots`, multi-root policy charging equals `chargePlan` for ANY `charge`. -/
theorem chargeMultiRootPlan_zero_allLive_eq_chargePlan (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) (charge : Charge)
    (hlive : (multiRootDirectCounts m).all (· > 0) = true) :
    chargeMultiRootPlan s w sz .zero m charge = chargePlan s w sz m.graph charge := by
  unfold chargeMultiRootPlan chargeMultiRootCached chargePlan chargeCached
  suffices ∀ offset es counts, counts.length = m.graph.length → counts.all (· > 0) = true →
      accountShared .zero charge offset m.graph es counts = account charge offset m.graph es from
    this 0 _ _ (multiRootDirectCounts_length m) hlive
  induction m.graph with
  | nil => intro _ _ _ _ _; rfl
  | cons n g ih =>
    intro offset es counts hlen hall
    cases counts with
    | nil => simp at hlen
    | cons c cs =>
      cases es with
      | nil => rfl
      | cons e es =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        have hc : c ≠ 0 := by omega
        simp only [accountShared, account, List.headD_cons, List.tail_cons,
          sharedNodeResources_zero_overhead, hc, ↓reduceIte]
        rw [ih (offset + 1) es cs (by simpa using hlen) hall.2]

/-- No-sharing all-live reduction to `chargePlan`: when every node has direct consumer count `1`,
    multi-root policy charging equals `chargePlan` for ANY `SharingOverhead` and ANY `charge`. -/
theorem chargeMultiRootPlan_allUnit_eq_chargePlan (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (charge : Charge)
    (hunit : (multiRootDirectCounts m).all (· == 1) = true) :
    chargeMultiRootPlan s w sz ov m charge = chargePlan s w sz m.graph charge := by
  unfold chargeMultiRootPlan chargeMultiRootCached chargePlan chargeCached
  suffices ∀ offset es counts, counts.length = m.graph.length → counts.all (· == 1) = true →
      accountShared ov charge offset m.graph es counts = account charge offset m.graph es from
    this 0 _ _ (multiRootDirectCounts_length m) hunit
  induction m.graph with
  | nil => intro _ _ _ _ _; rfl
  | cons n g ih =>
    intro offset es counts hlen hall
    cases counts with
    | nil => simp at hlen
    | cons c cs =>
      cases es with
      | nil => rfl
      | cons e es =>
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
        simp only [accountShared, account, List.headD_cons, List.tail_cons,
          hall.1, sharedNodeResources_one_consumer]
        rw [ih (offset + 1) es cs (by simpa using hlen) hall.2]

/-- Pure build-once shared policy charging never exceeds serial recomputation under the same `charge`. -/
theorem chargeMultiRootPlan_zero_le_serial (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) (charge : Charge) :
    chargeMultiRootPlan s w sz .zero m charge ≤ chargeMultiRootSerialPlan s w sz m charge := by
  unfold chargeMultiRootPlan chargeMultiRootCached chargeMultiRootSerialPlan chargeMultiRootSerialCached
  have hrel := multiRootDirectCounts_zero_iff_pathCounts_zero m
  suffices ∀ offset es dc pc, List.Forall₂ (fun a b => a = 0 ↔ b = 0) dc pc →
      accountShared .zero charge offset m.graph es dc ≤ accountSerial charge offset m.graph es pc from
    this 0 _ _ _ hrel
  induction m.graph with
  | nil => intro _ _ _ _ _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro offset es dc pc hrel
    cases es with
    | nil => exact ResourceVector.le_refl _
    | cons e es =>
      cases hrel with
      | nil =>
        simp only [accountShared, accountSerial, List.headD_nil, List.tail_nil,
          sharedNodeResources_zero_overhead, ↓reduceIte, ResourceVector.repeatSerial_zero]
        exact ResourceVector.serial_le_serial (ResourceVector.le_refl _)
          (ih (offset + 1) es [] [] List.Forall₂.nil)
      | @cons a b l₁ l₂ h0 htail =>
        simp only [accountShared, accountSerial, List.headD_cons, List.tail_cons,
          sharedNodeResources_zero_overhead]
        apply ResourceVector.serial_le_serial
        · by_cases hz : a = 0
          · have hz2 : b = 0 := h0.mp hz
            simp [hz, hz2, ResourceVector.repeatSerial_zero, ResourceVector.le_refl]
          · have hz2 : b ≠ 0 := fun heq => hz (h0.mpr heq)
            have hpos : 1 ≤ b := by omega
            simp only [hz, ↓reduceIte]
            have hstep := ResourceVector.repeatSerial_le_repeatSerial hpos
              (ResourceVector.le_refl (charge offset n (read es) e))
            rw [ResourceVector.repeatSerial_one] at hstep
            exact hstep
        · exact ih (offset + 1) es l₁ l₂ htail

private theorem accountShared_mono_charge (ov : SharingOverhead) {c₁ c₂ : Charge}
    (hc : Charge.le c₁ c₂) (offset : Nat) (g : Graph) (es : List ResourceEstimate)
    (counts : List Nat) :
    accountShared ov c₁ offset g es counts ≤ accountShared ov c₂ offset g es counts := by
  induction g generalizing offset es counts with
  | nil => exact ResourceVector.le_refl _
  | cons n g ih =>
    cases es with
    | nil => exact ResourceVector.le_refl _
    | cons e es =>
      exact ResourceVector.serial_le_serial
        (sharedNodeResources_mono_loc ov e.rows (hc offset n (read es) e) (counts.headD 0))
        (ih (offset + 1) es counts.tail)

private theorem accountShared_mono_overhead {ov₁ ov₂ : SharingOverhead}
    (hov : SharingOverhead.le ov₁ ov₂) (charge : Charge) (offset : Nat) (g : Graph)
    (es : List ResourceEstimate) (counts : List Nat) :
    accountShared ov₁ charge offset g es counts ≤ accountShared ov₂ charge offset g es counts := by
  induction g generalizing offset es counts with
  | nil => exact ResourceVector.le_refl _
  | cons n g ih =>
    cases es with
    | nil => exact ResourceVector.le_refl _
    | cons e es =>
      exact ResourceVector.serial_le_serial
        (sharedNodeResources_mono_overhead hov e.rows (charge offset n (read es) e) (counts.headD 0))
        (ih (offset + 1) es counts.tail)

/-- Monotonicity of multi-root policy charging in `Charge` with fixed cached estimates. -/
theorem chargeMultiRootCached_mono_charge (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    {c₁ c₂ : Charge} (hc : Charge.le c₁ c₂) :
    chargeMultiRootCached s w sz ov m entries he c₁ ≤
      chargeMultiRootCached s w sz ov m entries he c₂ :=
  accountShared_mono_charge ov hc 0 m.graph entries (multiRootDirectCounts m)

theorem chargeMultiRootPlan_mono_charge (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) {c₁ c₂ : Charge} (hc : Charge.le c₁ c₂) :
    chargeMultiRootPlan s w sz ov m c₁ ≤ chargeMultiRootPlan s w sz ov m c₂ :=
  chargeMultiRootCached_mono_charge s w sz ov m _ rfl hc

/-- Monotonicity of multi-root policy charging in `SharingOverhead` with fixed cached estimates. -/
theorem chargeMultiRootCached_mono_overhead (s : Stats) (w : Weights) (sz : RowSizing)
    {ov₁ ov₂ : SharingOverhead} (hov : SharingOverhead.le ov₁ ov₂) (m : MultiRoot)
    (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph) (charge : Charge) :
    chargeMultiRootCached s w sz ov₁ m entries he charge ≤
      chargeMultiRootCached s w sz ov₂ m entries he charge :=
  accountShared_mono_overhead hov charge 0 m.graph entries (multiRootDirectCounts m)

/-! ### Estimator call-count instrumentation for cached vs. uncached pricing -/

/-- Instrumented tabulation returning `(entries, estimatorCallCount)`. -/
def tabulateCounted {α : Type} [Inhabited α] (step : Transfer α) : Graph → List α × Nat
  | [] => ([], 0)
  | n :: g =>
    let (es, k) := tabulateCounted step g
    (step (read es) n :: es, k + 1)

theorem tabulateCounted_entries {α : Type} [Inhabited α] (step : Transfer α) (g : Graph) :
    (tabulateCounted step g).1 = tabulate step g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [tabulateCounted, tabulate]
    rw [← ih]

theorem tabulateCounted_calls {α : Type} [Inhabited α] (step : Transfer α) (g : Graph) :
    (tabulateCounted step g).2 = g.length := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [tabulateCounted, List.length_cons, ih]

/-- Evaluate a batch of physical policies on `m` using a single cached tabulation pass,
    returning `(results, estimatorCallCount)`. -/
def pricePoliciesCached (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (m : MultiRoot) (policies : List Charge) : List ResourceVector × Nat :=
  let (entries, calls) := tabulateCounted (Node.resourceEstimate s w sz) m.graph
  let results := policies.map fun c =>
    accountShared ov c 0 m.graph entries (multiRootDirectCounts m)
  (results, calls)

/-- Evaluate a batch of physical policies on `m` by retabulating for each policy,
    returning `(results, estimatorCallCount)`. -/
def pricePoliciesUncached (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (m : MultiRoot) (policies : List Charge) : List ResourceVector × Nat :=
  policies.foldr (fun c (acc, total) =>
    let (entries, calls) := tabulateCounted (Node.resourceEstimate s w sz) m.graph
    (accountShared ov c 0 m.graph entries (multiRootDirectCounts m) :: acc, calls + total))
    ([], 0)

/-- Cached batch pricing produces the exact same resource vectors as uncached pricing. -/
theorem pricePoliciesCached_eq_uncached_results (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (policies : List Charge) :
    (pricePoliciesCached s w sz ov m policies).1 =
      (pricePoliciesUncached s w sz ov m policies).1 := by
  unfold pricePoliciesCached pricePoliciesUncached
  induction policies with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldr_cons]
    congr 1

/-- Cached batch pricing invokes `Node.resourceEstimate` exactly `m.graph.length` times,
    independent of the number of policies evaluated. -/
theorem pricePoliciesCached_calls (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (policies : List Charge) :
    (pricePoliciesCached s w sz ov m policies).2 = m.graph.length := by
  unfold pricePoliciesCached
  exact tabulateCounted_calls (Node.resourceEstimate s w sz) m.graph

/-- Uncached batch pricing invokes `Node.resourceEstimate` `policies.length * m.graph.length` times. -/
theorem pricePoliciesUncached_calls (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (policies : List Charge) :
    (pricePoliciesUncached s w sz ov m policies).2 = policies.length * m.graph.length := by
  unfold pricePoliciesUncached
  induction policies with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.succ_mul]
    rw [ih, tabulateCounted_calls, Nat.add_comm]

/-! ### Unused-node invariance for policy-aware multi-root charging -/

private theorem accountShared_congr_live (ov : SharingOverhead) {c₁ c₂ : Charge}
    (offset : Nat) (g : Graph) (es : List ResourceEstimate) (counts : List Nat)
    (h : ∀ k n get e cnt, counts[k]? = some cnt → 0 < cnt →
      c₁ (offset + k) n get e = c₂ (offset + k) n get e) :
    accountShared ov c₁ offset g es counts = accountShared ov c₂ offset g es counts := by
  induction g generalizing offset es counts with
  | nil => rfl
  | cons n g ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      simp only [accountShared]
      congr 1
      · cases counts with
        | nil =>
          simp [List.headD_nil, sharedNodeResources_zero_consumers]
        | cons cnt rest =>
          simp only [List.headD_cons]
          by_cases h0 : cnt = 0
          · subst h0; simp [sharedNodeResources_zero_consumers]
          · have hpos : 0 < cnt := Nat.pos_of_ne_zero h0
            have heq := h 0 n (read es) e cnt (by simp) hpos
            simp only [Nat.add_zero] at heq
            rw [heq]
      · apply ih (offset + 1) es counts.tail
        intro k n' get' e' cnt' hget hpos
        cases counts with
        | nil => simp at hget
        | cons c rest =>
          simp only [List.tail_cons] at hget
          have hget' : (c :: rest)[k + 1]? = some cnt' := by simpa using hget
          have heq := h (k + 1) n' get' e' cnt' hget' hpos
          have hidx : offset + (k + 1) = offset + 1 + k := by omega
          rwa [hidx] at heq

/-- Unused-node invariance: changing a policy's `Charge` on unused (unreachable, count = 0)
    nodes leaves `chargeMultiRootCached` completely unchanged. -/
theorem chargeMultiRootCached_congr_live (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) (entries : List ResourceEstimate)
    (he : entries = tabulate (Node.resourceEstimate s w sz) m.graph)
    {c₁ c₂ : Charge}
    (h : ∀ offset n get e cnt, (multiRootDirectCounts m)[offset]? = some cnt → 0 < cnt →
      c₁ offset n get e = c₂ offset n get e) :
    chargeMultiRootCached s w sz ov m entries he c₁ =
      chargeMultiRootCached s w sz ov m entries he c₂ := by
  unfold chargeMultiRootCached
  apply accountShared_congr_live
  intro k n get e cnt hget hpos
  simpa using h k n get e cnt hget hpos

/-- Unused-node invariance for `chargeMultiRootPlan`: policies that agree on all live nodes
    produce the exact same resource vector regardless of charges on unused nodes. -/
theorem chargeMultiRootPlan_congr_live (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot) {c₁ c₂ : Charge}
    (h : ∀ offset n get e cnt, (multiRootDirectCounts m)[offset]? = some cnt → 0 < cnt →
      c₁ offset n get e = c₂ offset n get e) :
    chargeMultiRootPlan s w sz ov m c₁ = chargeMultiRootPlan s w sz ov m c₂ :=
  chargeMultiRootCached_congr_live s w sz ov m _ rfl h

end SummonDB.Cost
