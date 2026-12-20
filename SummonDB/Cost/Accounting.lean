import SummonDB.Cost.Operators.Resources
import SummonDB.Cost.Model

namespace SummonDB.Cost

open DAG

/-- Root demand: only index 0 (the graph output) is demanded once. -/
def rootDemand : Nat → Nat := fun i => if i = 0 then 1 else 0

/-- Unit demand on a single relative offset `k`. -/
def unitDemand (k : Nat) : Nat → Nat := fun i => if i = k then 1 else 0

/-- Propagate tree-unfolded path multiplicity across head node `n`:
    each execution of `n` evaluates every reference `j ∈ n.refs`. -/
def stepPathDemand (d : Nat → Nat) (n : Node) : Nat → Nat :=
  fun j => d (j + 1) + d 0 * n.refs.count j

/-- Propagate direct consumer multiplicity in a shared DAG:
    a reachable head node (`d 0 > 0`) executes once and contributes its direct references. -/
def stepDirectDemand (d : Nat → Nat) (n : Node) : Nat → Nat :=
  fun j => d (j + 1) + if d 0 = 0 then 0 else n.refs.count j

/-- Tree-unfolded path multiplicity for every node in `g` starting from demand `d`. -/
def pathCountsFrom (d : Nat → Nat) : Graph → List Nat
  | [] => []
  | n :: g => d 0 :: pathCountsFrom (stepPathDemand d n) g

/-- Direct consumer count for every node in `g` starting from demand `d`. -/
def directCountsFrom (d : Nat → Nat) : Graph → List Nat
  | [] => []
  | n :: g => d 0 :: directCountsFrom (stepDirectDemand d n) g

def pathCounts (g : Graph) : List Nat := pathCountsFrom rootDemand g
def directCounts (g : Graph) : List Nat := directCountsFrom rootDemand g

theorem pathCountsFrom_length (d : Nat → Nat) (g : Graph) :
    (pathCountsFrom d g).length = g.length := by
  induction g generalizing d with
  | nil => rfl
  | cons n g ih => simp [pathCountsFrom, ih]

theorem directCountsFrom_length (d : Nat → Nat) (g : Graph) :
    (directCountsFrom d g).length = g.length := by
  induction g generalizing d with
  | nil => rfl
  | cons n g ih => simp [directCountsFrom, ih]

theorem stepDirectDemand_le_stepPathDemand {d₁ d₂ : Nat → Nat} (h : ∀ i, d₁ i ≤ d₂ i)
    (n : Node) (j : Nat) :
    stepDirectDemand d₁ n j ≤ stepPathDemand d₂ n j := by
  unfold stepDirectDemand stepPathDemand
  have h1 := h (j + 1)
  have h0 := h 0
  split
  · omega
  · next hne =>
    have hpos : 1 ≤ d₂ 0 := by omega
    have hmul : n.refs.count j ≤ d₂ 0 * n.refs.count j := Nat.le_mul_of_pos_left _ hpos
    omega

theorem stepDirectDemand_zero_iff {d₁ d₂ : Nat → Nat} (h : ∀ i, d₁ i = 0 ↔ d₂ i = 0)
    (n : Node) (j : Nat) :
    stepDirectDemand d₁ n j = 0 ↔ stepPathDemand d₂ n j = 0 := by
  unfold stepDirectDemand stepPathDemand
  have h1 := h (j + 1)
  have h0 := h 0
  by_cases hz : d₁ 0 = 0
  · have hz2 : d₂ 0 = 0 := h0.mp hz
    simp [hz, hz2, h1]
  · have hz2 : d₂ 0 ≠ 0 := fun heq => hz (h0.mpr heq)
    simp only [hz, ↓reduceIte, Nat.add_eq_zero_iff, Nat.mul_eq_zero, hz2, false_or]
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, b⟩⟩

private theorem directCountsFrom_rel_pathCountsFrom (R : Nat → Nat → Prop)
    (hstep : ∀ {d₁ d₂ : Nat → Nat}, (∀ i, R (d₁ i) (d₂ i)) →
      ∀ n j, R (stepDirectDemand d₁ n j) (stepPathDemand d₂ n j))
    {d₁ d₂ : Nat → Nat} (h : ∀ i, R (d₁ i) (d₂ i)) (g : Graph) :
    List.Forall₂ R (directCountsFrom d₁ g) (pathCountsFrom d₂ g) := by
  induction g generalizing d₁ d₂ with
  | nil => exact List.Forall₂.nil
  | cons n g ih =>
    exact List.Forall₂.cons (h 0) (ih (hstep h n))

/-- Every node's direct consumer count is bounded above by its tree-unfolded path count. -/
theorem directCounts_le_pathCounts (g : Graph) :
    List.Forall₂ (· ≤ ·) (directCounts g) (pathCounts g) :=
  directCountsFrom_rel_pathCountsFrom (· ≤ ·) stepDirectDemand_le_stepPathDemand
    (fun _ => Nat.le_refl _) g

/-- A node is reachable under direct shared demand iff it is reachable under path demand. -/
theorem directCounts_zero_iff_pathCounts_zero (g : Graph) :
    List.Forall₂ (fun a b => a = 0 ↔ b = 0) (directCounts g) (pathCounts g) :=
  directCountsFrom_rel_pathCountsFrom (fun a b => a = 0 ↔ b = 0) stepDirectDemand_zero_iff
    (fun _ => Iff.rfl) g

/-- A graph is tree-structured (no shared reachable producer) when every node has at most 1 path from root. -/
def isTree (g : Graph) : Bool := (pathCounts g).all (· ≤ 1)

/-- Local tabulated resource vector for the head node `n` over suffix `g`. -/
def headLocalResources (s : Stats) (w : Weights) (sz : RowSizing := {})
    (n : Node) (g : Graph) : ResourceEstimate :=
  Node.resourceEstimate s w sz (read (tabulate (Node.resourceEstimate s w sz) g)) n

private def sumEstimates (charge : ResourceEstimate → Nat → ResourceVector) :
    List ResourceEstimate → List Nat → ResourceVector
  | [], _ => .zero
  | x :: xs, counts =>
    (charge x (counts.headD 0)).serial (sumEstimates charge xs counts.tail)

def dagAllResources (s : Stats) (w : Weights) (sz : RowSizing := {}) (g : Graph) : ResourceVector :=
  sumEstimates (fun e _ => e.resources) (tabulate (Node.resourceEstimate s w sz) g) []

theorem dagAllResources_cons (s : Stats) (w : Weights) (sz : RowSizing) (n : Node) (g : Graph) :
    dagAllResources s w sz (n :: g) =
      (headLocalResources s w sz n g).resources.serial (dagAllResources s w sz g) := rfl

/-- Exact compatibility with legacy `DAG.cost`: all-nodes DAG work equals `DAG.cost`. -/
theorem dagAllResources_work_eq_cost (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    (dagAllResources s w sz g).work = DAG.cost s w g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    rw [dagAllResources_cons, DAG.cost_cons]
    change (headLocalResources s w sz n g).resources.work + (dagAllResources s w sz g).work =
      (n.localCost s w (read (tabulate (Node.localCost s w) g))).cost + DAG.cost s w g
    rw [ih]
    have hhead : (headLocalResources s w sz n g).resources.work =
        (n.localCost s w (read (tabulate (Node.localCost s w) g))).cost := by
      have h0 := resourceEstimate_work_eq_localCost s w sz (n :: g) 0
      simpa [headLocalResources, tabulate, DAG.read] using h0
    rw [hhead]

/-- Mode 2a: Top-down serial (tree-unfolded / unshared) resource accounting parameterized by demand. -/
def serialFrom (s : Stats) (w : Weights) (sz : RowSizing := {})
    (d : Nat → Nat) (g : Graph) : ResourceVector :=
  sumEstimates (fun e n => e.resources.repeatSerial n) (tabulate (Node.resourceEstimate s w sz) g)
    (pathCountsFrom d g)

theorem serialFrom_cons (s : Stats) (w : Weights) (sz : RowSizing) (d : Nat → Nat)
    (n : Node) (g : Graph) :
    serialFrom s w sz d (n :: g) =
      ((headLocalResources s w sz n g).resources.repeatSerial (d 0)).serial
        (serialFrom s w sz (stepPathDemand d n) g) := rfl

/-- Top-down serial (tree-unfolded / unshared) resources from root. -/
def serialResources (s : Stats) (w : Weights) (sz : RowSizing := {}) (g : Graph) : ResourceVector :=
  serialFrom s w sz rootDemand g

theorem serialFrom_congr (s : Stats) (w : Weights) (sz : RowSizing)
    {d₁ d₂ : Nat → Nat} (h : ∀ i, d₁ i = d₂ i) (g : Graph) :
    serialFrom s w sz d₁ g = serialFrom s w sz d₂ g := by
  induction g generalizing d₁ d₂ with
  | nil => rfl
  | cons n g ih =>
    simp only [serialFrom_cons, h 0]
    congr 1
    apply ih
    intro j
    simp only [stepPathDemand, h (j + 1), h 0]

theorem serialFrom_zero (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    serialFrom s w sz (fun _ => 0) g = .zero := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [serialFrom_cons, ResourceVector.repeatSerial_zero, ResourceVector.serial_zero_left]
    rw [serialFrom_congr s w sz (d₂ := fun _ => 0)]
    · exact ih
    · intro j; simp [stepPathDemand]

theorem serialFrom_add (s : Stats) (w : Weights) (sz : RowSizing)
    (d₁ d₂ : Nat → Nat) (g : Graph) :
    serialFrom s w sz (fun i => d₁ i + d₂ i) g =
      (serialFrom s w sz d₁ g).serial (serialFrom s w sz d₂ g) := by
  induction g generalizing d₁ d₂ with
  | nil => simp [serialFrom, tabulate, sumEstimates, ResourceVector.serial_zero_left]
  | cons n g ih =>
    simp only [serialFrom_cons]
    rw [ResourceVector.repeatSerial_add]
    have hstep : serialFrom s w sz (stepPathDemand (fun i => d₁ i + d₂ i) n) g =
        serialFrom s w sz (fun j => stepPathDemand d₁ n j + stepPathDemand d₂ n j) g := by
      apply serialFrom_congr
      intro j
      simp only [stepPathDemand, Nat.add_mul]
      omega
    rw [hstep, ih (stepPathDemand d₁ n) (stepPathDemand d₂ n)]
    set a := (headLocalResources s w sz n g).resources.repeatSerial (d₁ 0)
    set b := (headLocalResources s w sz n g).resources.repeatSerial (d₂ 0)
    set c := serialFrom s w sz (stepPathDemand d₁ n) g
    set e := serialFrom s w sz (stepPathDemand d₂ n) g
    rw [ResourceVector.serial_assoc, ← ResourceVector.serial_assoc b c e,
        ResourceVector.serial_comm b c, ResourceVector.serial_assoc c b e,
        ← ResourceVector.serial_assoc a c]

theorem serialFrom_mul (s : Stats) (w : Weights) (sz : RowSizing)
    (k : Nat) (d : Nat → Nat) (g : Graph) :
    serialFrom s w sz (fun i => k * d i) g =
      (serialFrom s w sz d g).repeatSerial k := by
  induction g generalizing d with
  | nil => simp [serialFrom, tabulate, sumEstimates, ResourceVector.repeatSerial_zero_vec]
  | cons n g ih =>
    simp only [serialFrom_cons]
    rw [ResourceVector.repeatSerial_serial, ResourceVector.repeatSerial_mul]
    congr 1
    have hstep : serialFrom s w sz (stepPathDemand (fun i => k * d i) n) g =
        serialFrom s w sz (fun j => k * stepPathDemand d n j) g := by
      apply serialFrom_congr
      intro j
      simp only [stepPathDemand, Nat.mul_add, Nat.mul_assoc]
    rw [hstep, ih]

private theorem serialFrom_refs_foldl (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) (refs : List Nat) (acc : ResourceVector) :
    refs.foldl (fun a j => a.serial (serialFrom s w sz (unitDemand j) g)) acc =
      acc.serial (serialFrom s w sz (fun j => refs.count j) g) := by
  induction refs generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.count_nil]
    rw [serialFrom_zero, ResourceVector.serial_zero_right]
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [ih, ResourceVector.serial_assoc]
    congr 1
    have hcount : serialFrom s w sz (fun j => (r :: rs).count j) g =
        serialFrom s w sz (fun j => unitDemand r j + rs.count j) g := by
      apply serialFrom_congr
      intro j
      simp only [unitDemand, List.count_cons, beq_iff_eq]
      by_cases h : r = j
      · subst h; simp [Nat.add_comm]
      · have hne : j ≠ r := Ne.symm h
        simp [h, hne]
    rw [hcount, serialFrom_add]

/-- Entry used by bottom-up compositional `tabulate` aggregations. -/
abbrev AggEntry := ResourceEstimate

/-- Mode 2b: Bottom-up compositional serial (tree-unfolded) transfer function. -/
def serialTreeStep (s : Stats) (w : Weights) (sz : RowSizing := {})
    (get : Nat → AggEntry) (n : Node) : AggEntry :=
  let rows := ResourceEstimate.rows ∘ get
  let out := n.cardinality s rows
  let loc := Node.localResources s w sz rows out n
  let kids := n.refs.foldl (fun acc j => acc.serial (get j).resources) .zero
  ⟨out, loc.serial kids⟩

def serialTreeResources (s : Stats) (w : Weights) (sz : RowSizing := {}) (g : Graph) :
    ResourceVector :=
  (read (tabulate (serialTreeStep s w sz) g) 0).resources

theorem serialTree_rows (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) (i : Nat) :
    (read (tabulate (serialTreeStep s w sz) g) i).rows =
      read (tabulate (Node.cardinality s) g) i :=
  tabulate_proj_eq_cardinality s ResourceEstimate.rows (serialTreeStep s w sz)
    rfl (fun _ _ => rfl) g i

/-- Bottom-up serial tree accounting equals top-down path-multiplicity accounting at every node. -/
theorem serialTree_eq_serialFrom_unit (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) (i : Nat) :
    (DAG.read (tabulate (serialTreeStep s w sz) g) i).resources =
      serialFrom s w sz (unitDemand i) g := by
  induction g generalizing i with
  | nil => simp [tabulate, DAG.read, serialFrom, sumEstimates]; rfl
  | cons n g ih =>
    cases i with
    | zero =>
      simp only [tabulate, DAG.read, List.getElem?_cons_zero, Option.getD_some, serialTreeStep,
        serialFrom_cons, unitDemand, ↓reduceIte, ResourceVector.repeatSerial_one]
      have hrows : ResourceEstimate.rows ∘ DAG.read (tabulate (serialTreeStep s w sz) g) =
          ResourceEstimate.rows ∘ DAG.read (tabulate (Node.resourceEstimate s w sz) g) := by
        funext k
        simp only [Function.comp_apply, serialTree_rows, resourceEstimate_rows]
      have hloc :
          Node.localResources s w sz (ResourceEstimate.rows ∘ DAG.read (tabulate (serialTreeStep s w sz) g))
            (n.cardinality s (ResourceEstimate.rows ∘ DAG.read (tabulate (serialTreeStep s w sz) g))) n =
          (headLocalResources s w sz n g).resources := by
        simp only [headLocalResources, Node.resourceEstimate, hrows]
      rw [hloc]
      congr 1
      have hfold :
          n.refs.foldl (fun (acc : ResourceVector) (j : Nat) =>
            acc.serial (DAG.read (tabulate (serialTreeStep s w sz) g) j).resources) ResourceVector.zero =
          n.refs.foldl (fun (acc : ResourceVector) (j : Nat) =>
            acc.serial (serialFrom s w sz (unitDemand j) g)) ResourceVector.zero := by
        have hfun : (fun (acc : ResourceVector) (j : Nat) =>
            acc.serial (DAG.read (tabulate (serialTreeStep s w sz) g) j).resources) =
            (fun (acc : ResourceVector) (j : Nat) =>
            acc.serial (serialFrom s w sz (unitDemand j) g)) := by
          funext acc j; rw [ih j]
        rw [hfun]
      change n.refs.foldl (fun (acc : ResourceVector) (j : Nat) =>
        acc.serial (DAG.read (tabulate (serialTreeStep s w sz) g) j).resources) ResourceVector.zero = _
      rw [hfold, serialFrom_refs_foldl, ResourceVector.serial_zero_left]
      apply serialFrom_congr
      intro j
      simp [stepPathDemand, unitDemand]
    | succ k =>
      simp only [tabulate, DAG.read_cons, serialFrom_cons, unitDemand,
        Nat.zero_ne_add_one, ↓reduceIte, ResourceVector.repeatSerial_zero,
        ResourceVector.serial_zero_left]
      rw [ih k]
      apply serialFrom_congr
      intro j
      simp [stepPathDemand, unitDemand]

/-- Main equivalence: bottom-up compositional tree-unfolded resources equal top-down
    path-weighted serial resources for every DAG `g`. -/
theorem serialTreeResources_eq_serialResources (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) :
    serialTreeResources s w sz g = serialResources s w sz g :=
  serialTree_eq_serialFrom_unit s w sz g 0

/-- Overhead parameters for materializing and reading a shared producer (`consumers > 1`). -/
structure SharingOverhead where
  materializeWorkPerRow : Nat := 1
  readWorkPerRow : Nat := 1
  materializeBytesPerRow : Nat := 64
  readBytesPerRow : Nat := 64
  retainPeakMemory : Bool := true
  materializeSeqIOPerPage : Nat := 0
  readSeqIOPerPage : Nat := 0
  pageBytes : Nat := 4096
  deriving Repr, DecidableEq, Inhabited

namespace SharingOverhead

/-- Zero sharing overhead: pure build-once DAG accounting. -/
def zero : SharingOverhead where
  materializeWorkPerRow := 0
  readWorkPerRow := 0
  materializeBytesPerRow := 0
  readBytesPerRow := 0
  retainPeakMemory := false
  materializeSeqIOPerPage := 0
  readSeqIOPerPage := 0
  pageBytes := 4096

/-- Paged spool sharing overhead: models materializing and reading shared intermediates through paged storage. -/
def paged : SharingOverhead where
  materializeWorkPerRow := 1
  readWorkPerRow := 1
  materializeBytesPerRow := 64
  readBytesPerRow := 64
  retainPeakMemory := true
  materializeSeqIOPerPage := 1
  readSeqIOPerPage := 1
  pageBytes := 4096

def le (a b : SharingOverhead) : Prop :=
  a.materializeWorkPerRow ≤ b.materializeWorkPerRow ∧
  a.readWorkPerRow ≤ b.readWorkPerRow ∧
  a.materializeBytesPerRow ≤ b.materializeBytesPerRow ∧
  a.readBytesPerRow ≤ b.readBytesPerRow ∧
  (a.retainPeakMemory = true → b.retainPeakMemory = true) ∧
  a.materializeSeqIOPerPage ≤ b.materializeSeqIOPerPage ∧
  a.readSeqIOPerPage ≤ b.readSeqIOPerPage ∧
  a.pageBytes = b.pageBytes

end SharingOverhead

/-- One-time producer charge for a node:
    - `consumers = 0`: dead node, zero resources
    - `consumers = 1`: single consumer, streamed directly (`loc`)
    - `consumers > 1`: build charged once (`loc`) plus one-time materialization overhead. -/
def producerNodeResources (ov : SharingOverhead) (out : Nat) (loc : ResourceVector)
    (consumers : Nat) : ResourceVector :=
  if consumers = 0 then
    .zero
  else if consumers = 1 then
    loc
  else
    let matWork := out * ov.materializeWorkPerRow
    let matBytes := out * ov.materializeBytesPerRow
    let matIO := ceilDiv matBytes (max 1 ov.pageBytes) * ov.materializeSeqIOPerPage
    let matMem := if ov.retainPeakMemory then matBytes else 0
    { loc with
      work := loc.work + matWork
      seqIO := loc.seqIO + matIO
      bytes := loc.bytes + matBytes
      peakMemory := loc.peakMemory + matMem
      materialization := loc.materialization + matBytes
      latency := loc.latency + matWork + matIO }

/-- Per-consumer read unit for a materialized shared intermediate of `out` rows. -/
def consumerReadUnit (ov : SharingOverhead) (out : Nat) : ResourceVector :=
  let rdWork := out * ov.readWorkPerRow
  let rdBytes := out * ov.readBytesPerRow
  let rdIO := ceilDiv rdBytes (max 1 ov.pageBytes) * ov.readSeqIOPerPage
  { work := rdWork
    seqIO := rdIO
    bytes := rdBytes
    latency := rdWork + rdIO }

/-- Total per-consumer read charge across `consumers` readers (0 unless `consumers > 1`). -/
def consumerNodeResources (ov : SharingOverhead) (out : Nat) (consumers : Nat) : ResourceVector :=
  if consumers ≤ 1 then .zero else (consumerReadUnit ov out).repeatSerial consumers

/-- Charge a reachable node once with separate producer and per-consumer charges:
    - `consumers = 0`: dead node, zero resources
    - `consumers = 1`: single consumer, streamed directly (`loc`)
    - `consumers > 1`: shared producer — build & materialization charged once,
      plus per-consumer read cost scaled by `consumers`. -/
def sharedNodeResources (ov : SharingOverhead) (out : Nat) (loc : ResourceVector)
    (consumers : Nat) : ResourceVector :=
  (producerNodeResources ov out loc consumers).serial (consumerNodeResources ov out consumers)

theorem sharedNodeResources_eq_producer_serial_consumer (ov : SharingOverhead) (out : Nat)
    (loc : ResourceVector) (consumers : Nat) :
    sharedNodeResources ov out loc consumers =
      (producerNodeResources ov out loc consumers).serial (consumerNodeResources ov out consumers) :=
  rfl

theorem sharedNodeResources_zero_consumers (ov : SharingOverhead) (out : Nat)
    (loc : ResourceVector) :
    sharedNodeResources ov out loc 0 = .zero := by
  simp [sharedNodeResources, producerNodeResources, consumerNodeResources, ResourceVector.serial_zero_left]

theorem sharedNodeResources_one_consumer (ov : SharingOverhead) (out : Nat)
    (loc : ResourceVector) :
    sharedNodeResources ov out loc 1 = loc := by
  simp [sharedNodeResources, producerNodeResources, consumerNodeResources, ResourceVector.serial_zero_right]

theorem sharedNodeResources_zero_overhead (out : Nat) (loc : ResourceVector) (c : Nat) :
    sharedNodeResources .zero out loc c = if c = 0 then .zero else loc := by
  unfold sharedNodeResources producerNodeResources consumerNodeResources consumerReadUnit SharingOverhead.zero
  by_cases h0 : c = 0
  · simp [h0, ResourceVector.serial_zero_left]
  · by_cases h1 : c = 1
    · simp [h1, ResourceVector.serial_zero_right]
    · have hgt : ¬ c ≤ 1 := by omega
      cases loc
      simp [h0, h1, hgt, ResourceVector.repeatSerial, ResourceVector.serial]

theorem producerNodeResources_mono_overhead {ov₁ ov₂ : SharingOverhead}
    (h : SharingOverhead.le ov₁ ov₂) (out : Nat) (loc : ResourceVector) (c : Nat) :
    producerNodeResources ov₁ out loc c ≤ producerNodeResources ov₂ out loc c := by
  rcases h with ⟨hmw, _, hmb, _, hret, hmio, _, hpg⟩
  unfold producerNodeResources
  split
  · exact ResourceVector.le_refl _
  · split
    · exact ResourceVector.le_refl _
    · have hmw' := Nat.mul_le_mul_left out hmw
      have hmb' := Nat.mul_le_mul_left out hmb
      have hpages : ceilDiv (out * ov₁.materializeBytesPerRow) (max 1 ov₁.pageBytes) ≤
          ceilDiv (out * ov₂.materializeBytesPerRow) (max 1 ov₂.pageBytes) := by
        rw [hpg]; exact ceilDiv_mono_left hmb'
      have hmio' := Nat.mul_le_mul hpages hmio
      refine ⟨?_, ?_, Nat.le_refl _, ?_, ?_, Nat.le_refl _, Nat.le_refl _, ?_, ?_, Nat.le_refl _⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        by_cases h1 : ov₁.retainPeakMemory = true
        · have h2 := hret h1
          simp only [h1, h2, ↓reduceIte]
          exact Nat.add_le_add_left hmb' _
        · simp only [h1, ↓reduceIte, Nat.add_zero]
          exact Nat.le_add_right _ _
      · dsimp only; omega
      · dsimp only; omega

theorem consumerReadUnit_mono_overhead {ov₁ ov₂ : SharingOverhead}
    (h : SharingOverhead.le ov₁ ov₂) (out : Nat) :
    consumerReadUnit ov₁ out ≤ consumerReadUnit ov₂ out := by
  rcases h with ⟨_, hrw, _, hrb, _, _, hrio, hpg⟩
  unfold consumerReadUnit
  have hrw' := Nat.mul_le_mul_left out hrw
  have hrb' := Nat.mul_le_mul_left out hrb
  have hpages : ceilDiv (out * ov₁.readBytesPerRow) (max 1 ov₁.pageBytes) ≤
      ceilDiv (out * ov₂.readBytesPerRow) (max 1 ov₂.pageBytes) := by
    rw [hpg]; exact ceilDiv_mono_left hrb'
  have hrio' := Nat.mul_le_mul hpages hrio
  exact ⟨hrw', hrio', Nat.le_refl _, hrb', Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         Nat.add_le_add hrw' hrio', Nat.le_refl _, Nat.le_refl _⟩

theorem consumerNodeResources_mono_overhead {ov₁ ov₂ : SharingOverhead}
    (h : SharingOverhead.le ov₁ ov₂) (out : Nat) (c : Nat) :
    consumerNodeResources ov₁ out c ≤ consumerNodeResources ov₂ out c := by
  unfold consumerNodeResources
  split
  · exact ResourceVector.le_refl _
  · exact ResourceVector.repeatSerial_le_repeatSerial (Nat.le_refl _)
      (consumerReadUnit_mono_overhead h out)

theorem sharedNodeResources_mono_overhead {ov₁ ov₂ : SharingOverhead}
    (h : SharingOverhead.le ov₁ ov₂) (out : Nat) (loc : ResourceVector) (c : Nat) :
    sharedNodeResources ov₁ out loc c ≤ sharedNodeResources ov₂ out loc c :=
  ResourceVector.serial_le_serial
    (producerNodeResources_mono_overhead h out loc c)
    (consumerNodeResources_mono_overhead h out c)

theorem producerNodeResources_mono_loc (ov : SharingOverhead) (out : Nat)
    {loc₁ loc₂ : ResourceVector} (h : loc₁ ≤ loc₂) (c : Nat) :
    producerNodeResources ov out loc₁ c ≤ producerNodeResources ov out loc₂ c := by
  rcases h with ⟨w, s, r, bys, p, sp, st, l, m, mn⟩
  unfold producerNodeResources
  split
  · exact ResourceVector.le_refl _
  · split
    · exact ⟨w, s, r, bys, p, sp, st, l, m, mn⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, r, by dsimp only; omega,
             by dsimp only; omega, sp, st, by dsimp only; omega, by dsimp only; omega, mn⟩

theorem sharedNodeResources_mono_loc (ov : SharingOverhead) (out : Nat)
    {loc₁ loc₂ : ResourceVector} (h : loc₁ ≤ loc₂) (c : Nat) :
    sharedNodeResources ov out loc₁ c ≤ sharedNodeResources ov out loc₂ c :=
  ResourceVector.serial_le_serial
    (producerNodeResources_mono_loc ov out h c)
    (ResourceVector.le_refl _)

theorem loc_le_sharedNodeResources (ov : SharingOverhead) (out : Nat)
    (loc : ResourceVector) {c : Nat} (hc : 0 < c) :
    loc ≤ sharedNodeResources ov out loc c := by
  have hne : c ≠ 0 := Nat.ne_of_gt hc
  have hprod : loc ≤ producerNodeResources ov out loc c := by
    unfold producerNodeResources
    rw [if_neg hne]
    split
    · exact ResourceVector.le_refl _
    · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_refl _,
             Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_refl _,
             Nat.le_refl _, by dsimp only; omega, Nat.le_add_right _ _, Nat.le_refl _⟩
  exact ResourceVector.le_trans hprod (ResourceVector.le_serial_left _ _)

/-- Mode 3: Shared DAG resource accounting starting from direct consumer demand `d`. -/
def sharedFrom (s : Stats) (w : Weights) (sz : RowSizing := {})
    (ov : SharingOverhead := {}) (d : Nat → Nat) (g : Graph) : ResourceVector :=
  sumEstimates (fun e => sharedNodeResources ov e.rows e.resources)
    (tabulate (Node.resourceEstimate s w sz) g) (directCountsFrom d g)

theorem sharedFrom_cons (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (d : Nat → Nat) (n : Node) (g : Graph) :
    sharedFrom s w sz ov d (n :: g) =
      (sharedNodeResources ov (headLocalResources s w sz n g).rows
        (headLocalResources s w sz n g).resources (d 0)).serial
        (sharedFrom s w sz ov (stepDirectDemand d n) g) := rfl

/-- Shared DAG resources from root: each reachable node is built once, and shared nodes
    (`consumers > 1`) pay materialization once plus per-reader read overhead. -/
def sharedResources (s : Stats) (w : Weights) (sz : RowSizing := {})
    (ov : SharingOverhead := {}) (g : Graph) : ResourceVector :=
  sharedFrom s w sz ov rootDemand g

/-- Pure build-once shared DAG accounting with zero sharing overhead never exceeds
    serial (tree-unfolded) resources on any dimension. -/
theorem sharedBase_le_serial (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    sharedResources s w sz .zero g ≤ serialResources s w sz g := by
  suffices ∀ (d₁ d₂ : Nat → Nat), (∀ i, d₁ i = 0 ↔ d₂ i = 0) →
      sharedFrom s w sz .zero d₁ g ≤ serialFrom s w sz d₂ g by
    exact this rootDemand rootDemand (fun _ => Iff.rfl)
  induction g with
  | nil => intro _ _ _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d₁ d₂ h
    simp only [sharedFrom_cons, serialFrom_cons, sharedNodeResources_zero_overhead]
    apply ResourceVector.serial_le_serial
    · by_cases hz : d₁ 0 = 0
      · have hz2 : d₂ 0 = 0 := (h 0).mp hz
        simp [hz, hz2, ResourceVector.repeatSerial_zero, ResourceVector.le_refl]
      · have hz2 : d₂ 0 ≠ 0 := fun heq => hz ((h 0).mpr heq)
        have hpos : 1 ≤ d₂ 0 := by omega
        simp only [hz, ↓reduceIte]
        have hstep := ResourceVector.repeatSerial_le_repeatSerial hpos
          (ResourceVector.le_refl (headLocalResources s w sz n g).resources)
        rw [ResourceVector.repeatSerial_one] at hstep
        exact hstep
    · exact ih _ _ (stepDirectDemand_zero_iff h n)

/-- Pure build-once shared DAG accounting never exceeds all-nodes DAG accounting (dead nodes pay 0). -/
theorem sharedBase_le_dagAll (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    sharedResources s w sz .zero g ≤ dagAllResources s w sz g := by
  suffices ∀ (d : Nat → Nat), sharedFrom s w sz .zero d g ≤ dagAllResources s w sz g by
    exact this rootDemand
  induction g with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    simp only [sharedFrom_cons, dagAllResources_cons, sharedNodeResources_zero_overhead]
    apply ResourceVector.serial_le_serial
    · split
      · exact ResourceVector.zero_le _
      · exact ResourceVector.le_refl _
    · exact ih _

theorem sharedBase_work_le_cost (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    (sharedResources s w sz .zero g).work ≤ DAG.cost s w g := by
  rw [← dagAllResources_work_eq_cost s w sz g]
  exact (sharedBase_le_dagAll s w sz g).1

/-- When every node in `g` is live (demanded from root), pure shared DAG work equals `DAG.cost`. -/
theorem sharedBase_eq_dagAll_of_all_live (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph)
    (hlive : (directCounts g).all (· > 0) = true) :
    sharedResources s w sz .zero g = dagAllResources s w sz g := by
  suffices ∀ (d : Nat → Nat), (directCountsFrom d g).all (· > 0) = true →
      sharedFrom s w sz .zero d g = dagAllResources s w sz g by
    exact this rootDemand hlive
  clear hlive
  induction g with
  | nil => intro _ _; rfl
  | cons n g ih =>
    intro d hd
    simp only [directCountsFrom, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd
    have hne : d 0 ≠ 0 := by omega
    simp only [sharedFrom_cons, dagAllResources_cons, sharedNodeResources_zero_overhead, hne, ↓reduceIte]
    rw [ih _ hd.2]

theorem sharedBase_work_eq_cost_of_all_live (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph)
    (hlive : (directCounts g).all (· > 0) = true) :
    (sharedResources s w sz .zero g).work = DAG.cost s w g := by
  rw [sharedBase_eq_dagAll_of_all_live s w sz g hlive, dagAllResources_work_eq_cost]

/-- On any tree-structured plan (`pathCounts g` all `≤ 1`), shared DAG accounting with ANY
    sharing overhead equals serial accounting identically (zero sharing overhead is charged). -/
theorem shared_eq_serial_of_tree (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (g : Graph) (htree : isTree g = true) :
    sharedResources s w sz ov g = serialResources s w sz g := by
  suffices ∀ (d₁ d₂ : Nat → Nat),
      (∀ i, d₁ i ≤ d₂ i) →
      (∀ i, d₁ i = 0 ↔ d₂ i = 0) →
      (pathCountsFrom d₂ g).all (· ≤ 1) = true →
      sharedFrom s w sz ov d₁ g = serialFrom s w sz d₂ g by
    exact this rootDemand rootDemand (fun _ => Nat.le_refl _) (fun _ => Iff.rfl) htree
  clear htree
  induction g with
  | nil => intro _ _ _ _ _; rfl
  | cons n g ih =>
    intro d₁ d₂ hle hz ht
    simp only [pathCountsFrom, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hd2 : d₂ 0 ≤ 1 := ht.1
    have hd1 : d₁ 0 ≤ d₂ 0 := hle 0
    have h0 : d₁ 0 = d₂ 0 := by
      have hz0 := hz 0
      omega
    simp only [sharedFrom_cons, serialFrom_cons]
    congr 1
    · by_cases hzero : d₁ 0 = 0
      · have hzero2 : d₂ 0 = 0 := by omega
        rw [hzero, hzero2, sharedNodeResources_zero_consumers, ResourceVector.repeatSerial_zero]
      · have hone1 : d₁ 0 = 1 := by omega
        have hone2 : d₂ 0 = 1 := by omega
        rw [hone1, hone2, sharedNodeResources_one_consumer, ResourceVector.repeatSerial_one]
    · exact ih _ _
        (stepDirectDemand_le_stepPathDemand hle n)
        (stepDirectDemand_zero_iff hz n)
        ht.2

/-- Monotonicity of shared resources in `SharingOverhead`. -/
theorem sharedResources_mono_overhead (s : Stats) (w : Weights) (sz : RowSizing)
    {ov₁ ov₂ : SharingOverhead} (h : SharingOverhead.le ov₁ ov₂) (g : Graph) :
    sharedResources s w sz ov₁ g ≤ sharedResources s w sz ov₂ g := by
  suffices ∀ d, sharedFrom s w sz ov₁ d g ≤ sharedFrom s w sz ov₂ d g from this rootDemand
  induction g with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    simp only [sharedFrom_cons]
    exact ResourceVector.serial_le_serial (sharedNodeResources_mono_overhead h _ _ _) (ih _)

private theorem resourceEstimate_rows_fn_eq (s : Stats) (w₁ w₂ : Weights) (sz : RowSizing)
    (g : Graph) :
    ResourceEstimate.rows ∘ read (tabulate (Node.resourceEstimate s w₁ sz) g) =
      ResourceEstimate.rows ∘ read (tabulate (Node.resourceEstimate s w₂ sz) g) := by
  funext k
  simp only [Function.comp_apply, resourceEstimate_rows]

/-- Monotonicity of `headLocalResources` in legacy `Weights`. -/
theorem headLocalResources_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (n : Node) (g : Graph) :
    (headLocalResources s w₁ sz n g).resources ≤ (headLocalResources s w₂ sz n g).resources := by
  simp only [headLocalResources, Node.resourceEstimate, resourceEstimate_rows_fn_eq s w₁ w₂ sz g]
  exact Node.localResources_mono_weights s hw sz _ _ n

theorem headLocalResources_rows_eq (s : Stats) (w₁ w₂ : Weights) (sz : RowSizing)
    (n : Node) (g : Graph) :
    (headLocalResources s w₁ sz n g).rows = (headLocalResources s w₂ sz n g).rows := by
  simp only [headLocalResources, Node.resourceEstimate, resourceEstimate_rows_fn_eq s w₁ w₂ sz g]

theorem dagAllResources_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (g : Graph) :
    dagAllResources s w₁ sz g ≤ dagAllResources s w₂ sz g := by
  induction g with
  | nil => exact ResourceVector.le_refl _
  | cons n g ih =>
    exact ResourceVector.serial_le_serial (headLocalResources_mono_weights s hw sz n g) ih

theorem serialResources_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (g : Graph) :
    serialResources s w₁ sz g ≤ serialResources s w₂ sz g := by
  suffices ∀ d, serialFrom s w₁ sz d g ≤ serialFrom s w₂ sz d g from this rootDemand
  induction g with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    exact ResourceVector.serial_le_serial
      (ResourceVector.repeatSerial_le_repeatSerial (Nat.le_refl _)
        (headLocalResources_mono_weights s hw sz n g))
      (ih _)

theorem sharedResources_mono_weights (s : Stats) {w₁ w₂ : Weights} (hw : Weights.le w₁ w₂)
    (sz : RowSizing) (ov : SharingOverhead) (g : Graph) :
    sharedResources s w₁ sz ov g ≤ sharedResources s w₂ sz ov g := by
  suffices ∀ d, sharedFrom s w₁ sz ov d g ≤ sharedFrom s w₂ sz ov d g from this rootDemand
  induction g with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    simp only [sharedFrom_cons]
    rw [headLocalResources_rows_eq s w₁ w₂ sz n g]
    exact ResourceVector.serial_le_serial
      (sharedNodeResources_mono_loc ov _ (headLocalResources_mono_weights s hw sz n g) _)
      (ih _)

/-- Mode 4: Parallel / concurrent branch resource aggregation.
    Sibling inputs to binary operators execute concurrently (critical-path `max` latency,
    additive concurrent peak memory), while parent pipelines serially after children. -/
def parallelTreeStep (s : Stats) (w : Weights) (sz : RowSizing := {})
    (get : Nat → AggEntry) (n : Node) : AggEntry :=
  let rows := ResourceEstimate.rows ∘ get
  let out := n.cardinality s rows
  let loc := Node.localResources s w sz rows out n
  let kids := n.refs.foldl (fun acc j => acc.concurrent (get j).resources) .zero
  ⟨out, loc.serial kids⟩

def parallelResources (s : Stats) (w : Weights) (sz : RowSizing := {}) (g : Graph) :
    ResourceVector :=
  (read (tabulate (parallelTreeStep s w sz) g) 0).resources

private def ParSerialRel (p s : AggEntry) : Prop :=
  p.rows = s.rows ∧
  p.resources.work = s.resources.work ∧
  p.resources.bytes = s.resources.bytes ∧
  p.resources.latency ≤ s.resources.latency ∧
  s.resources.peakMemory ≤ p.resources.peakMemory

private theorem foldl_par_serial_rel (a b : Nat → AggEntry)
    (h : ∀ i, ParSerialRel (a i) (b i)) (refs : List Nat)
    (accP accS : ResourceVector)
    (hacc : accP.work = accS.work ∧ accP.bytes = accS.bytes ∧
            accP.latency ≤ accS.latency ∧ accS.peakMemory ≤ accP.peakMemory) :
    let resP := refs.foldl (fun acc j => acc.concurrent (a j).resources) accP
    let resS := refs.foldl (fun acc j => acc.serial (b j).resources) accS
    resP.work = resS.work ∧ resP.bytes = resS.bytes ∧
    resP.latency ≤ resS.latency ∧ resS.peakMemory ≤ resP.peakMemory := by
  induction refs generalizing accP accS with
  | nil => exact hacc
  | cons j js ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h j with ⟨_, hw, hb, hl, hp⟩
    rcases hacc with ⟨haw, hab, hal, hap⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ResourceVector.concurrent, ResourceVector.serial]; omega
    · simp only [ResourceVector.concurrent, ResourceVector.serial]; omega
    · simp only [ResourceVector.concurrent, ResourceVector.serial]
      exact Nat.max_le.mpr ⟨by omega, by omega⟩
    · simp only [ResourceVector.concurrent, ResourceVector.serial]
      exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem parallel_rel_serialTree (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) (i : Nat) :
    ParSerialRel (read (tabulate (parallelTreeStep s w sz) g) i)
                 (read (tabulate (serialTreeStep s w sz) g) i) := by
  apply derive_related (parallelTreeStep s w sz) (serialTreeStep s w sz) ParSerialRel
  · exact ⟨rfl, rfl, rfl, Nat.le_refl 0, Nat.le_refl 0⟩
  · intro a b h n
    have hrows : ResourceEstimate.rows ∘ a = ResourceEstimate.rows ∘ b := funext fun k => (h k).1
    have hfold := foldl_par_serial_rel a b h n.refs .zero .zero
      ⟨rfl, rfl, Nat.le_refl 0, Nat.le_refl 0⟩
    rcases hfold with ⟨hw, hb, hl, hp⟩
    dsimp only [parallelTreeStep, serialTreeStep, ParSerialRel]
    rw [hrows]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · change _ + _ = _ + _; rw [hw]
    · change _ + _ = _ + _; rw [hb]
    · change _ + _ ≤ _ + _; exact Nat.add_le_add_left hl _
    · change max _ _ ≤ max _ _
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hp (Nat.le_max_right _ _)⟩

/-- Parallel branch execution performs the exact same total work as serial execution. -/
theorem parallel_work_eq_serial_work (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    (parallelResources s w sz g).work = (serialResources s w sz g).work := by
  rw [← serialTreeResources_eq_serialResources]
  exact (parallel_rel_serialTree s w sz g 0).2.1

/-- Parallel branch execution moves the exact same total bytes as serial execution. -/
theorem parallel_bytes_eq_serial_bytes (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    (parallelResources s w sz g).bytes = (serialResources s w sz g).bytes := by
  rw [← serialTreeResources_eq_serialResources]
  exact (parallel_rel_serialTree s w sz g 0).2.2.1

/-- Parallel critical-path latency is never greater than serial latency. -/
theorem parallel_latency_le_serial_latency (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    (parallelResources s w sz g).latency ≤ (serialResources s w sz g).latency := by
  rw [← serialTreeResources_eq_serialResources]
  exact (parallel_rel_serialTree s w sz g 0).2.2.2.1

/-- Serial peak live memory is never greater than concurrent peak live memory. -/
theorem serial_peakMemory_le_parallel_peakMemory (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) :
    (serialResources s w sz g).peakMemory ≤ (parallelResources s w sz g).peakMemory := by
  rw [← serialTreeResources_eq_serialResources]
  exact (parallel_rel_serialTree s w sz g 0).2.2.2.2

/-- Workload profile for amortized materialized-view / spool build and maintenance accounting. -/
structure WorkloadProfile where
  refreshes : Nat := 1
  readsPerRefresh : Nat := 1
  deriving Repr, DecidableEq

/-- Amortized total resources over `refreshes` rebuilds/maintenance cycles and
    `refreshes * readsPerRefresh` read queries. -/
def amortizedResources (wp : WorkloadProfile) (build query maintenance : ResourceVector) :
    ResourceVector :=
  (build.repeatSerial wp.refreshes).serial
    ((query.repeatSerial (wp.refreshes * wp.readsPerRefresh)).serial
      (maintenance.repeatSerial wp.refreshes))

theorem amortizedResources_mono {b₁ b₂ q₁ q₂ m₁ m₂ : ResourceVector}
    (wp : WorkloadProfile) (hb : b₁ ≤ b₂) (hq : q₁ ≤ q₂) (hm : m₁ ≤ m₂) :
    amortizedResources wp b₁ q₁ m₁ ≤ amortizedResources wp b₂ q₂ m₂ :=
  ResourceVector.serial_le_serial
    (ResourceVector.repeatSerial_le_repeatSerial (Nat.le_refl _) hb)
    (ResourceVector.serial_le_serial
      (ResourceVector.repeatSerial_le_repeatSerial (Nat.le_refl _) hq)
      (ResourceVector.repeatSerial_le_repeatSerial (Nat.le_refl _) hm))

end SummonDB.Cost
