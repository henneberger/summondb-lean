import SummonDB.Cost.Accounting
import SummonDB.DAG.MultiRoot

namespace SummonDB.Cost

open DAG

/-! ### Multi-root demand propagation and separate producer / per-consumer accounting -/

/-- Multi-root initial demand: counts how many output roots reference each node offset.
    Preserves repeated root multiplicity and yields zero demand for empty root lists. -/
def multiRootDemand (roots : List Nat) : Nat → Nat :=
  fun i => roots.count i

theorem multiRootDemand_nil (i : Nat) : multiRootDemand [] i = 0 := rfl

theorem multiRootDemand_single (i : Nat) : multiRootDemand [0] i = rootDemand i := by
  unfold multiRootDemand rootDemand
  cases i <;> simp

theorem multiRootDemand_cons (r : Nat) (rs : List Nat) (i : Nat) :
    multiRootDemand (r :: rs) i = unitDemand r i + multiRootDemand rs i := by
  unfold multiRootDemand unitDemand
  simp only [List.count_cons, beq_iff_eq]
  by_cases h : r = i
  · subst h; simp [Nat.add_comm]
  · have hne : i ≠ r := Ne.symm h
    simp [h, hne]

theorem multiRootDemand_append (rs₁ rs₂ : List Nat) (i : Nat) :
    multiRootDemand (rs₁ ++ rs₂) i = multiRootDemand rs₁ i + multiRootDemand rs₂ i := by
  simp [multiRootDemand, List.count_append]

theorem multiRootDemand_replicate (k r i : Nat) :
    multiRootDemand (List.replicate k r) i = k * unitDemand r i := by
  induction k with
  | zero => simp [multiRootDemand]
  | succ k ih =>
    rw [List.replicate_succ, multiRootDemand_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem multiRootDemand_mem_pos {roots : List Nat} {r : Nat} (h : r ∈ roots) :
    0 < multiRootDemand roots r :=
  List.count_pos_iff.mpr h

/-- Direct consumer counts for every node in a multi-root DAG. -/
def multiRootDirectCounts (m : MultiRoot) : List Nat :=
  directCountsFrom (multiRootDemand m.roots) m.graph

-- Capture the head count once before forming the next demand closure.
-- Evaluating stepDirectDemand literally re-evaluates d 0 in every
-- recursive lookup, doubling work per graph level even for a chain.
private def directCountsCached (d : Nat → Nat) : Graph → List Nat
  | [] => []
  | n :: g =>
    let head := d 0
    head :: directCountsCached (fun j =>
      d (j+1) + if head = 0 then 0 else n.refs.count j) g

private theorem directCountsCached_eq (d : Nat → Nat) (g : Graph) :
    directCountsFrom d g = directCountsCached d g := by
  induction g generalizing d with
  | nil => rfl
  | cons n g ih =>
    rw [directCountsFrom, directCountsCached, ih]
    rfl

private def multiRootDirectCountsCached (m : MultiRoot) :=
  directCountsCached (multiRootDemand m.roots) m.graph

@[csimp] private theorem multiRootDirectCounts_cached :
    multiRootDirectCounts = multiRootDirectCountsCached := by
  funext m
  exact directCountsCached_eq _ _

/-- Tree-unfolded path multiplicity for every node in a multi-root DAG. -/
def multiRootPathCounts (m : MultiRoot) : List Nat :=
  pathCountsFrom (multiRootDemand m.roots) m.graph

theorem multiRootDirectCounts_length (m : MultiRoot) :
    (multiRootDirectCounts m).length = m.graph.length :=
  directCountsFrom_length _ _

theorem multiRootPathCounts_length (m : MultiRoot) :
    (multiRootPathCounts m).length = m.graph.length :=
  pathCountsFrom_length _ _

theorem directCountsFrom_congr {d₁ d₂ : Nat → Nat} (h : ∀ i, d₁ i = d₂ i) (g : Graph) :
    directCountsFrom d₁ g = directCountsFrom d₂ g := by
  induction g generalizing d₁ d₂ with
  | nil => rfl
  | cons n g ih =>
    simp only [directCountsFrom, h 0]
    congr 1
    apply ih
    intro j
    simp [stepDirectDemand, h (j + 1), h 0]

theorem pathCountsFrom_congr {d₁ d₂ : Nat → Nat} (h : ∀ i, d₁ i = d₂ i) (g : Graph) :
    pathCountsFrom d₁ g = pathCountsFrom d₂ g := by
  induction g generalizing d₁ d₂ with
  | nil => rfl
  | cons n g ih =>
    simp only [pathCountsFrom, h 0]
    congr 1
    apply ih
    intro j
    simp [stepPathDemand, h (j + 1), h 0]

theorem multiRootDirectCounts_single (g : Graph) :
    multiRootDirectCounts (.single g) = directCounts g :=
  directCountsFrom_congr multiRootDemand_single g

theorem multiRootPathCounts_single (g : Graph) :
    multiRootPathCounts (.single g) = pathCounts g :=
  pathCountsFrom_congr multiRootDemand_single g

theorem multiRootDirectCounts_empty_roots (g : Graph) :
    multiRootDirectCounts ⟨g, []⟩ = List.replicate g.length 0 := by
  suffices ∀ d, (∀ i, d i = 0) → directCountsFrom d g = List.replicate g.length 0 from
    this (multiRootDemand []) multiRootDemand_nil
  induction g with
  | nil => intro _ _; rfl
  | cons n g ih =>
    intro d hd
    simp only [directCountsFrom, hd 0, List.length_cons, List.replicate_succ]
    congr 1
    apply ih
    intro j
    simp [stepDirectDemand, hd (j + 1), hd 0]

theorem multiRootDirectCounts_le_pathCounts (m : MultiRoot) :
    List.Forall₂ (· ≤ ·) (multiRootDirectCounts m) (multiRootPathCounts m) := by
  suffices ∀ (d₁ d₂ : Nat → Nat), (∀ i, d₁ i ≤ d₂ i) →
      List.Forall₂ (· ≤ ·) (directCountsFrom d₁ m.graph) (pathCountsFrom d₂ m.graph) from
    this _ _ (fun _ => Nat.le_refl _)
  induction m.graph with
  | nil => intro _ _ _; exact List.Forall₂.nil
  | cons n g ih =>
    intro d₁ d₂ h
    exact List.Forall₂.cons (h 0) (ih _ _ (stepDirectDemand_le_stepPathDemand h n))

theorem multiRootDirectCounts_zero_iff_pathCounts_zero (m : MultiRoot) :
    List.Forall₂ (fun a b => a = 0 ↔ b = 0) (multiRootDirectCounts m) (multiRootPathCounts m) := by
  suffices ∀ (d₁ d₂ : Nat → Nat), (∀ i, d₁ i = 0 ↔ d₂ i = 0) →
      List.Forall₂ (fun a b => a = 0 ↔ b = 0) (directCountsFrom d₁ m.graph) (pathCountsFrom d₂ m.graph) from
    this _ _ (fun _ => Iff.rfl)
  induction m.graph with
  | nil => intro _ _ _; exact List.Forall₂.nil
  | cons n g ih =>
    intro d₁ d₂ h
    exact List.Forall₂.cons (h 0) (ih _ _ (stepDirectDemand_zero_iff h n))

/-- Any node with positive initial demand has a positive direct consumer count. -/
theorem directCountsFrom_getElem?_pos (d : Nat → Nat) (g : Graph) (i : Nat)
    (hlt : i < g.length) (hpos : 0 < d i) :
    ∃ c, (directCountsFrom d g)[i]? = some c ∧ 0 < c := by
  induction g generalizing d i with
  | nil => simp at hlt
  | cons n g ih =>
    cases i with
    | zero =>
      exact ⟨d 0, rfl, hpos⟩
    | succ k =>
      simp only [directCountsFrom, List.getElem?_cons_succ]
      have hk : k < g.length := by simp at hlt; omega
      have hstep : 0 < stepDirectDemand d n k := by
        unfold stepDirectDemand; omega
      exact ih (stepDirectDemand d n) k hk hstep

/-- Shared-DAG multi-root resource accounting: builds each reachable node once,
    charges materialization once for shared nodes (`consumers > 1`), and adds
    per-consumer read charges. Unreachable nodes pay zero. -/
def multiRootSharedResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (ov : SharingOverhead := {}) (m : MultiRoot) : ResourceVector :=
  sharedFrom s w sz ov (multiRootDemand m.roots) m.graph

/-- Serial (tree-unfolded / recomputed) multi-root resource accounting:
    every root and every path from every root recomputes its descendants independently. -/
def multiRootSerialResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (m : MultiRoot) : ResourceVector :=
  serialFrom s w sz (multiRootDemand m.roots) m.graph

/-- Separate producer-only total across a multi-root DAG (build + one-time materialization). -/
def multiRootProducerResourcesFrom (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (ov : SharingOverhead := {}) (d : Nat → Nat) : Graph → ResourceVector
  | [] => .zero
  | n :: g =>
    let e := headLocalResources s w sz n g
    (producerNodeResources ov e.rows e.resources (d 0)).serial
      (multiRootProducerResourcesFrom s w sz ov (stepDirectDemand d n) g)

/-- Separate per-consumer read total across a multi-root DAG. -/
def multiRootConsumerResourcesFrom (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (ov : SharingOverhead := {}) (d : Nat → Nat) : Graph → ResourceVector
  | [] => .zero
  | n :: g =>
    let e := headLocalResources s w sz n g
    (consumerNodeResources ov e.rows (d 0)).serial
      (multiRootConsumerResourcesFrom s w sz ov (stepDirectDemand d n) g)

def multiRootProducerResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (ov : SharingOverhead := {}) (m : MultiRoot) : ResourceVector :=
  multiRootProducerResourcesFrom s w sz ov (multiRootDemand m.roots) m.graph

def multiRootConsumerResources (s : Stats) (w : Weights := {}) (sz : RowSizing := {})
    (ov : SharingOverhead := {}) (m : MultiRoot) : ResourceVector :=
  multiRootConsumerResourcesFrom s w sz ov (multiRootDemand m.roots) m.graph

theorem sharedFrom_eq_producer_serial_consumer (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (d : Nat → Nat) (g : Graph) :
    sharedFrom s w sz ov d g =
      (multiRootProducerResourcesFrom s w sz ov d g).serial
        (multiRootConsumerResourcesFrom s w sz ov d g) := by
  induction g generalizing d with
  | nil => simp [sharedFrom, tabulate, multiRootProducerResourcesFrom,
                 multiRootConsumerResourcesFrom, ResourceVector.serial_zero_left]; rfl
  | cons n g ih =>
    rw [sharedFrom_cons, multiRootProducerResourcesFrom, multiRootConsumerResourcesFrom]
    rw [sharedNodeResources_eq_producer_serial_consumer, ih (stepDirectDemand d n)]
    set p := producerNodeResources ov (headLocalResources s w sz n g).rows
               (headLocalResources s w sz n g).resources (d 0)
    set c := consumerNodeResources ov (headLocalResources s w sz n g).rows (d 0)
    set ps := multiRootProducerResourcesFrom s w sz ov (stepDirectDemand d n) g
    set cs := multiRootConsumerResourcesFrom s w sz ov (stepDirectDemand d n) g
    rw [ResourceVector.serial_assoc, ← ResourceVector.serial_assoc c ps cs,
        ResourceVector.serial_comm c ps, ResourceVector.serial_assoc ps c cs,
        ← ResourceVector.serial_assoc p ps]

/-- Multi-root shared resources decompose exactly into total producer resources
    serially composed with total per-consumer read resources. -/
theorem multiRootSharedResources_eq_producer_serial_consumer (s : Stats) (w : Weights)
    (sz : RowSizing) (ov : SharingOverhead) (m : MultiRoot) :
    multiRootSharedResources s w sz ov m =
      (multiRootProducerResources s w sz ov m).serial
        (multiRootConsumerResources s w sz ov m) :=
  sharedFrom_eq_producer_serial_consumer s w sz ov (multiRootDemand m.roots) m.graph

theorem sharedFrom_congr (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    {d₁ d₂ : Nat → Nat} (h : ∀ i, d₁ i = d₂ i) (g : Graph) :
    sharedFrom s w sz ov d₁ g = sharedFrom s w sz ov d₂ g := by
  induction g generalizing d₁ d₂ with
  | nil => rfl
  | cons n g ih =>
    simp only [sharedFrom_cons, h 0]
    congr 1
    apply ih
    intro j
    simp [stepDirectDemand, h (j + 1), h 0]

theorem sharedFrom_zero (s : Stats) (w : Weights) (sz : RowSizing) (ov : SharingOverhead)
    (g : Graph) :
    sharedFrom s w sz ov (fun _ => 0) g = .zero := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [sharedFrom_cons, sharedNodeResources_zero_consumers, ResourceVector.serial_zero_left]
    rw [sharedFrom_congr s w sz ov (d₂ := fun _ => 0)]
    · exact ih
    · intro j; simp [stepDirectDemand]

/-- Single-output reduction: on `MultiRoot.single g` (root `[0]`), multi-root shared
    accounting equals single-root `sharedResources`. -/
theorem multiRootSharedResources_single (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (g : Graph) :
    multiRootSharedResources s w sz ov (.single g) = sharedResources s w sz ov g :=
  sharedFrom_congr s w sz ov multiRootDemand_single g

/-- Single-output reduction: on `MultiRoot.single g` (root `[0]`), multi-root serial
    accounting equals single-root `serialResources`. -/
theorem multiRootSerialResources_single (s : Stats) (w : Weights) (sz : RowSizing) (g : Graph) :
    multiRootSerialResources s w sz (.single g) = serialResources s w sz g :=
  serialFrom_congr s w sz multiRootDemand_single g

/-- Empty roots incur zero resources under shared multi-root accounting. -/
theorem multiRootSharedResources_empty_roots (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (g : Graph) :
    multiRootSharedResources s w sz ov ⟨g, []⟩ = .zero := by
  unfold multiRootSharedResources
  rw [sharedFrom_congr s w sz ov multiRootDemand_nil g]
  exact sharedFrom_zero s w sz ov g

/-- Empty roots incur zero resources under serial multi-root accounting. -/
theorem multiRootSerialResources_empty_roots (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) :
    multiRootSerialResources s w sz ⟨g, []⟩ = .zero := by
  unfold multiRootSerialResources
  rw [serialFrom_congr s w sz multiRootDemand_nil g]
  exact serialFrom_zero s w sz g

/-- Recomputation (serial) across concatenated root lists composes serially. -/
theorem multiRootSerialResources_append_roots (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) (rs₁ rs₂ : List Nat) :
    multiRootSerialResources s w sz ⟨g, rs₁ ++ rs₂⟩ =
      (multiRootSerialResources s w sz ⟨g, rs₁⟩).serial
        (multiRootSerialResources s w sz ⟨g, rs₂⟩) := by
  unfold multiRootSerialResources
  rw [serialFrom_congr s w sz (multiRootDemand_append rs₁ rs₂) g]
  exact serialFrom_add s w sz _ _ g

/-- Recomputation (serial) of a root repeated `k` times scales serially by `k`. -/
theorem multiRootSerialResources_replicate_root (s : Stats) (w : Weights) (sz : RowSizing)
    (g : Graph) (k r : Nat) :
    multiRootSerialResources s w sz ⟨g, List.replicate k r⟩ =
      (multiRootSerialResources s w sz ⟨g, [r]⟩).repeatSerial k := by
  unfold multiRootSerialResources
  have h1 : ∀ i, multiRootDemand (List.replicate k r) i = k * multiRootDemand [r] i := by
    intro i
    rw [multiRootDemand_replicate, multiRootDemand_cons, multiRootDemand_nil, Nat.add_zero]
  rw [serialFrom_congr s w sz h1 g]
  exact serialFrom_mul s w sz k _ g

/-- Pure build-once shared multi-root resources never exceed serial recomputation. -/
theorem multiRootSharedBase_le_serial (s : Stats) (w : Weights) (sz : RowSizing) (m : MultiRoot) :
    multiRootSharedResources s w sz .zero m ≤ multiRootSerialResources s w sz m := by
  suffices ∀ (d₁ d₂ : Nat → Nat), (∀ i, d₁ i = 0 ↔ d₂ i = 0) →
      sharedFrom s w sz .zero d₁ m.graph ≤ serialFrom s w sz d₂ m.graph from
    this _ _ (fun _ => Iff.rfl)
  induction m.graph with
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

/-- Pure build-once shared multi-root resources never exceed all-nodes baseline (unreachable nodes pay 0). -/
theorem multiRootSharedBase_le_dagAll (s : Stats) (w : Weights) (sz : RowSizing) (m : MultiRoot) :
    multiRootSharedResources s w sz .zero m ≤ dagAllResources s w sz m.graph := by
  suffices ∀ (d : Nat → Nat), sharedFrom s w sz .zero d m.graph ≤ dagAllResources s w sz m.graph from
    this (multiRootDemand m.roots)
  induction m.graph with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    simp only [sharedFrom_cons, dagAllResources_cons, sharedNodeResources_zero_overhead]
    apply ResourceVector.serial_le_serial
    · split
      · exact ResourceVector.zero_le _
      · exact ResourceVector.le_refl _
    · exact ih _

/-- When every node is reachable from `m.roots`, zero-overhead multi-root shared accounting
    reduces exactly to `dagAllResources`. -/
theorem multiRootSharedBase_eq_dagAll_of_all_live (s : Stats) (w : Weights) (sz : RowSizing)
    (m : MultiRoot) (hlive : (multiRootDirectCounts m).all (· > 0) = true) :
    multiRootSharedResources s w sz .zero m = dagAllResources s w sz m.graph := by
  suffices ∀ (d : Nat → Nat), (directCountsFrom d m.graph).all (· > 0) = true →
      sharedFrom s w sz .zero d m.graph = dagAllResources s w sz m.graph from
    this (multiRootDemand m.roots) hlive
  clear hlive
  induction m.graph with
  | nil => intro _ _; rfl
  | cons n g ih =>
    intro d hd
    simp only [directCountsFrom, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd
    have hne : d 0 ≠ 0 := by omega
    simp only [sharedFrom_cons, dagAllResources_cons, sharedNodeResources_zero_overhead, hne, ↓reduceIte]
    rw [ih _ hd.2]

/-- When every node has exactly one direct consumer (all live, no sharing), multi-root shared
    accounting reduces to `dagAllResources` for ANY `SharingOverhead`. -/
theorem multiRootShared_eq_dagAll_of_all_unit (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (m : MultiRoot)
    (hunit : (multiRootDirectCounts m).all (· == 1) = true) :
    multiRootSharedResources s w sz ov m = dagAllResources s w sz m.graph := by
  suffices ∀ (d : Nat → Nat), (directCountsFrom d m.graph).all (· == 1) = true →
      sharedFrom s w sz ov d m.graph = dagAllResources s w sz m.graph from
    this (multiRootDemand m.roots) hunit
  clear hunit
  induction m.graph with
  | nil => intro _ _; rfl
  | cons n g ih =>
    intro d hd
    simp only [directCountsFrom, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hd
    simp only [sharedFrom_cons, dagAllResources_cons, hd.1, sharedNodeResources_one_consumer]
    rw [ih _ hd.2]

/-- Monotonicity of multi-root shared resources in `SharingOverhead`. -/
theorem multiRootSharedResources_mono_overhead (s : Stats) (w : Weights) (sz : RowSizing)
    {ov₁ ov₂ : SharingOverhead} (h : SharingOverhead.le ov₁ ov₂) (m : MultiRoot) :
    multiRootSharedResources s w sz ov₁ m ≤ multiRootSharedResources s w sz ov₂ m := by
  suffices ∀ d, sharedFrom s w sz ov₁ d m.graph ≤ sharedFrom s w sz ov₂ d m.graph from
    this (multiRootDemand m.roots)
  induction m.graph with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    simp only [sharedFrom_cons]
    exact ResourceVector.serial_le_serial (sharedNodeResources_mono_overhead h _ _ _) (ih _)

/-- Monotonicity of multi-root shared resources in legacy `Weights`. -/
theorem multiRootSharedResources_mono_weights (s : Stats) {w₁ w₂ : Weights}
    (hw : Weights.le w₁ w₂) (sz : RowSizing) (ov : SharingOverhead) (m : MultiRoot) :
    multiRootSharedResources s w₁ sz ov m ≤ multiRootSharedResources s w₂ sz ov m := by
  suffices ∀ d, sharedFrom s w₁ sz ov d m.graph ≤ sharedFrom s w₂ sz ov d m.graph from
    this (multiRootDemand m.roots)
  induction m.graph with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    simp only [sharedFrom_cons]
    rw [headLocalResources_rows_eq s w₁ w₂ sz n g]
    exact ResourceVector.serial_le_serial
      (sharedNodeResources_mono_loc ov _ (headLocalResources_mono_weights s hw sz n g) _)
      (ih _)

/-- Monotonicity of multi-root serial resources in legacy `Weights`. -/
theorem multiRootSerialResources_mono_weights (s : Stats) {w₁ w₂ : Weights}
    (hw : Weights.le w₁ w₂) (sz : RowSizing) (m : MultiRoot) :
    multiRootSerialResources s w₁ sz m ≤ multiRootSerialResources s w₂ sz m := by
  suffices ∀ d, serialFrom s w₁ sz d m.graph ≤ serialFrom s w₂ sz d m.graph from
    this (multiRootDemand m.roots)
  induction m.graph with
  | nil => intro _; exact ResourceVector.le_refl _
  | cons n g ih =>
    intro d
    exact ResourceVector.serial_le_serial
      (ResourceVector.repeatSerial_le_repeatSerial (Nat.le_refl _)
        (headLocalResources_mono_weights s hw sz n g))
      (ih _)

/-! ### Repeated-root materialization and unused-node zero-charge laws -/

/-- Repeating root `0` `k + 1` times propagates the exact same downstream direct demand
    to the subgraph `g` as a single root `[0]`: only the head node's consumer count becomes `k + 1`. -/
theorem stepDirectDemand_replicate_zero (k : Nat) (n : Node) (j : Nat) :
    stepDirectDemand (multiRootDemand (List.replicate (k + 1) 0)) n j =
      stepDirectDemand (multiRootDemand [0]) n j := by
  unfold stepDirectDemand
  have h0 : multiRootDemand (List.replicate (k + 1) 0) 0 = k + 1 := by
    rw [multiRootDemand_replicate]; simp [unitDemand]
  have h0' : multiRootDemand [0] 0 = 1 := by
    rw [multiRootDemand_single]; rfl
  have hsucc : multiRootDemand (List.replicate (k + 1) 0) (j + 1) = 0 := by
    rw [multiRootDemand_replicate]; simp [unitDemand]
  have hsucc' : multiRootDemand [0] (j + 1) = 0 := by
    rw [multiRootDemand_single]; rfl
  rw [h0, h0', hsucc, hsucc']
  simp

/-- Repeating root `0` `k + 1` times changes ONLY the head node's direct consumer count to `k + 1`;
    every strict descendant keeps the exact same direct consumer count as under single root `[0]`. -/
theorem multiRootDirectCounts_replicate_root_zero (k : Nat) (n : Node) (g : Graph) :
    multiRootDirectCounts ⟨n :: g, List.replicate (k + 1) 0⟩ =
      (k + 1) :: (directCounts (n :: g)).tail := by
  unfold multiRootDirectCounts directCounts
  simp only [directCountsFrom, List.tail_cons]
  have h0 : multiRootDemand (List.replicate (k + 1) 0) 0 = k + 1 := by
    rw [multiRootDemand_replicate]; simp [unitDemand]
  rw [h0]
  congr 1
  apply directCountsFrom_congr
  intro j
  rw [stepDirectDemand_replicate_zero]
  simp only [stepDirectDemand, multiRootDemand_single]

/-- Repeating root `0` `k + 1` times builds and materializes the head producer ONCE (plus `k + 1`
    reads when `k ≥ 1`), and charges the entire tail subgraph identically to a single root `[0]`. -/
theorem multiRootSharedResources_replicate_root_zero (s : Stats) (w : Weights) (sz : RowSizing)
    (ov : SharingOverhead) (k : Nat) (n : Node) (g : Graph) :
    multiRootSharedResources s w sz ov ⟨n :: g, List.replicate (k + 1) 0⟩ =
      (sharedNodeResources ov (headLocalResources s w sz n g).rows
        (headLocalResources s w sz n g).resources (k + 1)).serial
        (sharedFrom s w sz ov (stepDirectDemand rootDemand n) g) := by
  unfold multiRootSharedResources
  rw [sharedFrom_cons]
  have h0 : multiRootDemand (List.replicate (k + 1) 0) 0 = k + 1 := by
    rw [multiRootDemand_replicate]; simp [unitDemand]
  rw [h0]
  congr 1
  apply sharedFrom_congr
  intro j
  rw [stepDirectDemand_replicate_zero]
  simp only [stepDirectDemand, multiRootDemand_single]

/-- Under zero sharing overhead, repeating root `0` `k + 1` times has the EXACT same resource
    vector as a single root `[0]` (build-once invariance for repeated roots). -/
theorem multiRootSharedBase_replicate_root_zero_eq_single (s : Stats) (w : Weights)
    (sz : RowSizing) (k : Nat) (n : Node) (g : Graph) :
    multiRootSharedResources s w sz .zero ⟨n :: g, List.replicate (k + 1) 0⟩ =
      sharedResources s w sz .zero (n :: g) := by
  rw [multiRootSharedResources_replicate_root_zero]
  simp only [sharedResources, sharedFrom_cons, rootDemand, ↓reduceIte,
    sharedNodeResources_zero_overhead, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]

/-- Materialization charge law for a single producer node:
    - `consumers ≤ 1`: zero materialization overhead added;
    - `consumers ≥ 2`: materialization bytes (`out * ov.materializeBytesPerRow`) charged ONCE,
      independent of `consumers`. -/
theorem producerNodeResources_materialization_once (ov : SharingOverhead) (out : Nat)
    (loc : ResourceVector) {c : Nat} (hc : 2 ≤ c) :
    (producerNodeResources ov out loc c).materialization =
      loc.materialization + out * ov.materializeBytesPerRow := by
  have h0 : c ≠ 0 := by omega
  have h1 : c ≠ 1 := by omega
  simp [producerNodeResources, h0, h1]

theorem producerNodeResources_no_materialization_of_le_one (ov : SharingOverhead) (out : Nat)
    (loc : ResourceVector) {c : Nat} (hc : c ≤ 1) :
    (producerNodeResources ov out loc c).materialization =
      if c = 0 then 0 else loc.materialization := by
  unfold producerNodeResources
  by_cases h0 : c = 0
  · simp [h0, ResourceVector.zero]
  · have h1 : c = 1 := by omega
    simp [h0, h1]

end SummonDB.Cost
