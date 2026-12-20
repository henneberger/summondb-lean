import SummonDB.DAG.Reachability

namespace SummonDB.DAG

/-- Number of input edges from consumer offset `p` pointing to producer offset `target`,
counting repeated operands separately (e.g. `.union true 0 0` contributes 2). -/
def edgeCountFrom (g : Graph) (p target : Nat) : Nat :=
  (inputsAt g p).count target

theorem edgeCountFrom_nil (p target : Nat) : edgeCountFrom [] p target = 0 := rfl

private theorem count_map_succ (xs : List Nat) (target : Nat) :
    (xs.map (· + 1)).count (target + 1) = xs.count target := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.count_cons, Nat.add_right_cancel_iff, beq_iff_eq, ih]

private theorem count_map_succ_zero (xs : List Nat) :
    (xs.map (· + 1)).count 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [List.map_cons, List.count_cons, ih]

theorem edgeCountFrom_cons_zero_zero (n : Node) (g : Graph) :
    edgeCountFrom (n :: g) 0 0 = 0 := by
  rw [edgeCountFrom, inputsAt_cons_zero, count_map_succ_zero]

theorem edgeCountFrom_cons_zero_succ (n : Node) (g : Graph) (target : Nat) :
    edgeCountFrom (n :: g) 0 (target + 1) = n.refs.count target := by
  rw [edgeCountFrom, inputsAt_cons_zero, count_map_succ]

theorem edgeCountFrom_cons_succ_zero (n : Node) (g : Graph) (p : Nat) :
    edgeCountFrom (n :: g) (p + 1) 0 = 0 := by
  rw [edgeCountFrom, inputsAt_cons_succ, count_map_succ_zero]

theorem edgeCountFrom_cons_succ_succ (n : Node) (g : Graph) (p target : Nat) :
    edgeCountFrom (n :: g) (p + 1) (target + 1) = edgeCountFrom g p target := by
  rw [edgeCountFrom, inputsAt_cons_succ, count_map_succ, edgeCountFrom]

theorem edgeCountFrom_pos_iff (g : Graph) (p target : Nat) :
    0 < edgeCountFrom g p target ↔ DirectEdge g p target := by
  simp [edgeCountFrom, DirectEdge, List.count_pos_iff]

/-- Total number of internal input edges in `g` pointing to `target`, counting repeated edges. -/
def edgeRefCount : Graph → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | n :: g, target + 1 => n.refs.count target + edgeRefCount g target

theorem edgeRefCount_nil (target : Nat) : edgeRefCount [] target = 0 := rfl
theorem edgeRefCount_zero (g : Graph) : edgeRefCount g 0 = 0 := by cases g <;> rfl

theorem edgeRefCount_cons_succ (n : Node) (g : Graph) (target : Nat) :
    edgeRefCount (n :: g) (target + 1) = n.refs.count target + edgeRefCount g target := rfl

private theorem sum_map_eq_zero {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, h a (by simp), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem edgeRefCount_eq_sum_edgeCountFrom (g : Graph) (target : Nat) :
    edgeRefCount g target = ((List.range g.length).map (fun p => edgeCountFrom g p target)).sum := by
  induction g generalizing target with
  | nil => rfl
  | cons n g ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    cases target with
    | zero =>
      rw [edgeRefCount_zero, edgeCountFrom_cons_zero_zero, Nat.zero_add]
      symm
      apply sum_map_eq_zero
      intro p _
      exact edgeCountFrom_cons_succ_zero n g p
    | succ target =>
      rw [edgeRefCount_cons_succ, edgeCountFrom_cons_zero_succ, ih target]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      exact (edgeCountFrom_cons_succ_succ n g p target).symm

private theorem le_sum_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.sum_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

theorem edgeRefCount_ge_edgeCountFrom (g : Graph) (p target : Nat) :
    edgeCountFrom g p target ≤ edgeRefCount g target := by
  by_cases hp : p < g.length
  · rw [edgeRefCount_eq_sum_edgeCountFrom]
    exact le_sum_of_mem (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
  · have hnil : edgeCountFrom g p target = 0 := by
      simp [edgeCountFrom, inputsAt_eq_nil_of_ge (Nat.le_of_not_lt hp)]
    rw [hnil]
    exact Nat.zero_le _

theorem edgeRefCount_pos_iff (g : Graph) (target : Nat) :
    0 < edgeRefCount g target ↔ ∃ p, DirectEdge g p target := by
  induction g generalizing target with
  | nil =>
    simp [edgeRefCount, DirectEdge, inputsAt]
  | cons n g ih =>
    cases target with
    | zero =>
      simp only [edgeRefCount_zero, Nat.lt_irrefl, false_iff, not_exists]
      intro p h
      have := directEdge_lt h
      omega
    | succ target =>
      rw [edgeRefCount_cons_succ]
      constructor
      · intro hpos
        by_cases hhead : 0 < n.refs.count target
        · refine ⟨0, directEdge_cons_zero.mpr ⟨target, ?_, rfl⟩⟩
          exact List.count_pos_iff.mp hhead
        · have htail : 0 < edgeRefCount g target := by omega
          obtain ⟨p, hp⟩ := (ih target).mp htail
          exact ⟨p + 1, directEdge_cons_succ.mpr hp⟩
      · rintro ⟨p, hp⟩
        cases p with
        | zero =>
          obtain ⟨r, hr, heq⟩ := directEdge_cons_zero.mp hp
          have : r = target := by omega
          subst this
          have hpos : 0 < n.refs.count r := List.count_pos_iff.mpr hr
          omega
        | succ p =>
          have hpos : 0 < edgeRefCount g target :=
            (ih target).mpr ⟨p, directEdge_cons_succ.mp hp⟩
          omega

private theorem list_sum_append_nat : ∀ (xs ys : List Nat), (xs ++ ys).sum = xs.sum + ys.sum
  | [], ys => by simp
  | x :: xs, ys => by simp [List.sum_cons, list_sum_append_nat xs ys, Nat.add_assoc]

private theorem sum_range_beq (k a : Nat) (ha : a < k) :
    ((List.range k).map (fun t => if a == t then 1 else 0)).sum = 1 := by
  induction k with
  | zero => cases ha
  | succ k ih =>
    rw [List.range_succ, List.map_append, list_sum_append_nat, List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases heq : a = k
    · subst heq
      have hzero : ((List.range a).map (fun t => if a == t then 1 else 0)).sum = 0 := by
        apply sum_map_eq_zero
        intro t ht
        have hlt : t < a := List.mem_range.mp ht
        have hne : (a == t) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
        simp [hne]
      rw [hzero, Nat.zero_add]
      simp
    · have hlt : a < k := by omega
      have hne : (a == k) = false := beq_false_of_ne heq
      rw [ih hlt, hne]
      simp

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_range_count (k : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < k) :
    ((List.range k).map (fun t => xs.count t)).sum = xs.length := by
  induction xs with
  | nil =>
    simp [sum_map_eq_zero]
  | cons a xs ih =>
    have ha : a < k := h a (by simp)
    have hxs : ∀ x ∈ xs, x < k := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hcount : (List.range k).map (fun t => (a :: xs).count t) =
        (List.range k).map (fun t => (if a == t then 1 else 0) + xs.count t) := by
      apply List.map_congr_left
      intro t _
      simp only [List.count_cons, Nat.add_comm]
    rw [hcount, sum_map_add, sum_range_beq k a ha, ih hxs, List.length_cons]
    omega

/-- Handshaking lemma: in any valid graph, summing internal edge reference counts over all nodes
equals the total number of outgoing input references (counting repeated edges). -/
theorem sum_edgeRefCount_eq_total_refs (g : Graph) (hv : valid g = true) :
    ((List.range g.length).map (edgeRefCount g)).sum = (g.map (fun n => n.refs.length)).sum := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      edgeRefCount_zero, Nat.zero_add, List.map_map]
    have heq : (List.range g.length).map (edgeRefCount (n :: g) ∘ (· + 1)) =
        (List.range g.length).map (fun t => n.refs.count t + edgeRefCount g t) := by
      apply List.map_congr_left
      intro t _
      rfl
    rw [heq, sum_map_add, sum_range_count g.length n.refs hv.1, ih hv.2]

/-- Number of times `target` appears in the ordered output roots list (counting repeated roots). -/
def rootRefCount (roots : List Nat) (target : Nat) : Nat :=
  roots.count target

theorem rootRefCount_nil (target : Nat) : rootRefCount [] target = 0 := rfl

theorem rootRefCount_append (r₁ r₂ : List Nat) (target : Nat) :
    rootRefCount (r₁ ++ r₂) target = rootRefCount r₁ target + rootRefCount r₂ target := by
  simp [rootRefCount, List.count_append]

theorem rootRefCount_replicate (k r : Nat) :
    rootRefCount (List.replicate k r) r = k := by
  simp [rootRefCount]

theorem rootRefCount_pos_iff (roots : List Nat) (target : Nat) :
    0 < rootRefCount roots target ↔ target ∈ roots := by
  simp [rootRefCount, List.count_pos_iff]

/-- Total structural reference count of `target`: internal input edges plus output root references. -/
def refCount (g : Graph) (roots : List Nat) (target : Nat) : Nat :=
  edgeRefCount g target + rootRefCount roots target

/-- Number of input edges from reachable consumers of `roots` pointing to `target`, counting repeated edges. -/
def liveEdgeRefCount (g : Graph) (roots : List Nat) (target : Nat) : Nat :=
  ((reachableFrom g roots).map (fun p => edgeCountFrom g p target)).sum

/-- Total live reference count of `target`: live internal edges plus output root references. -/
def liveRefCount (g : Graph) (roots : List Nat) (target : Nat) : Nat :=
  liveEdgeRefCount g roots target + rootRefCount roots target

/-- Pruning sets every unreachable node's edges to zero, so structural `edgeRefCount` on the pruned graph
equals `liveEdgeRefCount` on the original graph. -/
theorem edgeRefCount_prune (g : Graph) (roots : List Nat) (target : Nat) :
    edgeRefCount (prune g roots) target = liveEdgeRefCount g roots target := by
  induction g generalizing roots target with
  | nil => rfl
  | cons n g ih =>
    unfold prune liveEdgeRefCount reachableFrom
    cases target with
    | zero =>
      rw [edgeRefCount_zero]
      symm
      apply sum_map_eq_zero
      intro p _
      cases p with
      | zero => exact edgeCountFrom_cons_zero_zero n g
      | succ p => exact edgeCountFrom_cons_succ_zero n g p
    | succ target =>
      by_cases h0 : 0 ∈ roots
      · rw [if_pos h0, if_pos h0]
        rw [edgeRefCount_cons_succ, ih (n.refs ++ older roots).dedup target]
        simp only [List.map_cons, List.sum_cons, edgeCountFrom_cons_zero_succ, List.map_map]
        congr 1
        unfold liveEdgeRefCount
        apply congrArg List.sum
        apply List.map_congr_left
        intro p _
        exact (edgeCountFrom_cons_succ_succ n g p target).symm
      · rw [if_neg h0, if_neg h0]
        rw [edgeRefCount_cons_succ]
        simp only [Node.refs, List.count_nil, Nat.zero_add, List.nil_append]
        rw [ih (older roots).dedup target]
        simp only [List.map_map]
        unfold liveEdgeRefCount
        apply congrArg List.sum
        apply List.map_congr_left
        intro p _
        exact (edgeCountFrom_cons_succ_succ n g p target).symm

theorem refCount_prune (g : Graph) (roots : List Nat) (target : Nat) :
    refCount (prune g roots) roots target = liveRefCount g roots target := by
  simp [refCount, liveRefCount, edgeRefCount_prune]

theorem liveEdgeRefCount_le_edgeRefCount (g : Graph) (roots : List Nat) (target : Nat) :
    liveEdgeRefCount g roots target ≤ edgeRefCount g target := by
  rw [← edgeRefCount_prune]
  induction g generalizing roots target with
  | nil => exact Nat.le_refl 0
  | cons n g ih =>
    cases target with
    | zero => exact Nat.le_refl 0
    | succ target =>
      unfold prune
      rw [edgeRefCount_cons_succ, edgeRefCount_cons_succ]
      split
      · exact Nat.add_le_add_left (ih _ target) _
      · simp only [Node.refs, List.count_nil, Nat.zero_add]
        exact Nat.le_trans (ih _ target) (Nat.le_add_left _ _)

theorem liveRefCount_le_refCount (g : Graph) (roots : List Nat) (target : Nat) :
    liveRefCount g roots target ≤ refCount g roots target :=
  Nat.add_le_add_right (liveEdgeRefCount_le_edgeRefCount g roots target) _

private theorem reach_eq_or_last_edge {g : Graph} {r t : Nat} (h : Reach g r t) :
    r = t ∨ ∃ p, Reach g r p ∧ DirectEdge g p t := by
  induction h with
  | refl x => exact .inl rfl
  | @step x y z e hrest ih =>
    rcases ih with rfl | ⟨p, hp, hpe⟩
    · exact .inr ⟨x, .refl x, e⟩
    · exact .inr ⟨p, .step e hp, hpe⟩

private theorem sum_pos_iff {α : Type} (xs : List α) (f : α → Nat) :
    0 < (xs.map f).sum ↔ ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    constructor
    · intro h
      by_cases ha : 0 < f a
      · exact ⟨a, .inl rfl, ha⟩
      · have hrest : 0 < (xs.map f).sum := by omega
        obtain ⟨x, hx, hfx⟩ := ih.mp hrest
        exact ⟨x, .inr hx, hfx⟩
    · rintro ⟨x, rfl | hx, hfx⟩
      · omega
      · have hrest : 0 < (xs.map f).sum := ih.mpr ⟨x, hx, hfx⟩
        omega

/-- An in-bounds node has positive live reference count iff it is reachable from `roots`. -/
theorem liveRefCount_pos_iff_mem_reachable (g : Graph) (roots : List Nat) {target : Nat}
    (hlt : target < g.length) :
    0 < liveRefCount g roots target ↔ target ∈ reachableFrom g roots := by
  rw [mem_reachableFrom_iff]
  constructor
  · intro hpos
    refine ⟨hlt, ?_⟩
    unfold liveRefCount at hpos
    by_cases hroot : 0 < rootRefCount roots target
    · exact ⟨target, (rootRefCount_pos_iff roots target).mp hroot, .refl target⟩
    · have hedge : 0 < liveEdgeRefCount g roots target := by omega
      obtain ⟨p, hp, hpe⟩ := (sum_pos_iff (reachableFrom g roots) _).mp hedge
      obtain ⟨_, ⟨r, hr, hreach⟩⟩ := (mem_reachableFrom_iff g roots p).mp hp
      have hed : DirectEdge g p target := (edgeCountFrom_pos_iff g p target).mp hpe
      exact ⟨r, hr, reach_trans hreach (.step hed (.refl target))⟩
  · rintro ⟨_, ⟨r, hr, hreach⟩⟩
    unfold liveRefCount
    rcases reach_eq_or_last_edge hreach with rfl | ⟨p, hp, hpe⟩
    · have hroot : 0 < rootRefCount roots r := (rootRefCount_pos_iff roots r).mpr hr
      omega
    · have hp_mem : p ∈ reachableFrom g roots :=
        (mem_reachableFrom_iff g roots p).mpr ⟨directEdge_src_lt hpe, ⟨r, hr, hp⟩⟩
      have hpe_pos : 0 < edgeCountFrom g p target := (edgeCountFrom_pos_iff g p target).mpr hpe
      have hedge : 0 < liveEdgeRefCount g roots target :=
        (sum_pos_iff (reachableFrom g roots) _).mpr ⟨p, hp_mem, hpe_pos⟩
      omega

/-- Whether `target` has more than one structural reference (internal edges + output roots). -/
def isShared (g : Graph) (roots : List Nat) (target : Nat) : Bool :=
  decide (refCount g roots target > 1)

/-- Whether `target` has more than one live reference (live internal edges + output roots). -/
def isLiveShared (g : Graph) (roots : List Nat) (target : Nat) : Bool :=
  decide (liveRefCount g roots target > 1)

/-- All in-bounds offsets in `g` with structural reference count > 1. -/
def sharedNodes (g : Graph) (roots : List Nat) : List Nat :=
  (List.range g.length).filter (isShared g roots)

/-- All reachable offsets in `g` with live reference count > 1. -/
def liveSharedNodes (g : Graph) (roots : List Nat) : List Nat :=
  (reachableFrom g roots).filter (isLiveShared g roots)

def MultiRoot.refCount (m : MultiRoot) (target : Nat) : Nat := DAG.refCount m.graph m.roots target
def MultiRoot.liveRefCount (m : MultiRoot) (target : Nat) : Nat := DAG.liveRefCount m.graph m.roots target
def MultiRoot.isShared (m : MultiRoot) (target : Nat) : Bool := DAG.isShared m.graph m.roots target
def MultiRoot.isLiveShared (m : MultiRoot) (target : Nat) : Bool := DAG.isLiveShared m.graph m.roots target
def MultiRoot.sharedNodes (m : MultiRoot) : List Nat := DAG.sharedNodes m.graph m.roots
def MultiRoot.liveSharedNodes (m : MultiRoot) : List Nat := DAG.liveSharedNodes m.graph m.roots

/-- A specific input-edge occurrence pointing from `consumer` at operand position `inputSlot`.
Repeated operands (e.g. self-join or `.union true 0 0`) have distinct `inputSlot` values. -/
structure EdgeUse where
  consumer : Nat
  inputSlot : Nat
  deriving Repr, DecidableEq

/-- All operand slots of consumer `p` in `g` that point to `target`. -/
def edgeUsesFrom (g : Graph) (p target : Nat) : List EdgeUse :=
  ((inputsAt g p).zipIdx).filterMap fun (dst, slot) =>
    if dst == target then some ⟨p, slot⟩ else none

/-- All internal input-edge occurrences in `g` pointing to `target`, counting repeated edges separately. -/
def edgeUses (g : Graph) (target : Nat) : List EdgeUse :=
  (List.range g.length).flatMap (fun p => edgeUsesFrom g p target)

private theorem length_filterMap_zipIdx_eq_count (xs : List Nat) (p target start : Nat) :
    ((xs.zipIdx start).filterMap fun (dst, slot) =>
      if dst == target then some (EdgeUse.mk p slot) else none).length = xs.count target := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons, List.count_cons]
    by_cases h : a == target
    · simp only [h, ↓reduceIte, List.length_cons, ih (start + 1)]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ih (start + 1), Nat.add_zero]

theorem edgeUsesFrom_length (g : Graph) (p target : Nat) :
    (edgeUsesFrom g p target).length = edgeCountFrom g p target :=
  length_filterMap_zipIdx_eq_count (inputsAt g p) p target 0

theorem edgeUses_length (g : Graph) (target : Nat) :
    (edgeUses g target).length = edgeRefCount g target := by
  rw [edgeRefCount_eq_sum_edgeCountFrom, edgeUses, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact edgeUsesFrom_length g p target

private theorem mem_filterMap_zipIdx_iff (xs : List Nat) (p target start : Nat) (u : EdgeUse) :
    u ∈ (xs.zipIdx start).filterMap (fun (dst, slot) =>
      if dst == target then some (EdgeUse.mk p slot) else none) ↔
    u.consumer = p ∧ start ≤ u.inputSlot ∧ xs[u.inputSlot - start]? = some target := by
  induction xs generalizing start with
  | nil =>
    simp
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases h : a == target
    · have ha : a = target := eq_of_beq h
      subst ha
      simp only [h, ↓reduceIte, List.mem_cons, ih (start + 1)]
      constructor
      · rintro (rfl | ⟨hc, hle, hget⟩)
        · refine ⟨rfl, Nat.le_refl _, ?_⟩
          simp
        · refine ⟨hc, by omega, ?_⟩
          have hsub : u.inputSlot - start = (u.inputSlot - (start + 1)) + 1 := by omega
          rw [hsub]
          simpa using hget
      · rintro ⟨hc, hle, hget⟩
        by_cases heq : u.inputSlot = start
        · left
          cases u
          simp only at hc heq
          subst hc; subst heq; rfl
        · right
          refine ⟨hc, by omega, ?_⟩
          have hsub : u.inputSlot - start = (u.inputSlot - (start + 1)) + 1 := by omega
          rw [hsub] at hget
          simpa using hget
    · have hne : a ≠ target := fun heq => h (by simp [heq])
      simp only [h, Bool.false_eq_true, ↓reduceIte, ih (start + 1)]
      constructor
      · rintro ⟨hc, hle, hget⟩
        refine ⟨hc, by omega, ?_⟩
        have hsub : u.inputSlot - start = (u.inputSlot - (start + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget
      · rintro ⟨hc, hle, hget⟩
        by_cases heq : u.inputSlot = start
        · rw [heq, Nat.sub_self] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          exact absurd hget hne
        · refine ⟨hc, by omega, ?_⟩
          have hsub : u.inputSlot - start = (u.inputSlot - (start + 1)) + 1 := by omega
          rw [hsub] at hget
          simpa using hget

theorem mem_edgeUses_iff (g : Graph) (target : Nat) (u : EdgeUse) :
    u ∈ edgeUses g target ↔
      u.consumer < g.length ∧ (inputsAt g u.consumer)[u.inputSlot]? = some target := by
  simp only [edgeUses, List.mem_flatMap, List.mem_range, edgeUsesFrom,
    mem_filterMap_zipIdx_iff, Nat.zero_le, Nat.sub_zero, true_and]
  constructor
  · rintro ⟨p, hp, rfl, hget⟩
    exact ⟨hp, hget⟩
  · rintro ⟨hlt, hget⟩
    exact ⟨u.consumer, hlt, rfl, hget⟩

/-- Distinct direct consumer offsets of `target` in `g`. -/
def directConsumers (g : Graph) (target : Nat) : List Nat :=
  ((edgeUses g target).map EdgeUse.consumer).dedup

theorem mem_directConsumers_iff (g : Graph) (target p : Nat) :
    p ∈ directConsumers g target ↔ p < g.length ∧ DirectEdge g p target := by
  simp only [directConsumers, List.mem_dedup, List.mem_map, mem_edgeUses_iff, DirectEdge]
  constructor
  · rintro ⟨u, ⟨hlt, hget⟩, rfl⟩
    exact ⟨hlt, List.mem_iff_getElem?.mpr ⟨u.inputSlot, hget⟩⟩
  · rintro ⟨hlt, hmem⟩
    obtain ⟨slot, hget⟩ := List.mem_iff_getElem?.mp hmem
    exact ⟨⟨p, slot⟩, ⟨hlt, hget⟩, rfl⟩

/-- All in-bounds nodes that transitively depend on at least one offset in `targets`. -/
def affectedNodes (g : Graph) (targets : List Nat) : List Nat :=
  (List.range g.length).filter (fun p => targets.any (fun t => decide (t ∈ reachableFrom g [p])))

theorem mem_affectedNodes_iff (g : Graph) (targets : List Nat) (p : Nat) :
    p ∈ affectedNodes g targets ↔
      p < g.length ∧ ∃ t ∈ targets, t < g.length ∧ Reach g p t := by
  simp only [affectedNodes, List.mem_filter, List.mem_range, List.any_eq_true,
    decide_eq_true_eq, mem_reachableFrom_iff, ReachFrom, List.mem_singleton]
  constructor
  · rintro ⟨hp, ⟨t, ht, hlt, ⟨r, rfl, hreach⟩⟩⟩
    exact ⟨hp, ⟨t, ht, hlt, hreach⟩⟩
  · rintro ⟨hp, ⟨t, ht, hlt, hreach⟩⟩
    exact ⟨hp, ⟨t, ht, hlt, ⟨p, rfl, hreach⟩⟩⟩

/-- Ordered sublist of output roots in `m` affected by changes to any offset in `targets`. -/
def MultiRoot.affectedRoots (m : MultiRoot) (targets : List Nat) : List Nat :=
  m.roots.filter (fun r => targets.any (fun t => decide (t ∈ reachableFrom m.graph [r])))

/-- Indexed reverse-edge and reference-count summary aligned with `g` (one entry per offset `< g.length`). -/
structure RefIndex where
  edgeCounts : List Nat
  rootCounts : List Nat
  uses : List (List EdgeUse)
  deriving Repr, DecidableEq

/-- Materialize the full reverse-edge and reference-count index for `(g, roots)`. -/
def buildRefIndex (g : Graph) (roots : List Nat) : RefIndex where
  edgeCounts := (List.range g.length).map (edgeRefCount g)
  rootCounts := (List.range g.length).map (rootRefCount roots)
  uses := (List.range g.length).map (edgeUses g)

/-- Total reference count looked up from a precomputed `RefIndex`. -/
def RefIndex.totalCount (idx : RefIndex) (t : Nat) : Nat :=
  idx.edgeCounts.getD t 0 + idx.rootCounts.getD t 0

theorem buildRefIndex_edgeCounts_getElem? (g : Graph) (roots : List Nat) {t : Nat}
    (ht : t < g.length) :
    (buildRefIndex g roots).edgeCounts[t]? = some (edgeRefCount g t) := by
  simp [buildRefIndex, ht]

theorem buildRefIndex_rootCounts_getElem? (g : Graph) (roots : List Nat) {t : Nat}
    (ht : t < g.length) :
    (buildRefIndex g roots).rootCounts[t]? = some (rootRefCount roots t) := by
  simp [buildRefIndex, ht]

theorem buildRefIndex_uses_getElem? (g : Graph) (roots : List Nat) {t : Nat}
    (ht : t < g.length) :
    (buildRefIndex g roots).uses[t]? = some (edgeUses g t) := by
  simp [buildRefIndex, ht]

theorem buildRefIndex_totalCount (g : Graph) (roots : List Nat) {t : Nat}
    (ht : t < g.length) :
    (buildRefIndex g roots).totalCount t = refCount g roots t := by
  unfold RefIndex.totalCount refCount
  simp only [List.getD_eq_getElem?_getD,
    buildRefIndex_edgeCounts_getElem? g roots ht,
    buildRefIndex_rootCounts_getElem? g roots ht,
    Option.getD_some]

end SummonDB.DAG
