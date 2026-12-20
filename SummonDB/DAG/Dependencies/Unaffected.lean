import SummonDB.DAG.References
import SummonDB.DAG.Reuse.Transport

namespace SummonDB.DAG

/-! ## Unaffected-Node Dependency Reasoning and Consumer Isolation

Extends `References` and `Reachability` to identify nodes and roots unaffected by edits
to `targets` (even when located above the edit, beyond any common suffix), proves
exclusive-consumer isolation, and gives 02 and 06 certified cached-value transport laws
across both in-place edits and `Expansion.rebuild`. -/

/-- All in-bounds offsets in `g` that do NOT transitively depend on any offset in `targets`. -/
def unaffectedNodes (g : Graph) (targets : List Nat) : List Nat :=
  (List.range g.length).filter (fun p => !(p ∈ affectedNodes g targets))

theorem mem_unaffectedNodes_iff (g : Graph) (targets : List Nat) (p : Nat) :
    p ∈ unaffectedNodes g targets ↔
      p < g.length ∧ ∀ t ∈ targets, t < g.length → ¬ Reach g p t := by
  simp only [unaffectedNodes, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_affectedNodes_iff, not_and, not_exists]
  constructor
  · rintro ⟨hp, hnot⟩
    exact ⟨hp, fun t ht hlt hr => hnot hp t ht hlt hr⟩
  · rintro ⟨hp, hall⟩
    exact ⟨hp, fun _ t ht hlt hr => hall t ht hlt hr⟩

theorem mem_unaffectedNodes_iff_not_affected (g : Graph) (targets : List Nat) (p : Nat) :
    p ∈ unaffectedNodes g targets ↔ p < g.length ∧ p ∉ affectedNodes g targets := by
  simp [unaffectedNodes]

/-- Unaffected nodes are downward-closed along direct edges in any valid graph. -/
theorem unaffectedNodes_closed_directEdge {g : Graph} (hv : valid g = true)
    {targets : List Nat} {p q : Nat}
    (hp : p ∈ unaffectedNodes g targets) (he : DirectEdge g p q) :
    q ∈ unaffectedNodes g targets := by
  rw [mem_unaffectedNodes_iff] at hp ⊢
  refine ⟨directEdge_dst_lt hv he, fun t ht hlt hr => ?_⟩
  exact hp.2 t ht hlt (.step he hr)

/-- Unaffected nodes are downward-closed along transitive reachability in any valid graph. -/
theorem unaffectedNodes_closed_reach {g : Graph} (hv : valid g = true)
    {targets : List Nat} {p q : Nat}
    (hp : p ∈ unaffectedNodes g targets) (hr : Reach g p q) :
    q ∈ unaffectedNodes g targets := by
  induction hr with
  | refl => exact hp
  | step e _ ih => exact ih (unaffectedNodes_closed_directEdge hv hp e)

/-- Ordered sublist of output roots in `m` unaffected by changes to any offset in `targets`. -/
def MultiRoot.unaffectedRoots (m : MultiRoot) (targets : List Nat) : List Nat :=
  m.roots.filter (fun r => !targets.any (fun t => decide (t ∈ reachableFrom m.graph [r])))

theorem MultiRoot.mem_unaffectedRoots_iff (m : MultiRoot) (targets : List Nat) (r : Nat) :
    r ∈ m.unaffectedRoots targets ↔
      r ∈ m.roots ∧ ∀ t ∈ targets, t < m.graph.length → ¬ Reach m.graph r t := by
  simp only [MultiRoot.unaffectedRoots, List.mem_filter, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists, not_and, decide_eq_true_eq,
    mem_reachableFrom_iff, ReachFrom, List.mem_singleton]
  constructor
  · rintro ⟨hr, hnot⟩
    exact ⟨hr, fun t ht hlt hreach => hnot t ht hlt r rfl hreach⟩
  · rintro ⟨hr, hall⟩
    refine ⟨hr, fun t ht hlt r' hr' hreach => ?_⟩
    subst hr'
    exact hall t ht hlt hreach

/-! ## Live Consumer Isolation -/

/-- Direct consumers of `target` that are themselves reachable from `roots`. -/
def liveConsumers (g : Graph) (roots : List Nat) (target : Nat) : List Nat :=
  (directConsumers g target).filter (fun p => decide (p ∈ reachableFrom g roots))

theorem mem_liveConsumers_iff (g : Graph) (roots : List Nat) (target p : Nat) :
    p ∈ liveConsumers g roots target ↔
      p ∈ reachableFrom g roots ∧ DirectEdge g p target := by
  simp only [liveConsumers, List.mem_filter, mem_directConsumers_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, he⟩, hr⟩
    exact ⟨hr, he⟩
  · rintro ⟨hr, he⟩
    exact ⟨⟨reachableFrom_lt_length hr, he⟩, hr⟩

/-- Executable check: is `consumer` the unique live consumer of `target` (with multiplicity 1)
and is `target` not exposed directly as an output root? -/
def isExclusiveConsumer (g : Graph) (roots : List Nat) (consumer target : Nat) : Bool :=
  decide (target ∉ roots) &&
  decide (consumer ∈ reachableFrom g roots) &&
  decide (edgeCountFrom g consumer target == 1) &&
  decide (liveRefCount g roots target == 1)

private theorem sum_ge_two_of_two_pos {α : Type} {xs : List α} {f : α → Nat}
    {a b : α} (hne : a ≠ b) (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs)
    (hfa : 0 < f a) (hfb : 0 < f b) :
    2 ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · have hrest : 0 < (rest.map f).sum := by
        have aux : ∀ (ys : List α), b ∈ ys → f b ≤ (ys.map f).sum := by
          intro ys hby
          induction ys with
          | nil => cases hby
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons, List.mem_cons] at hby ⊢
            rcases hby with rfl | hby
            · omega
            · have := ihy hby; omega
        have := aux rest hb
        omega
      omega
    · have hrest : 0 < (rest.map f).sum := by
        have aux : ∀ (ys : List α), a ∈ ys → f a ≤ (ys.map f).sum := by
          intro ys hay
          induction ys with
          | nil => cases hay
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons, List.mem_cons] at hay ⊢
            rcases hay with rfl | hay
            · omega
            · have := ihy hay; omega
        have := aux rest ha
        omega
      omega
    · have := ih hnd.2 ha hb
      omega

/-- Exclusive-consumer isolation law: when `isExclusiveConsumer g roots c t = true`,
`t` is not a root, `c` is a live consumer of `t`, `liveRefCount g roots t = 1`, and
no other reachable node in `g` has an input edge to `t`. -/
theorem isExclusiveConsumer_spec {g : Graph} {roots : List Nat} {c t : Nat}
    (h : isExclusiveConsumer g roots c t = true) :
    t ∉ roots ∧
    c ∈ reachableFrom g roots ∧
    DirectEdge g c t ∧
    liveRefCount g roots t = 1 ∧
    ∀ p ∈ reachableFrom g roots, DirectEdge g p t → p = c := by
  unfold isExclusiveConsumer at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hnotroot, hc_reach⟩, hc_cnt⟩, hlive⟩ := h
  have hc_edge : DirectEdge g c t := (edgeCountFrom_pos_iff g c t).mp (by omega)
  refine ⟨hnotroot, hc_reach, hc_edge, hlive, ?_⟩
  intro p hp_reach hp_edge
  by_contra hne
  have hp_pos : 0 < edgeCountFrom g p t := (edgeCountFrom_pos_iff g p t).mpr hp_edge
  have hc_pos : 0 < edgeCountFrom g c t := by omega
  have hge2 : 2 ≤ liveEdgeRefCount g roots t :=
    sum_ge_two_of_two_pos hne (reachableFrom_nodup g roots) hp_reach hc_reach hp_pos hc_pos
  unfold liveRefCount at hlive
  omega

/-! ## Unaffected-Node Cache Transport Beyond a Common Suffix -/

/-- Any equal-length graph edit that only modifies offsets in `targets` preserves structure
on all `unaffectedNodes g₁ targets`, yielding a `ValidReuseMap` even for nodes above `targets`. -/
theorem unaffected_validReuseMap {g₁ g₂ : Graph} (hlen : g₁.length = g₂.length)
    (hv : valid g₁ = true) (targets : List Nat)
    (hagree : ∀ p, p < g₁.length → p ∉ targets → g₁[p]? = g₂[p]?) :
    ValidReuseMap g₁ g₂ (fun p => if p ∈ unaffectedNodes g₁ targets then some p else none) := by
  intro i j h
  dsimp only at h
  split at h
  · rename_i hunaff
    injection h with hij
    subst hij
    have hi₁ : i < g₁.length := ((mem_unaffectedNodes_iff g₁ targets i).mp hunaff).1
    have hi₂ : i < g₂.length := hlen ▸ hi₁
    have hnot : i ∉ targets := by
      intro hmem
      exact ((mem_unaffectedNodes_iff g₁ targets i).mp hunaff).2 i hmem hi₁ (.refl i)
    have hget₁ : g₁[i]? = some g₁[i] := List.getElem?_eq_getElem hi₁
    have hget₂ : g₂[i]? = some g₁[i] := (hagree i hi₁ hnot).symm.trans hget₁
    refine ⟨hi₂, hi₁, g₁[i], g₁[i], fun x => x, hget₂, hget₁, by cases g₁[i] <;> rfl, ?_⟩
    intro r hr
    have he : DirectEdge g₁ i (i + 1 + r) := by
      unfold DirectEdge inputsAt
      rw [hget₁]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    have hchild : i + 1 + r ∈ unaffectedNodes g₁ targets :=
      unaffectedNodes_closed_directEdge hv hunaff he
    simp [hchild]
  · cases h

/-- Transport law for cached `tabulate` values across any equal-length edit outside `targets`. -/
theorem tabulate_congr_unaffected {α : Type} [Inhabited α]
    {step : (Nat → α) → Node → α} (hstep : RefRespecting step)
    {g₁ g₂ : Graph} (hlen : g₁.length = g₂.length) (hv : valid g₁ = true)
    (targets : List Nat)
    (hagree : ∀ p, p < g₁.length → p ∉ targets → g₁[p]? = g₂[p]?)
    {p : Nat} (hp : p ∈ unaffectedNodes g₁ targets) :
    read (tabulate step g₂) p = read (tabulate step g₁) p :=
  tabulate_transport hstep (unaffected_validReuseMap hlen hv targets hagree) (by simp [hp])

/-- Evaluation invariance on unaffected nodes under any equal-length edit outside `targets`. -/
theorem tables_congr_unaffected (db : DB) {g₁ g₂ : Graph} (hlen : g₁.length = g₂.length)
    (hv : valid g₁ = true) (targets : List Nat)
    (hagree : ∀ p, p < g₁.length → p ∉ targets → g₁[p]? = g₂[p]?)
    {p : Nat} (hp : p ∈ unaffectedNodes g₁ targets) :
    read (tables db g₂) p = read (tables db g₁) p :=
  tabulate_congr_unaffected (refRespecting_exec db) hlen hv targets hagree hp

theorem read_tabulate_append {α : Type} [Inhabited α] (step : (Nat → α) → Node → α)
    (xs ys : Graph) (i : Nat) :
    read (tabulate step (xs ++ ys)) (i + xs.length) = read (tabulate step ys) i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [tabulate, read_cons, Nat.add_assoc] using ih

/-- Cached-value transport across `Expansion.rebuild` for every node unaffected by `targetId`,
even when `targetId` is rewritten with a replacement of different length (shifting offsets
and breaking any common suffix). -/
theorem Expansion.rebuild_tabulate_unaffected {α : Type} [Inhabited α]
    {step : (Nat → α) → Node → α} (hstep : RefRespecting step)
    (r : Expansion) (targetId : NodeId) (g : Graph) (hv : valid g = true) (p : Nat)
    (hp : p < g.length)
    (hunaff : ∀ q, Reach g p q → g.length - 1 - q ≠ targetId) :
    let b := r.rebuild (some targetId) g
    read (tabulate step b.graph) (b.translate p) = read (tabulate step g) p := by
  induction g generalizing p with
  | nil => simp at hp
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    let b := r.rebuild (some targetId) g
    let node := n.mapRefs b.translate
    let a := if (some targetId).all (· == g.length) then r.apply b.graph node else .keep node
    cases p with
    | zero =>
      have hne : g.length ≠ targetId := by
        have h0 := hunaff 0 (.refl 0)
        simpa [List.length_cons] using h0
      have ha : a = .keep node := by
        simp [a, Option.all, beq_false_of_ne (Ne.symm hne)]
      change read (tabulate step (a.nodes ++ b.graph)) a.output =
        step (read (tabulate step g)) n
      rw [ha]
      change step (read (tabulate step b.graph)) (n.mapRefs b.translate) =
        step (read (tabulate step g)) n
      rw [hstep.mapRefs]
      apply hstep.congr
      intro j hj
      have hj_lt : j < g.length := hv.1 j hj
      have hj_unaff : ∀ q, Reach g j q → g.length - 1 - q ≠ targetId := by
        intro q hq
        have hreach : Reach (n :: g) 0 (q + 1) := reach_cons_zero_succ.mpr ⟨j, hj, hq⟩
        have hneq := hunaff (q + 1) hreach
        have heq : g.length - 1 - q = (n :: g).length - 1 - (q + 1) := by simp; omega
        rw [heq]
        exact hneq
      exact ih hv.2 j hj_lt hj_unaff
    | succ p =>
      have hp' : p < g.length := by simp at hp; omega
      have hp_unaff : ∀ q, Reach g p q → g.length - 1 - q ≠ targetId := by
        intro q hq
        have hreach : Reach (n :: g) (p + 1) (q + 1) := reach_cons_succ.mpr hq
        have hneq := hunaff (q + 1) hreach
        have heq : g.length - 1 - q = (n :: g).length - 1 - (q + 1) := by simp; omega
        rw [heq]
        exact hneq
      change read (tabulate step (a.nodes ++ b.graph)) (b.translate p + a.nodes.length) =
        read (tabulate step g) p
      rw [read_tabulate_append]
      exact ih hv.2 p hp' hp_unaff

end SummonDB.DAG
