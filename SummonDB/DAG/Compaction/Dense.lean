import SummonDB.DAG.Equivalence.Outputs
import SummonDB.DAG.Reuse.Transport

namespace SummonDB.DAG

/-! ## Dense Live-Node Compaction

Compacts a `Graph` / `MultiRoot` to only nodes reachable from its roots, densely
renumbering surviving slots `0 .. retained.length - 1`, rewriting relative node inputs
and all ordered roots consistently, and proving validity, output equality, repeated-root
preservation, cached-value transport, and idempotence. -/

/-- Result of densely compacting a `Graph` with respect to a `live` demand set. -/
structure CompactResult where
  graph : Graph
  /-- Maps an old offset in `g` to its dense offset in `graph`, or `none` if dead. -/
  mapOffset : Nat → Option Nat
  /-- Surviving old offsets in strictly ascending order (`retained[q]? = some p ↔ mapOffset p = some q`). -/
  retained : List Nat
  /-- Number of retained input edges whose relative offset changed during compaction. -/
  remappedEdges : Nat
  /-- Number of original graph slots visited during compaction. -/
  visitedNodes : Nat

/-- Structural dense compaction matching `prune` and `reachableFrom`. -/
def compactGraph : Graph → List Nat → CompactResult
  | [], _ =>
    { graph := []
      mapOffset := fun _ => none
      retained := []
      remappedEdges := 0
      visitedNodes := 0 }
  | n :: g, live =>
    if 0 ∈ live then
      let res := compactGraph g (n.refs ++ older live).dedup
      let remap : Nat → Nat := fun r => (res.mapOffset r).getD 0
      let n' := n.mapRefs remap
      let changed := n.refs.countP (fun r => remap r != r)
      { graph := n' :: res.graph
        mapOffset := fun
          | 0 => some 0
          | i + 1 => (res.mapOffset i).map (· + 1)
        retained := 0 :: res.retained.map (· + 1)
        remappedEdges := changed + res.remappedEdges
        visitedNodes := res.visitedNodes + 1 }
    else
      let res := compactGraph g (older live).dedup
      { graph := res.graph
        mapOffset := fun
          | 0 => none
          | i + 1 => res.mapOffset i
        retained := res.retained.map (· + 1)
        remappedEdges := res.remappedEdges
        visitedNodes := res.visitedNodes + 1 }

theorem compactGraph_retained (g : Graph) (live : List Nat) :
    (compactGraph g live).retained = reachableFrom g live := by
  induction g generalizing live with
  | nil => rfl
  | cons n g ih =>
    unfold compactGraph reachableFrom
    split <;> simp [ih]

theorem compactGraph_length (g : Graph) (live : List Nat) :
    (compactGraph g live).graph.length = (reachableFrom g live).length := by
  induction g generalizing live with
  | nil => rfl
  | cons n g ih =>
    unfold compactGraph reachableFrom
    split <;> simp [ih]

theorem compactGraph_visitedNodes (g : Graph) (live : List Nat) :
    (compactGraph g live).visitedNodes = g.length := by
  induction g generalizing live with
  | nil => rfl
  | cons n g ih =>
    unfold compactGraph
    split <;> simp [ih]

theorem compactGraph_mapOffset_isSome_iff (g : Graph) (live : List Nat) (p : Nat) :
    ((compactGraph g live).mapOffset p).isSome ↔ p ∈ reachableFrom g live := by
  induction g generalizing live p with
  | nil => simp [compactGraph, reachableFrom]
  | cons n g ih =>
    unfold compactGraph reachableFrom
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0, if_pos h0]
      cases p with
      | zero => simp
      | succ p =>
        dsimp only
        have him := ih (n.refs ++ older live).dedup p
        cases hm : (compactGraph g (n.refs ++ older live).dedup).mapOffset p <;>
          simp [hm] at him ⊢ <;> simp [him]
    · rw [if_neg h0, if_neg h0]
      cases p with
      | zero =>
        simp only [Option.isSome_none, Bool.false_eq_true, List.mem_map, false_iff, not_exists]
        intro x ⟨_, hx⟩; omega
      | succ p =>
        dsimp only
        rw [ih]
        simp

theorem compactGraph_mapOffset_lt (g : Graph) (live : List Nat) {p q : Nat}
    (h : (compactGraph g live).mapOffset p = some q) :
    p < g.length ∧ q < (compactGraph g live).graph.length := by
  induction g generalizing live p q with
  | nil => simp [compactGraph] at h
  | cons n g ih =>
    unfold compactGraph at h ⊢
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0] at h ⊢
      cases p with
      | zero =>
        simp only [Option.some.injEq] at h
        subst h
        simp
      | succ p =>
        dsimp only at h
        cases hm : (compactGraph g (n.refs ++ older live).dedup).mapOffset p with
        | none => rw [hm] at h; cases h
        | some q' =>
          rw [hm] at h
          simp only [Option.map_some', Option.some.injEq] at h
          subst h
          obtain ⟨hp, hq⟩ := ih _ hm
          simp only [List.length_cons]
          omega
    · rw [if_neg h0] at h ⊢
      cases p with
      | zero => simp at h
      | succ p =>
        obtain ⟨hp, hq⟩ := ih _ h
        exact ⟨by simp; omega, hq⟩

theorem compactGraph_mapOffset_injective (g : Graph) (live : List Nat) {p₁ p₂ q : Nat}
    (h₁ : (compactGraph g live).mapOffset p₁ = some q)
    (h₂ : (compactGraph g live).mapOffset p₂ = some q) :
    p₁ = p₂ := by
  induction g generalizing live p₁ p₂ q with
  | nil => simp [compactGraph] at h₁
  | cons n g ih =>
    unfold compactGraph at h₁ h₂
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0] at h₁ h₂
      cases p₁ <;> cases p₂
      · rfl
      · simp only [Option.some.injEq] at h₁
        subst h₁
        dsimp only at h₂
        cases hm : (compactGraph g (n.refs ++ older live).dedup).mapOffset _ with
        | none => rw [hm] at h₂; cases h₂
        | some q' => rw [hm] at h₂; simp at h₂
      · simp only [Option.some.injEq] at h₂
        subst h₂
        dsimp only at h₁
        cases hm : (compactGraph g (n.refs ++ older live).dedup).mapOffset _ with
        | none => rw [hm] at h₁; cases h₁
        | some q' => rw [hm] at h₁; simp at h₁
      · dsimp only at h₁ h₂
        cases hm₁ : (compactGraph g (n.refs ++ older live).dedup).mapOffset _ with
        | none => rw [hm₁] at h₁; cases h₁
        | some q₁ =>
          cases hm₂ : (compactGraph g (n.refs ++ older live).dedup).mapOffset _ with
          | none => rw [hm₂] at h₂; cases h₂
          | some q₂ =>
            rw [hm₁] at h₁; rw [hm₂] at h₂
            simp only [Option.map_some', Option.some.injEq] at h₁ h₂
            have : q₁ = q₂ := by omega
            subst this
            exact congrArg Nat.succ (ih _ hm₁ hm₂)
    · rw [if_neg h0] at h₁ h₂
      cases p₁ <;> cases p₂
      · simp at h₁
      · simp at h₁
      · simp at h₂
      · exact congrArg Nat.succ (ih _ h₁ h₂)

theorem compactGraph_mapOffset_mono (g : Graph) (live : List Nat) {p₁ p₂ q₁ q₂ : Nat}
    (hlt : p₁ < p₂)
    (h₁ : (compactGraph g live).mapOffset p₁ = some q₁)
    (h₂ : (compactGraph g live).mapOffset p₂ = some q₂) :
    q₁ < q₂ := by
  induction g generalizing live p₁ p₂ q₁ q₂ with
  | nil => simp [compactGraph] at h₁
  | cons n g ih =>
    unfold compactGraph at h₁ h₂
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0] at h₁ h₂
      cases p₁ <;> cases p₂
      · omega
      · simp only [Option.some.injEq] at h₁
        subst h₁
        dsimp only at h₂
        cases hm : (compactGraph g (n.refs ++ older live).dedup).mapOffset _ with
        | none => rw [hm] at h₂; cases h₂
        | some q' =>
          rw [hm] at h₂
          simp only [Option.map_some', Option.some.injEq] at h₂
          omega
      · omega
      · dsimp only at h₁ h₂
        cases hm₁ : (compactGraph g (n.refs ++ older live).dedup).mapOffset _ with
        | none => rw [hm₁] at h₁; cases h₁
        | some a₁ =>
          cases hm₂ : (compactGraph g (n.refs ++ older live).dedup).mapOffset _ with
          | none => rw [hm₂] at h₂; cases h₂
          | some a₂ =>
            rw [hm₁] at h₁; rw [hm₂] at h₂
            simp only [Option.map_some', Option.some.injEq] at h₁ h₂
            have := ih _ (by omega) hm₁ hm₂
            omega
    · rw [if_neg h0] at h₁ h₂
      cases p₁ <;> cases p₂
      · simp at h₁
      · simp at h₁
      · omega
      · exact ih _ (by omega) h₁ h₂

theorem compactGraph_retained_getElem?_iff (g : Graph) (live : List Nat) (q p : Nat) :
    (compactGraph g live).retained[q]? = some p ↔ (compactGraph g live).mapOffset p = some q := by
  induction g generalizing live q p with
  | nil => simp [compactGraph]
  | cons n g ih =>
    unfold compactGraph
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0]
      cases q with
      | zero =>
        cases p with
        | zero => simp
        | succ p =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_ne_add_one, false_iff]
          cases (compactGraph g (n.refs ++ older live).dedup).mapOffset p <;> simp
      | succ q =>
        cases p with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_map, Option.some.injEq,
            Nat.zero_ne_add_one, iff_false]
          cases (compactGraph g (n.refs ++ older live).dedup).retained[q]? <;> simp
        | succ p =>
          simp only [List.getElem?_cons_succ, List.getElem?_map]
          cases hr : (compactGraph g (n.refs ++ older live).dedup).retained[q]? with
          | none =>
            have hnone : (compactGraph g (n.refs ++ older live).dedup).mapOffset p ≠ some q := by
              intro h; rw [← ih] at h; rw [hr] at h; cases h
            cases hm : (compactGraph g (n.refs ++ older live).dedup).mapOffset p with
            | none => simp
            | some q' =>
              simp only [Option.map_none', Option.map_some', reduceCtorEq, Option.some.injEq, false_iff]
              intro heq
              have : q' = q := by omega
              subst this
              exact hnone hm
          | some p' =>
            have hmp' : (compactGraph g (n.refs ++ older live).dedup).mapOffset p' = some q :=
              (ih _ q p').mp hr
            simp only [Option.map_some', Option.some.injEq]
            constructor
            · intro heq
              have : p' = p := by omega
              subst this
              simp [hmp']
            · intro hm
              cases hm' : (compactGraph g (n.refs ++ older live).dedup).mapOffset p with
              | none => rw [hm'] at hm; cases hm
              | some q' =>
                rw [hm'] at hm
                simp only [Option.map_some', Option.some.injEq] at hm
                have : q' = q := by omega
                subst this
                have : p' = p := compactGraph_mapOffset_injective g _ hmp' hm'
                omega
    · rw [if_neg h0]
      simp only [List.getElem?_map]
      cases p with
      | zero =>
        cases (compactGraph g (older live).dedup).retained[q]? <;> simp
      | succ p =>
        dsimp only
        cases hr : (compactGraph g (older live).dedup).retained[q]? with
        | none =>
          simp only [Option.map_none', reduceCtorEq, false_iff]
          intro h
          rw [← ih] at h
          rw [hr] at h
          cases h
        | some p' =>
          have hmp' : (compactGraph g (older live).dedup).mapOffset p' = some q :=
            (ih _ q p').mp hr
          simp only [Option.map_some', Option.some.injEq]
          constructor
          · intro heq
            have : p' = p := by omega
            subst this
            exact hmp'
          · intro hm
            have : p' = p := compactGraph_mapOffset_injective g _ hmp' hm
            omega

theorem compactGraph_valid (g : Graph) (live : List Nat) (hv : valid g = true) :
    valid (compactGraph g live).graph = true := by
  induction g generalizing live with
  | nil => rfl
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    unfold compactGraph
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0]
      simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Node.refs_map,
        List.mem_map]
      refine ⟨?_, ih _ hv.2⟩
      rintro r' ⟨r, hr, rfl⟩
      have hlt : r < g.length := hv.1 r hr
      have hreach : r ∈ reachableFrom g (n.refs ++ older live).dedup :=
        (mem_reachableFrom_iff g _ r).mpr ⟨hlt, ⟨r, by simp [hr], .refl r⟩⟩
      have hisSome := (compactGraph_mapOffset_isSome_iff g _ r).mpr hreach
      cases hm : (compactGraph g (n.refs ++ older live).dedup).mapOffset r with
      | none => rw [hm] at hisSome; simp at hisSome
      | some q =>
        simpa using (compactGraph_mapOffset_lt g _ hm).2
    · rw [if_neg h0]
      exact ih _ hv.2

/-- Every retained node `q` in `(compactGraph g live).graph` is obtained from its original node
`g[p]` by remapping each relative reference `r` via the tail compaction map. -/
theorem compactGraph_validReuseMap (g : Graph) (live : List Nat) (hv : valid g = true) :
    ValidReuseMap g (compactGraph g live).graph (fun q => (compactGraph g live).retained[q]?) := by
  induction g generalizing live with
  | nil =>
    intro i j h
    simp [compactGraph] at h
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    intro q p hqp
    have hmap : (compactGraph (n :: g) live).mapOffset p = some q :=
      (compactGraph_retained_getElem?_iff (n :: g) live q p).mp hqp
    unfold compactGraph at hqp hmap ⊢
    by_cases h0 : 0 ∈ live
    · rw [if_pos h0] at hqp hmap ⊢
      let res := compactGraph g (n.refs ++ older live).dedup
      let remap : Nat → Nat := fun r => (res.mapOffset r).getD 0
      cases q with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hqp
        subst hqp
        refine ⟨by simp, by simp, n.mapRefs remap, n, remap, rfl, rfl, rfl, ?_⟩
        intro r hr
        have hlt : r < g.length := hv.1 r hr
        have hreach : r ∈ reachableFrom g (n.refs ++ older live).dedup :=
          (mem_reachableFrom_iff g _ r).mpr ⟨hlt, ⟨r, by simp [hr], .refl r⟩⟩
        have hisSome := (compactGraph_mapOffset_isSome_iff g _ r).mpr hreach
        cases hm : res.mapOffset r with
        | none => rw [hm] at hisSome; simp at hisSome
        | some q' =>
          have hret : res.retained[q']? = some r :=
            (compactGraph_retained_getElem?_iff g _ q' r).mpr hm
          have hidx : 0 + 1 + remap r = q' + 1 := by
            simp only [remap, hm, Option.getD_some]
            omega
          rw [hidx]
          dsimp only
          rw [List.getElem?_cons_succ, List.getElem?_map, hret]
          simp only [Option.map_some', Option.some.injEq]
          omega
      | succ q =>
        simp only [List.getElem?_cons_succ, List.getElem?_map] at hqp
        cases hr : res.retained[q]? with
        | none => rw [hr] at hqp; cases hqp
        | some p' =>
          rw [hr] at hqp
          simp only [Option.map_some', Option.some.injEq] at hqp
          subst hqp
          obtain ⟨hq', hp', n_u, n_g, f, hu, hg, hf, hrefs⟩ := ih _ hv.2 q p' hr
          refine ⟨by simp; omega, by simp; omega, n_u, n_g, f, hu, hg, hf, ?_⟩
          intro r hrmem
          have hchild := hrefs r hrmem
          have hidx : q + 1 + 1 + f r = (q + 1 + f r) + 1 := by omega
          rw [hidx]
          simp only [List.getElem?_cons_succ, List.getElem?_map, hchild, Option.map_some', Option.some.injEq]
          omega
    · rw [if_neg h0] at hqp hmap ⊢
      let res := compactGraph g (older live).dedup
      simp only [List.getElem?_map] at hqp
      cases hr : res.retained[q]? with
      | none => rw [hr] at hqp; cases hqp
      | some p' =>
        rw [hr] at hqp
        simp only [Option.map_some', Option.some.injEq] at hqp
        subst hqp
        obtain ⟨hq', hp', n_u, n_g, f, hu, hg, hf, hrefs⟩ := ih _ hv.2 q p' hr
        refine ⟨hq', by simp; omega, n_u, n_g, f, hu, hg, hf, ?_⟩
        intro r hrmem
        have hchild := hrefs r hrmem
        simp only [List.getElem?_map, hchild, Option.map_some', Option.some.injEq]
        omega

/-- General cached-value transport across dense compaction for any `RefRespecting` transfer. -/
theorem compactGraph_tabulate {α : Type} [Inhabited α]
    {step : (Nat → α) → Node → α} (hstep : RefRespecting step)
    (g : Graph) (live : List Nat) (hv : valid g = true) {p q : Nat}
    (hm : (compactGraph g live).mapOffset p = some q) :
    read (tabulate step (compactGraph g live).graph) q = read (tabulate step g) p := by
  have hret := (compactGraph_retained_getElem?_iff g live q p).mpr hm
  exact tabulate_transport hstep (compactGraph_validReuseMap g live hv) hret

/-- Evaluation preservation across dense compaction for every retained node. -/
theorem compactGraph_tables (db : DB) (g : Graph) (live : List Nat) (hv : valid g = true)
    {p q : Nat} (hm : (compactGraph g live).mapOffset p = some q) :
    read (tables db (compactGraph g live).graph) q = read (tables db g) p :=
  compactGraph_tabulate (refRespecting_exec db) g live hv hm

/-- Dense compaction preserves direct edges between reachable nodes. -/
theorem compactGraph_directEdge (g : Graph) (live : List Nat) (hv : valid g = true)
    {p₁ p₂ q₁ q₂ : Nat}
    (he : DirectEdge g p₁ p₂)
    (h₁ : (compactGraph g live).mapOffset p₁ = some q₁)
    (h₂ : (compactGraph g live).mapOffset p₂ = some q₂) :
    DirectEdge (compactGraph g live).graph q₁ q₂ := by
  have hret₁ := (compactGraph_retained_getElem?_iff g live q₁ p₁).mpr h₁
  obtain ⟨_, _, n_u, n_g, f, hu, hg, hf, hrefs⟩ :=
    compactGraph_validReuseMap g live hv q₁ p₁ hret₁
  unfold DirectEdge inputsAt at he ⊢
  rw [hg] at he
  rw [hu]
  simp only [List.mem_map] at he ⊢
  obtain ⟨r, hr, hp₂⟩ := he
  refine ⟨f r, by rw [hf, Node.refs_map]; exact List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
  have hchild := hrefs r hr
  have hmap_child : (compactGraph g live).mapOffset (p₁ + 1 + r) = some (q₁ + 1 + f r) :=
    (compactGraph_retained_getElem?_iff g live (q₁ + 1 + f r) (p₁ + 1 + r)).mp hchild
  rw [hp₂] at hmap_child
  rw [h₂] at hmap_child
  injection hmap_child with heq
  exact heq.symm

/-- Dense compaction preserves transitive reachability between reachable nodes. -/
theorem compactGraph_reach (g : Graph) (live : List Nat) (hv : valid g = true)
    {p₁ p₂ q₁ q₂ : Nat}
    (hr : Reach g p₁ p₂)
    (h₁ : (compactGraph g live).mapOffset p₁ = some q₁)
    (h₂ : (compactGraph g live).mapOffset p₂ = some q₂) :
    Reach (compactGraph g live).graph q₁ q₂ := by
  induction hr generalizing q₁ with
  | refl x =>
    rw [h₁] at h₂
    injection h₂ with hq
    subst hq
    exact .refl q₁
  | @step x y z e hrest ih =>
    have hx_reach : x ∈ reachableFrom g live :=
      (compactGraph_mapOffset_isSome_iff g live x).mp (by simp [h₁])
    have hy_reach : y ∈ reachableFrom g live :=
      reachableFrom_closed hv hx_reach e
    have hy_isSome := (compactGraph_mapOffset_isSome_iff g live y).mpr hy_reach
    cases hm : (compactGraph g live).mapOffset y with
    | none => rw [hm] at hy_isSome; simp at hy_isSome
    | some qy =>
      have he' := compactGraph_directEdge g live hv e h₁ hm
      exact .step he' (ih hm h₂)

/-- When `g` is valid and every node in `g` is already reachable from `live`, `compactGraph` is the identity. -/
theorem compactGraph_all_reachable_id (g : Graph) (live : List Nat) (hv : valid g = true)
    (hall : ∀ i < g.length, i ∈ reachableFrom g live) :
    (compactGraph g live).graph = g ∧
    ∀ i < g.length, (compactGraph g live).mapOffset i = some i := by
  induction g generalizing live with
  | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    have h0_reach : 0 ∈ reachableFrom (n :: g) live := hall 0 (by simp)
    have h0 : 0 ∈ live := by
      unfold reachableFrom at h0_reach
      split at h0_reach
      · assumption
      · simp only [List.mem_map] at h0_reach
        obtain ⟨_, _, hne⟩ := h0_reach
        omega
    have htail : ∀ i < g.length, i ∈ reachableFrom g (n.refs ++ older live).dedup := by
      intro i hi
      have hsucc := hall (i + 1) (by simp; omega)
      unfold reachableFrom at hsucc
      rw [if_pos h0] at hsucc
      simp only [List.mem_cons, Nat.add_one_ne_zero, false_or, List.mem_map] at hsucc
      obtain ⟨j, hj, heq⟩ := hsucc
      have : j = i := by omega
      subst this
      exact hj
    obtain ⟨hgraph, hmap⟩ := ih (n.refs ++ older live).dedup hv.2 htail
    unfold compactGraph
    rw [if_pos h0]
    dsimp only
    constructor
    · rw [hgraph]
      congr 1
      have hnode : n.mapRefs (fun r => ((compactGraph g (n.refs ++ older live).dedup).mapOffset r).getD 0) =
          n.mapRefs id := by
        apply Node.mapRefs_congr
        intro r hr
        rw [hmap r (hv.1 r hr)]
        rfl
      rw [hnode]
      cases n <;> rfl
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        have hi' : i < g.length := by simp at hi; omega
        dsimp only
        rw [hmap i hi']
        rfl

/-- Summary metrics for a dense compaction pass. -/
structure CompactionStats where
  originalSlots : Nat
  retainedSlots : Nat
  removedSlots : Nat
  remappedEdges : Nat
  visitedNodes : Nat
  deriving Repr, DecidableEq

/-- Full result of compacting a valid `MultiRoot`, including offset translation and metrics. -/
structure Compacted where
  plan : MultiRoot
  mapOffset : Nat → Option Nat
  retained : List Nat
  stats : CompactionStats

/-- Checked dense compaction: rejects invalid `MultiRoot` inputs with `none`. -/
def MultiRoot.compactChecked (m : MultiRoot) : Option Compacted :=
  if m.valid then
    let res := compactGraph m.graph m.roots
    let newRoots := m.roots.map (fun r => (res.mapOffset r).getD 0)
    some
      { plan := ⟨res.graph, newRoots⟩
        mapOffset := res.mapOffset
        retained := res.retained
        stats :=
          { originalSlots := m.graph.length
            retainedSlots := res.graph.length
            removedSlots := m.graph.length - res.graph.length
            remappedEdges := res.remappedEdges
            visitedNodes := res.visitedNodes } }
  else
    none

/-- Total dense compaction: compacts valid `MultiRoot` plans and leaves invalid inputs unchanged. -/
def MultiRoot.compact (m : MultiRoot) : MultiRoot :=
  match m.compactChecked with
  | some c => c.plan
  | none => m

theorem MultiRoot.compactChecked_isSome_iff (m : MultiRoot) :
    m.compactChecked.isSome ↔ m.valid = true := by
  unfold MultiRoot.compactChecked
  by_cases hv : m.valid = true <;> simp [hv]

theorem MultiRoot.compactChecked_valid {m : MultiRoot} {c : Compacted}
    (h : m.compactChecked = some c) : c.plan.valid = true := by
  unfold MultiRoot.compactChecked at h
  split at h
  · rename_i hv
    injection h with hc
    subst hc
    simp only [MultiRoot.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨compactGraph_valid m.graph m.roots hv.1, ?_⟩
    intro r' hr'
    rw [List.mem_map] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    have hlt := hv.2 r hr
    have hreach : r ∈ reachableFrom m.graph m.roots :=
      (mem_reachableFrom_iff m.graph m.roots r).mpr ⟨hlt, ⟨r, hr, .refl r⟩⟩
    have hisSome := (compactGraph_mapOffset_isSome_iff m.graph m.roots r).mpr hreach
    cases hm : (compactGraph m.graph m.roots).mapOffset r with
    | none => rw [hm] at hisSome; simp at hisSome
    | some q =>
      simpa using (compactGraph_mapOffset_lt m.graph m.roots hm).2
  · cases h

theorem MultiRoot.compact_valid (m : MultiRoot) (hv : m.valid = true) :
    m.compact.valid = true := by
  unfold MultiRoot.compact
  cases h : m.compactChecked with
  | none =>
    have := (m.compactChecked_isSome_iff).mpr hv
    rw [h] at this
    simp at this
  | some c => exact MultiRoot.compactChecked_valid h

theorem MultiRoot.compact_valid_iff (m : MultiRoot) :
    m.compact.valid = m.valid := by
  by_cases hv : m.valid = true
  · rw [hv, m.compact_valid hv]
  · have hfalse : m.valid = false := Bool.eq_false_iff.mpr hv
    have hnone : m.compactChecked = none := by
      unfold MultiRoot.compactChecked
      simp [hfalse]
    simp [MultiRoot.compact, hnone, hfalse]

theorem MultiRoot.compactChecked_eval (db : DB) {m : MultiRoot} {c : Compacted}
    (h : m.compactChecked = some c) : c.plan.eval db = m.eval db := by
  unfold MultiRoot.compactChecked at h
  split at h
  · rename_i hv
    injection h with hc
    subst hc
    simp only [MultiRoot.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    unfold MultiRoot.eval evalRoots
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    have hlt := hv.2 r hr
    have hreach : r ∈ reachableFrom m.graph m.roots :=
      (mem_reachableFrom_iff m.graph m.roots r).mpr ⟨hlt, ⟨r, hr, .refl r⟩⟩
    have hisSome := (compactGraph_mapOffset_isSome_iff m.graph m.roots r).mpr hreach
    cases hm : (compactGraph m.graph m.roots).mapOffset r with
    | none => rw [hm] at hisSome; simp at hisSome
    | some q =>
      dsimp only [Function.comp_def]
      rw [hm, Option.getD_some]
      exact compactGraph_tables db m.graph m.roots hv.1 hm
  · cases h

theorem MultiRoot.compact_eval (db : DB) (m : MultiRoot) :
    m.compact.eval db = m.eval db := by
  unfold MultiRoot.compact
  cases h : m.compactChecked with
  | none => rfl
  | some c => exact MultiRoot.compactChecked_eval db h

theorem MultiRoot.compact_equivalent (m : MultiRoot) :
    m.compact.Equivalent m :=
  fun db => m.compact_eval db

theorem Refines.compact_left (P : DB → Prop) (obs : Observation) (m : MultiRoot) :
    Refines P obs m.compact m :=
  of_equivalent m.compact_equivalent

theorem Refines.compact_right (P : DB → Prop) (obs : Observation) (m : MultiRoot) :
    Refines P obs m m.compact :=
  (compact_left P obs m).symm

theorem MultiRoot.compact_roots_length (m : MultiRoot) :
    m.compact.roots.length = m.roots.length := by
  unfold MultiRoot.compact MultiRoot.compactChecked
  by_cases hv : m.valid = true
  · simp [hv]
  · simp [hv]

theorem MultiRoot.compactChecked_validReuseMap {m : MultiRoot} {c : Compacted}
    (h : m.compactChecked = some c) :
    ValidReuseMap m.graph c.plan.graph (fun q => c.retained[q]?) := by
  unfold MultiRoot.compactChecked at h
  split at h
  · rename_i hv
    injection h with hc
    subst hc
    simp only [MultiRoot.valid, Bool.and_eq_true] at hv
    exact compactGraph_validReuseMap m.graph m.roots hv.1
  · cases h

theorem MultiRoot.compactChecked_tabulate {α : Type} [Inhabited α]
    {step : (Nat → α) → Node → α} (hstep : RefRespecting step)
    {m : MultiRoot} {c : Compacted} (h : m.compactChecked = some c)
    {p q : Nat} (hm : c.mapOffset p = some q) :
    read (tabulate step c.plan.graph) q = read (tabulate step m.graph) p := by
  unfold MultiRoot.compactChecked at h
  split at h
  · rename_i hv
    injection h with hc
    subst hc
    simp only [MultiRoot.valid, Bool.and_eq_true] at hv
    exact compactGraph_tabulate hstep m.graph m.roots hv.1 hm
  · cases h

/-- Repeated roots are preserved exactly: two root positions share a node after compaction
iff they shared a node before compaction. -/
theorem MultiRoot.compact_repeated_roots_iff (m : MultiRoot) (hv : m.valid = true) (a b : Nat) :
    m.compact.roots[a]? = m.compact.roots[b]? ↔ m.roots[a]? = m.roots[b]? := by
  unfold MultiRoot.compact MultiRoot.compactChecked
  rw [if_pos hv]
  simp only [List.getElem?_map]
  simp only [MultiRoot.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  cases ha : m.roots[a]? with
  | none =>
    cases hb : m.roots[b]? <;> simp
  | some ra =>
    cases hb : m.roots[b]? with
    | none => simp
    | some rb =>
      simp only [Option.map_some', Option.some.injEq]
      have hra : ra ∈ m.roots := List.mem_of_getElem? ha
      have hrb : rb ∈ m.roots := List.mem_of_getElem? hb
      have hreach_a : ra ∈ reachableFrom m.graph m.roots :=
        (mem_reachableFrom_iff m.graph m.roots ra).mpr ⟨hv.2 ra hra, ⟨ra, hra, .refl ra⟩⟩
      have hreach_b : rb ∈ reachableFrom m.graph m.roots :=
        (mem_reachableFrom_iff m.graph m.roots rb).mpr ⟨hv.2 rb hrb, ⟨rb, hrb, .refl rb⟩⟩
      have hisA := (compactGraph_mapOffset_isSome_iff m.graph m.roots ra).mpr hreach_a
      have hisB := (compactGraph_mapOffset_isSome_iff m.graph m.roots rb).mpr hreach_b
      cases hma : (compactGraph m.graph m.roots).mapOffset ra with
      | none => rw [hma] at hisA; simp at hisA
      | some qa =>
        cases hmb : (compactGraph m.graph m.roots).mapOffset rb with
        | none => rw [hmb] at hisB; simp at hisB
        | some qb =>
          simp only [Option.getD_some]
          constructor
          · intro hq
            subst hq
            exact compactGraph_mapOffset_injective m.graph m.roots hma hmb
          · intro hr
            subst hr
            rw [hma] at hmb
            injection hmb

/-- Root multiplicity is preserved for every retained node. -/
theorem MultiRoot.compactChecked_rootRefCount {m : MultiRoot} {c : Compacted}
    (h : m.compactChecked = some c) {r r' : Nat} (hm : c.mapOffset r = some r') :
    rootRefCount c.plan.roots r' = rootRefCount m.roots r := by
  unfold MultiRoot.compactChecked at h
  split at h
  · rename_i hv
    injection h with hc
    subst hc
    simp only [MultiRoot.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    dsimp only at hm
    unfold rootRefCount
    have aux : ∀ rs : List Nat, (∀ x ∈ rs, x < m.graph.length ∧ x ∈ m.roots) →
        (rs.map (fun x => ((compactGraph m.graph m.roots).mapOffset x).getD 0)).count r' =
        rs.count r := by
      intro rs hrs
      induction rs with
      | nil => rfl
      | cons x xs ih =>
        have hx := hrs x (by simp)
        have hxs : ∀ y ∈ xs, y < m.graph.length ∧ y ∈ m.roots :=
          fun y hy => hrs y (List.mem_cons_of_mem x hy)
        have hreach : x ∈ reachableFrom m.graph m.roots :=
          (mem_reachableFrom_iff m.graph m.roots x).mpr ⟨hx.1, ⟨x, hx.2, .refl x⟩⟩
        have his := (compactGraph_mapOffset_isSome_iff m.graph m.roots x).mpr hreach
        cases hmx : (compactGraph m.graph m.roots).mapOffset x with
        | none => rw [hmx] at his; simp at his
        | some qx =>
          simp only [List.map_cons, List.count_cons, hmx, Option.getD_some, ih hxs]
          by_cases hxeq : x = r
          · subst hxeq
            rw [hmx] at hm
            injection hm with hq
            subst hq
            simp
          · have hqne : qx ≠ r' := by
              intro heq
              subst heq
              exact hxeq (compactGraph_mapOffset_injective m.graph m.roots hmx hm)
            simp [beq_false_of_ne hxeq, beq_false_of_ne hqne]
    exact aux m.roots (fun x hx => ⟨hv.2 x hx, hx⟩)
  · cases h

/-- After compacting a valid `MultiRoot`, every node in the compacted graph is reachable. -/
theorem MultiRoot.compact_all_reachable (m : MultiRoot) (hv : m.valid = true) :
    ∀ q < m.compact.graph.length, q ∈ m.compact.reachable := by
  unfold MultiRoot.compact MultiRoot.compactChecked MultiRoot.reachable
  rw [if_pos hv]
  dsimp only
  simp only [MultiRoot.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  intro q hq
  have hlen : (compactGraph m.graph m.roots).retained.length =
      (compactGraph m.graph m.roots).graph.length := by
    rw [compactGraph_retained, compactGraph_length]
  have hq_ret : q < (compactGraph m.graph m.roots).retained.length := hlen ▸ hq
  cases hret : (compactGraph m.graph m.roots).retained[q]? with
  | none => exact absurd (List.getElem?_eq_none_iff.mp hret) (Nat.not_le.mpr hq_ret)
  | some p =>
    have hmp : (compactGraph m.graph m.roots).mapOffset p = some q :=
      (compactGraph_retained_getElem?_iff m.graph m.roots q p).mp hret
    have hp_reach : p ∈ reachableFrom m.graph m.roots :=
      (compactGraph_mapOffset_isSome_iff m.graph m.roots p).mp (by simp [hmp])
    obtain ⟨_, ⟨r, hr, hreach_rp⟩⟩ := (mem_reachableFrom_iff m.graph m.roots p).mp hp_reach
    have hr_reach : r ∈ reachableFrom m.graph m.roots :=
      (mem_reachableFrom_iff m.graph m.roots r).mpr ⟨hv.2 r hr, ⟨r, hr, .refl r⟩⟩
    have his_r := (compactGraph_mapOffset_isSome_iff m.graph m.roots r).mpr hr_reach
    cases hmr : (compactGraph m.graph m.roots).mapOffset r with
    | none => rw [hmr] at his_r; simp at his_r
    | some qr =>
      have hreach_q : Reach (compactGraph m.graph m.roots).graph qr q :=
        compactGraph_reach m.graph m.roots hv.1 hreach_rp hmr hmp
      refine (mem_reachableFrom_iff _ _ q).mpr ⟨hq, ⟨qr, ?_, hreach_q⟩⟩
      exact List.mem_map.mpr ⟨r, hr, by simp [hmr]⟩

theorem MultiRoot.compact_no_dead (m : MultiRoot) (hv : m.valid = true) :
    m.compact.deadNodes = [] := by
  change DAG.deadNodes m.compact.graph m.compact.roots = []
  unfold DAG.deadNodes
  rw [List.filter_eq_nil_iff]
  intro q hq
  have hlt := List.mem_range.mp hq
  have hreach := m.compact_all_reachable hv q hlt
  simp [MultiRoot.reachable] at hreach
  simp [hreach]

/-- Stability on a second compaction: `m.compact.compact = m.compact` for every `MultiRoot`. -/
theorem MultiRoot.compact_idempotent (m : MultiRoot) :
    m.compact.compact = m.compact := by
  by_cases hv : m.valid = true
  · have hv' : m.compact.valid = true := m.compact_valid hv
    have hall : ∀ q < m.compact.graph.length, q ∈ reachableFrom m.compact.graph m.compact.roots :=
      m.compact_all_reachable hv
    have hvg' : DAG.valid m.compact.graph = true := (Bool.and_eq_true _ _ |>.mp hv').1
    have hroots' : ∀ r ∈ m.compact.roots, r < m.compact.graph.length := by
      have h := (Bool.and_eq_true _ _ |>.mp hv').2
      simpa only [List.all_eq_true, decide_eq_true_eq] using h
    obtain ⟨hgraph, hmap⟩ := compactGraph_all_reachable_id m.compact.graph m.compact.roots hvg' hall
    cases hm' : m.compact with
    | mk g' rs' =>
      rw [hm'] at hv' hgraph hmap hroots'
      unfold MultiRoot.compact MultiRoot.compactChecked
      rw [if_pos hv']
      dsimp only
      rw [MultiRoot.mk.injEq]
      refine ⟨hgraph, ?_⟩
      exact (List.map_congr_left (fun r hr => by rw [hmap r (hroots' r hr)]; rfl)).trans (List.map_id rs')
  · have hfalse : m.valid = false := Bool.eq_false_iff.mpr hv
    have hnone : m.compactChecked = none := by
      unfold MultiRoot.compactChecked
      simp [hfalse]
    have heq : m.compact = m := by simp [MultiRoot.compact, hnone]
    rw [heq, heq]

end SummonDB.DAG
