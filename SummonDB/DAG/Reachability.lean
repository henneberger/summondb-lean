import SummonDB.DAG.MultiRoot

namespace SummonDB.DAG

/-- Input producer offsets referenced by the node at offset `p`, preserving operand order and multiplicity. -/
def inputsAt (g : Graph) (p : Nat) : List Nat :=
  match g[p]? with
  | none => []
  | some n => n.refs.map (fun r => p + 1 + r)

theorem inputsAt_nil (p : Nat) : inputsAt [] p = [] := rfl

theorem inputsAt_cons_zero (n : Node) (g : Graph) :
    inputsAt (n :: g) 0 = n.refs.map (· + 1) := by
  simp [inputsAt, Nat.add_comm]

theorem inputsAt_cons_succ (n : Node) (g : Graph) (p : Nat) :
    inputsAt (n :: g) (p + 1) = (inputsAt g p).map (· + 1) := by
  unfold inputsAt
  cases h : g[p]? with
  | none => simp [h]
  | some m =>
    simp only [List.getElem?_cons_succ, h, List.map_map]
    apply List.map_congr_left
    intro r _
    dsimp [Function.comp_def]
    omega

theorem inputsAt_lt {g : Graph} {p q : Nat} (hq : q ∈ inputsAt g p) : p < q := by
  unfold inputsAt at hq
  cases h : g[p]? with
  | none => simp [h] at hq
  | some n =>
    simp only [h, List.mem_map] at hq
    obtain ⟨r, _, rfl⟩ := hq
    omega

theorem inputsAt_src_lt {g : Graph} {p q : Nat} (hq : q ∈ inputsAt g p) : p < g.length := by
  unfold inputsAt at hq
  cases h : g[p]? with
  | none => simp [h] at hq
  | some n =>
    exact (List.getElem?_eq_some_iff.mp h).1

theorem inputsAt_eq_nil_of_ge {g : Graph} {p : Nat} (hp : g.length ≤ p) :
    inputsAt g p = [] := by
  unfold inputsAt
  rw [List.getElem?_eq_none hp]

theorem valid_iff_inputs_lt (g : Graph) :
    valid g = true ↔ ∀ p, ∀ q ∈ inputsAt g p, q < g.length := by
  induction g with
  | nil =>
    simp [valid, inputsAt]
  | cons n g ih =>
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hhead, htail⟩ p q hq
      cases p with
      | zero =>
        rw [inputsAt_cons_zero, List.mem_map] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        have hlt := hhead r hr
        simp only [List.length_cons]
        omega
      | succ p =>
        rw [inputsAt_cons_succ, List.mem_map] at hq
        obtain ⟨q', hq', rfl⟩ := hq
        have hlt := htail p q' hq'
        simp only [List.length_cons]
        omega
    · intro hall
      refine ⟨?_, ?_⟩
      · intro r hr
        have hlt := hall 0 (r + 1) (by rw [inputsAt_cons_zero]; exact List.mem_map.mpr ⟨r, hr, rfl⟩)
        simp only [List.length_cons] at hlt
        omega
      · intro p q hq
        have hlt := hall (p + 1) (q + 1) (by rw [inputsAt_cons_succ]; exact List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp only [List.length_cons] at hlt
        omega

/-- Direct consumer-to-producer edge `src → dst` in absolute graph offsets. -/
def DirectEdge (g : Graph) (src dst : Nat) : Prop := dst ∈ inputsAt g src

theorem directEdge_lt {g : Graph} {src dst : Nat} (h : DirectEdge g src dst) : src < dst :=
  inputsAt_lt h

theorem directEdge_src_lt {g : Graph} {src dst : Nat} (h : DirectEdge g src dst) :
    src < g.length :=
  inputsAt_src_lt h

theorem directEdge_dst_lt {g : Graph} {src dst : Nat}
    (hv : valid g = true) (h : DirectEdge g src dst) : dst < g.length :=
  (valid_iff_inputs_lt g).mp hv src dst h

theorem directEdge_cons_zero {n : Node} {g : Graph} {q : Nat} :
    DirectEdge (n :: g) 0 q ↔ ∃ r ∈ n.refs, q = r + 1 := by
  simp only [DirectEdge, inputsAt_cons_zero, List.mem_map, eq_comm]

theorem directEdge_cons_succ {n : Node} {g : Graph} {p q : Nat} :
    DirectEdge (n :: g) (p + 1) (q + 1) ↔ DirectEdge g p q := by
  simp only [DirectEdge, inputsAt_cons_succ, List.mem_map]
  constructor
  · rintro ⟨q', hq', heq⟩
    have : q' = q := by omega
    subst this
    exact hq'
  · intro h
    exact ⟨q, h, rfl⟩

/-- Transitive reachability from `src` to `dst` along input edges. -/
inductive Reach (g : Graph) : Nat → Nat → Prop where
  | refl (p : Nat) : Reach g p p
  | step {p q r : Nat} : DirectEdge g p q → Reach g q r → Reach g p r

theorem reach_trans {g : Graph} {p q r : Nat}
    (h₁ : Reach g p q) (h₂ : Reach g q r) : Reach g p r := by
  induction h₁ with
  | refl => exact h₂
  | step e _ ih => exact .step e (ih h₂)

theorem reach_le {g : Graph} {p q : Nat} (h : Reach g p q) : p ≤ q := by
  induction h with
  | refl => exact Nat.le_refl _
  | step e _ ih =>
    have hlt := directEdge_lt e
    omega

theorem reach_antisymm {g : Graph} {p q : Nat}
    (h₁ : Reach g p q) (h₂ : Reach g q p) : p = q :=
  Nat.le_antisymm (reach_le h₁) (reach_le h₂)

/-- Relative-offset graphs are inherently acyclic: no node can reach itself in one or more steps. -/
theorem no_cycle {g : Graph} {p q : Nat}
    (h₁ : DirectEdge g p q) (h₂ : Reach g q p) : False := by
  have hlt := directEdge_lt h₁
  have hle := reach_le h₂
  omega

theorem reach_cons_succ {n : Node} {g : Graph} {p q : Nat} :
    Reach (n :: g) (p + 1) (q + 1) ↔ Reach g p q := by
  constructor
  · intro h
    generalize ha : p + 1 = a at h
    generalize hb : q + 1 = b at h
    induction h generalizing p q with
    | refl x =>
      have : p = q := by omega
      subst this
      exact .refl p
    | @step x y z e hrest ih =>
      subst ha
      have hlt : p + 1 < y := directEdge_lt e
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have e' : DirectEdge g p y' := directEdge_cons_succ.mp e
      exact .step e' (ih rfl hb)
  · intro h
    induction h with
    | refl x => exact .refl (x + 1)
    | step e _ ih => exact .step (directEdge_cons_succ.mpr e) ih

theorem reach_cons_zero_succ {n : Node} {g : Graph} {q : Nat} :
    Reach (n :: g) 0 (q + 1) ↔ ∃ r ∈ n.refs, Reach g r q := by
  constructor
  · intro h
    cases h with
    | @step _ y _ e hrest =>
      obtain ⟨r, hr, rfl⟩ := directEdge_cons_zero.mp e
      exact ⟨r, hr, reach_cons_succ.mp hrest⟩
  · rintro ⟨r, hr, hrest⟩
    exact .step (directEdge_cons_zero.mpr ⟨r, hr, rfl⟩) (reach_cons_succ.mpr hrest)

/-- `target` is reachable from at least one root offset in `roots`. -/
def ReachFrom (g : Graph) (roots : List Nat) (target : Nat) : Prop :=
  ∃ r ∈ roots, Reach g r target

theorem mem_older_iff (live : List Nat) (i : Nat) :
    i ∈ older live ↔ i + 1 ∈ live := by
  unfold older
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hfx⟩
    cases x with
    | zero => cases hfx
    | succ j =>
      injection hfx with hj
      subst hj
      exact hx
  · intro h
    exact ⟨i + 1, h, rfl⟩

/-- Compute all in-bounds offsets reachable from `roots`, in strictly ascending offset order
(consumer-before-producer, duplicate-free). -/
def reachableFrom : Graph → List Nat → List Nat
  | [], _ => []
  | n :: g, live =>
    if 0 ∈ live then
      0 :: (reachableFrom g (n.refs ++ older live).dedup).map (· + 1)
    else
      (reachableFrom g (older live).dedup).map (· + 1)

theorem mem_reachableFrom_iff (g : Graph) (roots : List Nat) (q : Nat) :
    q ∈ reachableFrom g roots ↔ q < g.length ∧ ReachFrom g roots q := by
  induction g generalizing roots q with
  | nil =>
    simp [reachableFrom]
  | cons n g ih =>
    unfold reachableFrom
    by_cases h0 : 0 ∈ roots
    · rw [if_pos h0]
      cases q with
      | zero =>
        simp only [List.mem_cons, true_or, List.length_cons, Nat.zero_lt_succ, true_and, true_iff]
        exact ⟨0, h0, .refl 0⟩
      | succ q =>
        simp only [List.mem_cons, Nat.add_one_ne_zero, false_or, List.mem_map]
        constructor
        · rintro ⟨q', hq', heq⟩
          have : q' = q := by omega
          subst this
          obtain ⟨hlt, ⟨r, hr, hreach⟩⟩ := (ih _ _).mp hq'
          refine ⟨by simp; omega, ?_⟩
          rw [List.mem_dedup, List.mem_append] at hr
          rcases hr with hr | hr
          · exact ⟨0, h0, reach_cons_zero_succ.mpr ⟨r, hr, hreach⟩⟩
          · exact ⟨r + 1, (mem_older_iff roots r).mp hr, reach_cons_succ.mpr hreach⟩
        · rintro ⟨hlt, ⟨r, hr, hreach⟩⟩
          refine ⟨q, (ih _ _).mpr ⟨by simp at hlt; omega, ?_⟩, rfl⟩
          cases r with
          | zero =>
            obtain ⟨k, hk, hkreach⟩ := reach_cons_zero_succ.mp hreach
            exact ⟨k, by rw [List.mem_dedup, List.mem_append]; exact .inl hk, hkreach⟩
          | succ r =>
            exact ⟨r, by rw [List.mem_dedup, List.mem_append]; exact .inr ((mem_older_iff roots r).mpr hr),
              reach_cons_succ.mp hreach⟩
    · rw [if_neg h0]
      cases q with
      | zero =>
        simp only [List.mem_map, List.length_cons, Nat.zero_lt_succ, true_and]
        constructor
        · rintro ⟨_, _, hne⟩; omega
        · rintro ⟨r, hr, hreach⟩
          have hle := reach_le hreach
          have : r = 0 := by omega
          subst this
          exact absurd hr h0
      | succ q =>
        simp only [List.mem_map]
        constructor
        · rintro ⟨q', hq', heq⟩
          have : q' = q := by omega
          subst this
          obtain ⟨hlt, ⟨r, hr, hreach⟩⟩ := (ih _ _).mp hq'
          rw [List.mem_dedup, mem_older_iff] at hr
          exact ⟨by simp; omega, ⟨r + 1, hr, reach_cons_succ.mpr hreach⟩⟩
        · rintro ⟨hlt, ⟨r, hr, hreach⟩⟩
          cases r with
          | zero => exact absurd hr h0
          | succ r =>
            refine ⟨q, (ih _ _).mpr ⟨by simp at hlt; omega, ?_⟩, rfl⟩
            exact ⟨r, by rw [List.mem_dedup, mem_older_iff]; exact hr, reach_cons_succ.mp hreach⟩

theorem reachableFrom_lt_length {g : Graph} {roots : List Nat} {q : Nat}
    (hq : q ∈ reachableFrom g roots) : q < g.length :=
  ((mem_reachableFrom_iff g roots q).mp hq).1

theorem reachableFrom_sorted (g : Graph) (roots : List Nat) :
    (reachableFrom g roots).Pairwise (· < ·) := by
  induction g generalizing roots with
  | nil => exact .nil
  | cons n g ih =>
    unfold reachableFrom
    split
    · apply List.Pairwise.cons
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        omega
      · exact (ih _).map (· + 1) (fun _ _ h => Nat.succ_lt_succ h)
    · exact (ih _).map (· + 1) (fun _ _ h => Nat.succ_lt_succ h)

theorem reachableFrom_nodup (g : Graph) (roots : List Nat) :
    (reachableFrom g roots).Nodup :=
  (reachableFrom_sorted g roots).imp (fun h => Nat.ne_of_lt h)

theorem reachableFrom_mono {g : Graph} {r₁ r₂ : List Nat}
    (h : ∀ x ∈ r₁, x ∈ r₂) {q : Nat} :
    q ∈ reachableFrom g r₁ → q ∈ reachableFrom g r₂ := by
  intro hq
  obtain ⟨hlt, ⟨r, hr, hreach⟩⟩ := (mem_reachableFrom_iff g r₁ q).mp hq
  exact (mem_reachableFrom_iff g r₂ q).mpr ⟨hlt, ⟨r, h r hr, hreach⟩⟩

theorem reachableFrom_append_mem (g : Graph) (r₁ r₂ : List Nat) (q : Nat) :
    q ∈ reachableFrom g (r₁ ++ r₂) ↔ q ∈ reachableFrom g r₁ ∨ q ∈ reachableFrom g r₂ := by
  simp only [mem_reachableFrom_iff, ReachFrom, List.mem_append]
  constructor
  · rintro ⟨hlt, ⟨r, hr | hr, hreach⟩⟩
    · exact .inl ⟨hlt, ⟨r, hr, hreach⟩⟩
    · exact .inr ⟨hlt, ⟨r, hr, hreach⟩⟩
  · rintro (⟨hlt, ⟨r, hr, hreach⟩⟩ | ⟨hlt, ⟨r, hr, hreach⟩⟩)
    · exact ⟨hlt, ⟨r, .inl hr, hreach⟩⟩
    · exact ⟨hlt, ⟨r, .inr hr, hreach⟩⟩

theorem reachableFrom_closed {g : Graph} (hv : valid g = true) {roots : List Nat} {p q : Nat}
    (hp : p ∈ reachableFrom g roots) (he : DirectEdge g p q) :
    q ∈ reachableFrom g roots := by
  obtain ⟨_, ⟨r, hr, hreach⟩⟩ := (mem_reachableFrom_iff g roots p).mp hp
  exact (mem_reachableFrom_iff g roots q).mpr
    ⟨directEdge_dst_lt hv he, ⟨r, hr, reach_trans hreach (.step he (.refl q))⟩⟩

/-- Reachable offsets in producer-before-consumer topological order (strictly descending offsets). -/
def topologicalOrder (g : Graph) (roots : List Nat) : List Nat :=
  (reachableFrom g roots).reverse

theorem mem_topologicalOrder_iff (g : Graph) (roots : List Nat) (q : Nat) :
    q ∈ topologicalOrder g roots ↔ q ∈ reachableFrom g roots := by
  simp [topologicalOrder]

theorem topologicalOrder_sorted (g : Graph) (roots : List Nat) :
    (topologicalOrder g roots).Pairwise (· > ·) := by
  unfold topologicalOrder
  rw [List.pairwise_reverse]
  exact (reachableFrom_sorted g roots).imp (fun h => h)

theorem topologicalOrder_nodup (g : Graph) (roots : List Nat) :
    (topologicalOrder g roots).Nodup :=
  (topologicalOrder_sorted g roots).imp (fun h => Nat.ne_of_gt h)

/-- In-bounds offsets not reachable from any root in `roots`. -/
def deadNodes (g : Graph) (roots : List Nat) : List Nat :=
  (List.range g.length).filter (fun p => !(p ∈ reachableFrom g roots))

theorem mem_deadNodes_iff (g : Graph) (roots : List Nat) (p : Nat) :
    p ∈ deadNodes g roots ↔ p < g.length ∧ ¬ ReachFrom g roots p := by
  simp only [deadNodes, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_reachableFrom_iff]
  constructor
  · rintro ⟨hlt, hnot⟩
    exact ⟨hlt, fun hreach => hnot ⟨hlt, hreach⟩⟩
  · rintro ⟨hlt, hnot⟩
    exact ⟨hlt, fun ⟨_, hreach⟩ => hnot hreach⟩

def MultiRoot.reachable (m : MultiRoot) : List Nat := reachableFrom m.graph m.roots
def MultiRoot.topologicalOrder (m : MultiRoot) : List Nat := DAG.topologicalOrder m.graph m.roots
def MultiRoot.deadNodes (m : MultiRoot) : List Nat := DAG.deadNodes m.graph m.roots

theorem prune_getElem?_of_mem_reachable (g : Graph) (roots : List Nat) {p : Nat}
    (hp : p ∈ reachableFrom g roots) :
    (prune g roots)[p]? = g[p]? := by
  induction g generalizing roots p with
  | nil => simp [reachableFrom] at hp
  | cons n g ih =>
    unfold prune
    unfold reachableFrom at hp
    by_cases h0 : 0 ∈ roots
    · rw [if_pos h0] at hp ⊢
      cases p with
      | zero => rfl
      | succ p =>
        simp only [List.mem_cons, Nat.add_one_ne_zero, false_or, List.mem_map] at hp
        obtain ⟨p', hp', heq⟩ := hp
        have : p' = p := by omega
        subst this
        exact ih _ hp'
    · rw [if_neg h0] at hp ⊢
      cases p with
      | zero =>
        simp only [List.mem_map] at hp
        obtain ⟨_, _, hne⟩ := hp
        omega
      | succ p =>
        simp only [List.mem_map] at hp
        obtain ⟨p', hp', heq⟩ := hp
        have : p' = p := by omega
        subst this
        simpa [Node.refs] using ih _ hp'

theorem prune_getElem?_of_not_mem_reachable (g : Graph) (roots : List Nat) {p : Nat}
    (hlt : p < g.length) (hp : p ∉ reachableFrom g roots) :
    (prune g roots)[p]? = some (.values [] []) := by
  induction g generalizing roots p with
  | nil => cases hlt
  | cons n g ih =>
    unfold prune
    unfold reachableFrom at hp
    by_cases h0 : 0 ∈ roots
    · rw [if_pos h0] at hp ⊢
      cases p with
      | zero =>
        exact absurd (by simp) hp
      | succ p =>
        have hp' : p ∉ reachableFrom g (n.refs ++ older roots).dedup := by
          intro hmem
          exact hp (List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨p, hmem, rfl⟩))
        exact ih _ (by simp at hlt; omega) hp'
    · rw [if_neg h0] at hp ⊢
      cases p with
      | zero => rfl
      | succ p =>
        have hp' : p ∉ reachableFrom g (older roots).dedup := by
          intro hmem
          exact hp (List.mem_map.mpr ⟨p, hmem, rfl⟩)
        simpa [Node.refs] using ih _ (by simp at hlt; omega) hp'

/-- Materialize only nodes reachable from `live` (once per shared producer); unreachable slots hold `default`. -/
def tablesReachable (db : DB) : Graph → List Nat → List Table
  | [], _ => []
  | n :: g, live =>
    if 0 ∈ live then
      let cache := tablesReachable db g (n.refs ++ older live).dedup
      n.exec db (read cache) :: cache
    else
      default :: tablesReachable db g (older live).dedup

theorem tablesReachable_correct (db : DB) (g : Graph) (live : List Nat) (i : Nat)
    (hi : i ∈ live) :
    read (tablesReachable db g live) i = read (tables db g) i := by
  induction g generalizing live i with
  | nil => rfl
  | cons n g ih =>
    unfold tablesReachable
    cases i with
    | zero =>
      rw [if_pos hi]
      change n.exec db (read (tablesReachable db g (n.refs ++ older live).dedup)) =
        n.exec db (read (tables db g))
      apply exec_congr
      intro j hj
      apply ih
      simp [hj]
    | succ i =>
      split
      · rw [tables_cons, read_cons, read_cons]
        apply ih
        rw [List.mem_dedup, List.mem_append]
        exact .inr ((mem_older_iff live i).mpr hi)
      · rw [tables_cons, read_cons, read_cons]
        apply ih
        rw [List.mem_dedup]
        exact (mem_older_iff live i).mpr hi

/-- Evaluate ordered roots while materializing each reachable producer once and skipping dead producers. -/
def evalReachable (db : DB) (g : Graph) (roots : List Nat) : List Table :=
  roots.map (read (tablesReachable db g roots))

theorem evalReachable_eq_evalRoots (db : DB) (g : Graph) (roots : List Nat) :
    evalReachable db g roots = evalRoots db g roots := by
  unfold evalReachable evalRoots
  apply List.map_congr_left
  intro r hr
  exact tablesReachable_correct db g roots r hr

def MultiRoot.evalReachable (db : DB) (m : MultiRoot) : List Table :=
  DAG.evalReachable db m.graph m.roots

theorem MultiRoot.evalReachable_eq_eval (db : DB) (m : MultiRoot) :
    m.evalReachable db = m.eval db :=
  evalReachable_eq_evalRoots db m.graph m.roots

private theorem read_tables_congr_on_reachable (db : DB) (g₁ g₂ : Graph) (roots : List Nat)
    (hlen : g₁.length = g₂.length)
    (hnodes : ∀ q ∈ reachableFrom g₁ roots, g₁[q]? = g₂[q]?)
    {p : Nat} (hp : p ∈ roots) :
    read (tables db g₁) p = read (tables db g₂) p := by
  induction g₁ generalizing g₂ roots p with
  | nil =>
    cases g₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons n₁ g₁ ih =>
    cases g₂ with
    | nil => simp at hlen
    | cons n₂ g₂ =>
      have hlen' : g₁.length = g₂.length := by simpa using hlen
      by_cases h0 : 0 ∈ roots
      · have hhead : n₁ = n₂ := by
          have hmem : 0 ∈ reachableFrom (n₁ :: g₁) roots := by
            unfold reachableFrom
            rw [if_pos h0]
            simp
          have heq := hnodes 0 hmem
          simpa using heq
        subst hhead
        have htail : ∀ q ∈ reachableFrom g₁ (n₁.refs ++ older roots).dedup, g₁[q]? = g₂[q]? := by
          intro q hq
          have hmem : q + 1 ∈ reachableFrom (n₁ :: g₁) roots := by
            unfold reachableFrom
            rw [if_pos h0]
            exact List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          simpa using hnodes (q + 1) hmem
        cases p with
        | zero =>
          change n₁.exec db (read (tables db g₁)) = n₁.exec db (read (tables db g₂))
          apply exec_congr
          intro j hj
          exact ih g₂ (n₁.refs ++ older roots).dedup hlen' htail (by simp [hj])
        | succ p =>
          rw [tables_cons, tables_cons, read_cons, read_cons]
          exact ih g₂ (n₁.refs ++ older roots).dedup hlen' htail
            (by rw [List.mem_dedup, List.mem_append]; exact .inr ((mem_older_iff roots p).mpr hp))
      · cases p with
        | zero => exact absurd hp h0
        | succ p =>
          have htail : ∀ q ∈ reachableFrom g₁ (older roots).dedup, g₁[q]? = g₂[q]? := by
            intro q hq
            have hmem : q + 1 ∈ reachableFrom (n₁ :: g₁) roots := by
              unfold reachableFrom
              rw [if_neg h0]
              exact List.mem_map.mpr ⟨q, hq, rfl⟩
            simpa using hnodes (q + 1) hmem
          rw [tables_cons, tables_cons, read_cons, read_cons]
          exact ih g₂ (older roots).dedup hlen' htail
            (by rw [List.mem_dedup]; exact (mem_older_iff roots p).mpr hp)

/-- Unreachable nodes are semantically irrelevant: two graphs of equal length that agree on all
reachable offsets produce identical ordered multi-root outputs for every database. -/
theorem evalRoots_congr_on_reachable (db : DB) (g₁ g₂ : Graph) (roots : List Nat)
    (hlen : g₁.length = g₂.length)
    (hnodes : ∀ q ∈ reachableFrom g₁ roots, g₁[q]? = g₂[q]?) :
    evalRoots db g₁ roots = evalRoots db g₂ roots := by
  apply evalRoots_congr
  intro r hr
  exact read_tables_congr_on_reachable db g₁ g₂ roots hlen hnodes hr

end SummonDB.DAG
