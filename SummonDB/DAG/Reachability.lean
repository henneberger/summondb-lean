import SummonDB.DAG.Dependencies.Edges

namespace SummonDB.DAG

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
