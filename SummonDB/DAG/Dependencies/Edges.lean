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

end SummonDB.DAG
