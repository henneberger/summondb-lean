import SummonDB.Search.DP
import SummonDB.Search.Pruning.Laws

namespace SummonDB.DP
variable {α : Type}

/-! ### `DP.states` structural laws and bounded = exact when frontier fits -/

section PathLaws

theorem Path.refl (fs : List (α → α)) (x : α) : Path fs x x := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => exact .inl ih

theorem Path.append_left {fs₁ fs₂ : List (α → α)} {x y : α} (h : Path fs₁ x y) :
    Path (fs₁ ++ fs₂) x y := by
  induction fs₁ generalizing x with
  | nil =>
    change y = x at h
    subst y
    exact Path.refl fs₂ x
  | cons f fs ih =>
    rcases h with h | h
    · exact .inl (ih h)
    · exact .inr (ih h)

theorem Path.append_iff (fs₁ fs₂ : List (α → α)) (x y : α) :
    Path (fs₁ ++ fs₂) x y ↔ ∃ z, Path fs₁ x z ∧ Path fs₂ z y := by
  induction fs₁ generalizing x with
  | nil =>
    simp [Path]
  | cons f fs ih =>
    simp only [List.cons_append, Path, ih]
    constructor
    · rintro (⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
      · exact ⟨z, .inl h1, h2⟩
      · exact ⟨z, .inr h1, h2⟩
    · rintro ⟨z, h1 | h1, h2⟩
      · exact .inl ⟨z, h1, h2⟩
      · exact .inr ⟨z, h1, h2⟩

end PathLaws

section States

variable [DecidableEq α] [Hashable α]

theorem states_append (trim : List α → List α) (fs₁ fs₂ : List (α → α)) (xs : List α) :
    states trim (fs₁ ++ fs₂) xs = states trim fs₂ (states trim fs₁ xs) := by
  induction fs₁ generalizing xs with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem states_step (trim : List α → List α) (f : α → α) (xs : List α) :
    states trim [f] xs = trim (states id [f] xs) := rfl

theorem states_id_step_length_le (f : α → α) (xs : List α) :
    (states id [f] xs).length ≤ 2 * xs.length := by
  have h := unique_length_le (xs ++ xs.map f)
  simp only [List.length_append, List.length_map] at h
  change (unique (xs ++ xs.map f)).length ≤ 2 * xs.length
  omega

theorem states_id_length_le (fs : List (α → α)) (xs : List α) :
    (states id fs xs).length ≤ xs.length * 2 ^ fs.length := by
  induction fs generalizing xs with
  | nil => simp [states]
  | cons f fs ih =>
    have hstep : (unique (xs ++ xs.map f)).length ≤ 2 * xs.length :=
      states_id_step_length_le f xs
    calc (states id (f :: fs) xs).length
        ≤ (unique (xs ++ xs.map f)).length * 2 ^ fs.length := ih _
      _ ≤ (2 * xs.length) * 2 ^ fs.length := Nat.mul_le_mul_right _ hstep
      _ = xs.length * 2 ^ (f :: fs).length := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem states_id_nodup (fs : List (α → α)) (xs : List α) (h : xs.Nodup) :
    (states id fs xs).Nodup := by
  induction fs generalizing xs with
  | nil => exact h
  | cons f fs ih => exact ih _ (unique_nodup _)

theorem states_beam_nodup (c : α → Nat) (w : Nat) (fs : List (α → α)) (xs : List α)
    (h : xs.Nodup) : (states (beam c w) fs xs).Nodup := by
  induction fs generalizing xs with
  | nil => exact h
  | cons f fs ih => exact ih _ (beam_nodup c w (unique_nodup _))

theorem states_width_nodup (c : α → Nat) (w : Option Nat) (fs : List (α → α)) (xs : List α)
    (h : xs.Nodup) : (states (w.elim id (beam c)) fs xs).Nodup := by
  cases w with
  | none => exact states_id_nodup fs xs h
  | some n => exact states_beam_nodup c n fs xs h

theorem states_id_mem_iff_of_mem_iff (fs : List (α → α)) {xs ys : List α}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) (y : α) :
    y ∈ states id fs xs ↔ y ∈ states id fs ys := by
  simp only [complete, h]

theorem states_id_perm_of_mem_iff (fs : List (α → α)) {xs ys : List α}
    (hxs : xs.Nodup) (hys : ys.Nodup) (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    List.Perm (states id fs xs) (states id fs ys) :=
  (List.perm_ext_iff_of_nodup (states_id_nodup fs xs hxs) (states_id_nodup fs ys hys)).mpr
    (states_id_mem_iff_of_mem_iff fs h)

/-- Every intermediate deduplicated frontier of exact `DP.states id` fits within width `w`. -/
def ExactFrontierFits (w : Nat) (fs : List (α → α)) (xs : List α) : Prop :=
  ∀ i, i < fs.length → (states id (fs.take (i + 1)) xs).length ≤ w

/-- Every intermediate pre-trim frontier encountered by beam-bounded `DP.states (beam c w)` fits within `w`. -/
def BeamFrontierFits (c : α → Nat) (w : Nat) : List (α → α) → List α → Prop
  | [], _ => True
  | f :: fs, xs =>
    let next := states id [f] xs
    next.length ≤ w ∧ BeamFrontierFits c w fs (beam c w next)

theorem exactFrontierFits_nil (w : Nat) (xs : List α) : ExactFrontierFits w [] xs := by
  intro i hi
  simp at hi

theorem exactFrontierFits_cons (w : Nat) (f : α → α) (fs : List (α → α)) (xs : List α) :
    ExactFrontierFits w (f :: fs) xs ↔
      (states id [f] xs).length ≤ w ∧ ExactFrontierFits w fs (states id [f] xs) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [List.take] using h 0 (by simp)
    · intro i hi
      simpa [List.take, states] using h (i + 1) (by simp; omega)
  · rintro ⟨h0, hrest⟩ i hi
    cases i with
    | zero => simpa [List.take] using h0
    | succ j =>
      simpa [List.take, states] using hrest j (by simp at hi; omega)

private theorem beamFrontierFits_iff_exactFrontierFits_aux (c : α → Nat) (w : Nat)
    (fs : List (α → α)) :
    ∀ xs ys, (∀ a, a ∈ xs ↔ a ∈ ys) →
      (BeamFrontierFits c w fs xs ↔ ExactFrontierFits w fs ys) := by
  induction fs with
  | nil =>
    intro xs ys _
    simp [BeamFrontierFits, exactFrontierFits_nil]
  | cons f fs ih =>
    intro xs ys hmem
    rw [BeamFrontierFits, exactFrontierFits_cons]
    have hstep_mem : ∀ a, a ∈ states id [f] xs ↔ a ∈ states id [f] ys :=
      states_id_mem_iff_of_mem_iff [f] hmem
    have hstep_len : (states id [f] xs).length = (states id [f] ys).length := by
      have hp : List.Perm (states id [f] xs) (states id [f] ys) :=
        (List.perm_ext_iff_of_nodup (unique_nodup _) (unique_nodup _)).mpr hstep_mem
      exact hp.length_eq
    constructor
    · rintro ⟨hle, hrest⟩
      refine ⟨hstep_len ▸ hle, ?_⟩
      have hbeam : ∀ a, a ∈ beam c w (states id [f] xs) ↔ a ∈ states id [f] ys := fun a =>
        (beam_mem_iff_of_length_le c w (states id [f] xs) hle a).trans (hstep_mem a)
      exact (ih _ _ hbeam).mp hrest
    · rintro ⟨hle, hrest⟩
      have hle' : (states id [f] xs).length ≤ w := hstep_len.symm ▸ hle
      refine ⟨hle', ?_⟩
      have hbeam : ∀ a, a ∈ beam c w (states id [f] xs) ↔ a ∈ states id [f] ys := fun a =>
        (beam_mem_iff_of_length_le c w (states id [f] xs) hle' a).trans (hstep_mem a)
      exact (ih _ _ hbeam).mpr hrest

theorem beamFrontierFits_iff_exactFrontierFits (c : α → Nat) (w : Nat)
    (fs : List (α → α)) (xs : List α) :
    BeamFrontierFits c w fs xs ↔ ExactFrontierFits w fs xs :=
  beamFrontierFits_iff_exactFrontierFits_aux c w fs xs xs (fun _ => Iff.rfl)

theorem exactFrontierFits_of_two_pow (fs : List (α → α)) (x : α) (w : Nat)
    (hw : 2 ^ fs.length ≤ w) : ExactFrontierFits w fs [x] := by
  intro i hi
  have h1 : (states id (fs.take (i + 1)) [x]).length ≤ 1 * 2 ^ (fs.take (i + 1)).length :=
    states_id_length_le _ [x]
  have h2 : (fs.take (i + 1)).length ≤ fs.length := by simp; omega
  have h3 : 2 ^ (fs.take (i + 1)).length ≤ 2 ^ fs.length := Nat.pow_le_pow_right (by decide) h2
  omega

private theorem states_beam_mem_iff_aux (c : α → Nat) (w : Nat) (fs : List (α → α)) :
    ∀ xs ys, (∀ a, a ∈ xs ↔ a ∈ ys) → ExactFrontierFits w fs ys →
      ∀ y, y ∈ states (beam c w) fs xs ↔ y ∈ states id fs ys := by
  induction fs with
  | nil =>
    intro xs ys hmem _ y
    simpa [states] using hmem y
  | cons f fs ih =>
    intro xs ys hmem hfit y
    rw [exactFrontierFits_cons] at hfit
    obtain ⟨h0, hrest⟩ := hfit
    have hstep_mem : ∀ a, a ∈ states id [f] xs ↔ a ∈ states id [f] ys :=
      states_id_mem_iff_of_mem_iff [f] hmem
    have hstep_len : (states id [f] xs).length = (states id [f] ys).length :=
      ((List.perm_ext_iff_of_nodup (unique_nodup _) (unique_nodup _)).mpr hstep_mem).length_eq
    have hle : (states id [f] xs).length ≤ w := hstep_len.symm ▸ h0
    have hnext : ∀ a, a ∈ beam c w (states id [f] xs) ↔ a ∈ states id [f] ys := fun a =>
      (beam_mem_iff_of_length_le c w (states id [f] xs) hle a).trans (hstep_mem a)
    exact ih _ _ hnext hrest y

/-- When every intermediate frontier fits in `w`, beam-bounded `DP.states` visits the exact same
    state set as unbounded `DP.states id`. -/
theorem states_beam_mem_iff_of_fits (c : α → Nat) (w : Nat) (fs : List (α → α)) (xs : List α)
    (hfit : ExactFrontierFits w fs xs) (y : α) :
    y ∈ states (beam c w) fs xs ↔ y ∈ states id fs xs :=
  states_beam_mem_iff_aux c w fs xs xs (fun _ => Iff.rfl) hfit y

theorem states_beam_perm_of_fits (c : α → Nat) (w : Nat) (fs : List (α → α)) (xs : List α)
    (hxs : xs.Nodup) (hfit : ExactFrontierFits w fs xs) :
    List.Perm (states (beam c w) fs xs) (states id fs xs) :=
  (List.perm_ext_iff_of_nodup (states_beam_nodup c w fs xs hxs) (states_id_nodup fs xs hxs)).mpr
    (states_beam_mem_iff_of_fits c w fs xs hfit)

theorem states_beam_complete_of_fits (c : α → Nat) (w : Nat) (fs : List (α → α)) (xs : List α)
    (hfit : ExactFrontierFits w fs xs) (y : α) :
    y ∈ states (beam c w) fs xs ↔ ∃ x ∈ xs, Path fs x y :=
  (states_beam_mem_iff_of_fits c w fs xs hfit y).trans (complete fs xs y)

/-- Bounded `DP.solve` achieves global optimality whenever the exact frontier fits in `w`. -/
theorem solve_optimal_of_fits (c : α → Nat) (w : Nat) (fs : List (α → α)) (x y : α)
    (hfit : ExactFrontierFits w fs [x]) (hp : Path fs x y) :
    c (solve c fs x (some w)) ≤ c y :=
  (pick_spec c (states (beam c w) fs [x]) x).2.2 y
    (List.mem_cons_of_mem _ ((states_beam_complete_of_fits c w fs [x] hfit y).mpr ⟨x, by simp, hp⟩))

/-- Bounded `DP.solve` matches exact `DP.solve` cost whenever the frontier fits in `w`. -/
theorem solve_cost_eq_exact_of_fits (c : α → Nat) (w : Nat) (fs : List (α → α)) (x : α)
    (hfit : ExactFrontierFits w fs [x]) :
    c (solve c fs x (some w)) = c (solve c fs x none) :=
  Nat.le_antisymm
    (solve_optimal_of_fits c w fs x _ hfit (solve_mem c fs x none))
    (optimal c fs x _ (solve_mem c fs x (some w)))

/-- When the optimal reachable plan is unique, bounded `DP.solve` returns the exact same plan as
    unbounded `DP.solve` whenever the frontier fits in `w`. -/
theorem solve_eq_exact_of_fits_unique (c : α → Nat) (w : Nat) (fs : List (α → α)) (x : α)
    (hfit : ExactFrontierFits w fs [x])
    (huniq : ∀ y, Path fs x y → c y = c (solve c fs x none) → y = solve c fs x none) :
    solve c fs x (some w) = solve c fs x none :=
  huniq _ (solve_mem c fs x (some w)) (solve_cost_eq_exact_of_fits c w fs x hfit)

theorem solve_cost_eq_exact_of_two_pow (c : α → Nat) (fs : List (α → α)) (x : α) (w : Nat)
    (hw : 2 ^ fs.length ≤ w) :
    c (solve c fs x (some w)) = c (solve c fs x none) :=
  solve_cost_eq_exact_of_fits c w fs x (exactFrontierFits_of_two_pow fs x w hw)

/-! ### Prefix / resumable search and incumbent monotonicity -/

theorem states_beam_zero_eq_nil (c : α → Nat) (f : α → α) (fs : List (α → α)) (xs : List α) :
    states (beam c 0) (f :: fs) xs = [] := by
  induction fs generalizing f xs with
  | nil => simp [states, beam_zero]
  | cons g gs ih =>
    rw [states, beam_zero]
    exact ih g []

theorem solve_zero_width (c : α → Nat) (fs : List (α → α)) (x : α) :
    solve c fs x (some 0) = x := by
  cases fs with
  | nil =>
    simp [solve, states, pick]
  | cons f fs =>
    simp [solve, states_beam_zero_eq_nil, pick]

private theorem states_beam_nonempty (c : α → Nat) {w : Nat} (hw : 0 < w)
    (fs : List (α → α)) {xs : List α} (hne : xs ≠ []) :
    states (beam c w) fs xs ≠ [] := by
  induction fs generalizing xs with
  | nil => exact hne
  | cons f fs ih =>
    apply ih
    intro heq
    have hlen : (beam c w (unique (xs ++ xs.map f))).length = 0 := by simp [heq]
    rw [beam_length] at hlen
    have hu : unique (xs ++ xs.map f) ≠ [] :=
      unique_nonempty (by intro h; simp [hne] at h)
    have hpos : 0 < (unique (xs ++ xs.map f)).length := List.length_pos_of_ne_nil hu
    omega

private theorem pick_step_le_pos (c : α → Nat) (w : Option Nat) (hw : w ≠ some 0)
    (f : α → α) (xs : List α) (x : α) :
    c (pick c (states (w.elim id (beam c)) [f] xs) x).2 ≤ c (pick c xs x).2 := by
  have hmem := (pick_spec c xs x).1
  rcases List.mem_cons.mp hmem with heq | hxs
  · rw [heq]
    exact (pick_spec c _ x).2.2 x (by simp)
  · cases w with
    | none =>
      have hy : (pick c xs x).2 ∈ states id [f] xs := by
        simp [states, mem_unique, hxs]
      exact (pick_spec c _ x).2.2 _ (List.mem_cons_of_mem _ hy)
    | some n =>
      cases n with
      | zero => exact absurd rfl hw
      | succ n =>
        have hne : unique (xs ++ xs.map f) ≠ [] :=
          unique_nonempty (by intro h; simp at h; exact List.ne_nil_of_mem hxs h)
        obtain ⟨m, hm, hmin⟩ := beam_head_min c (Nat.succ_pos n) hne
        have h1 : c (pick c (beam c (n + 1) (unique (xs ++ xs.map f))) x).2 ≤ c m :=
          (pick_spec c _ x).2.2 m (List.mem_cons_of_mem _ hm)
        have h2 : c m ≤ c (pick c xs x).2 :=
          hmin _ ((mem_unique _ _).mpr (List.mem_append_left _ hxs))
        exact Nat.le_trans h1 h2

private theorem pick_states_le_pos (c : α → Nat) (w : Option Nat) (hw : w ≠ some 0)
    (fs : List (α → α)) (xs : List α) (x : α) :
    c (pick c (states (w.elim id (beam c)) fs xs) x).2 ≤ c (pick c xs x).2 := by
  induction fs generalizing xs with
  | nil => exact le_rfl
  | cons f fs ih =>
    exact Nat.le_trans (ih _) (pick_step_le_pos c w hw f xs x)

/-- Extending a pass schedule never worsens the incumbent cost of `DP.solve` for the same width. -/
theorem solve_append_le (c : α → Nat) (fs₁ fs₂ : List (α → α)) (x : α) (w : Option Nat) :
    c (solve c (fs₁ ++ fs₂) x w) ≤ c (solve c fs₁ x w) := by
  by_cases hw : w = some 0
  · subst hw
    simp [solve_zero_width]
  · unfold solve
    rw [states_append]
    exact pick_states_le_pos c w hw fs₂ _ x

/-- Incumbent monotonicity for resumed prefixes of the same search (same width `w`). -/
theorem solve_prefix_mono (c : α → Nat) (fs : List (α → α)) (x : α) (w : Option Nat)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    c (solve c (fs.take k₂) x w) ≤ c (solve c (fs.take k₁) x w) := by
  have hsplit : fs.take k₂ = fs.take k₁ ++ (fs.drop k₁).take (k₂ - k₁) := by
    conv_lhs => rw [show k₂ = k₁ + (k₂ - k₁) by omega, List.take_add]
  rw [hsplit]
  exact solve_append_le c (fs.take k₁) ((fs.drop k₁).take (k₂ - k₁)) x w

/-- Any prefix of `DP.solve` produces a reachable plan in the full schedule `fs`. -/
theorem solve_prefix_mem (c : α → Nat) (fs : List (α → α)) (x : α) (w : Option Nat) (k : Nat) :
    Path fs x (solve c (fs.take k) x w) := by
  have h := Path.append_left (fs₂ := fs.drop k) (solve_mem c (fs.take k) x w)
  simpa [List.take_append_drop] using h

end States

/-! ### Admissible lower bounds, branch bounds, and zero-optimum gap semantics -/

/-- A suffix lower bound `lb` is admissible for `c` when `lb fs s ≤ c y` for every state `y`
    reachable from `s` along the remaining pass suffix `fs`. -/
def AdmissibleBound (c : α → Nat) (lb : List (α → α) → α → Nat) : Prop :=
  ∀ fs s y, Path fs s y → lb fs s ≤ c y

end SummonDB.DP
