import SummonDB.Search.DP
import Mathlib.Data.List.Perm.Subperm

namespace SummonDB.DP

variable {α : Type}

/-! ### Memo (`unique`) length and permutation laws -/

section Unique

variable [DecidableEq α] [Hashable α]

theorem unique_perm_dedup (xs : List α) : List.Perm (unique xs) xs.dedup :=
  (List.perm_ext_iff_of_nodup (unique_nodup xs) (List.nodup_dedup xs)).mpr fun a => by
    simp [mem_unique, List.mem_dedup]

theorem unique_length_le (xs : List α) : (unique xs).length ≤ xs.length := by
  rw [(unique_perm_dedup xs).length_eq]
  exact xs.dedup_sublist.length_le

theorem unique_perm_of_mem_iff {xs ys : List α} (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    List.Perm (unique xs) (unique ys) :=
  (List.perm_ext_iff_of_nodup (unique_nodup xs) (unique_nodup ys)).mpr fun a => by
    simp [mem_unique, h]

theorem unique_length_eq_of_mem_iff {xs ys : List α} (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    (unique xs).length = (unique ys).length :=
  (unique_perm_of_mem_iff h).length_eq

theorem unique_nonempty {xs : List α} (h : xs ≠ []) : unique xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl h
  | cons a tl =>
    intro hu
    have hm : a ∈ unique (a :: tl) := (mem_unique (a :: tl) a).mpr (by simp)
    rw [hu] at hm
    simp at hm

theorem length_le_unique_of_nodup {xs ys : List α} (hnd : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ (unique ys).length :=
  ((List.subperm_of_subset hnd) fun a ha => (mem_unique ys a).mpr (hsub a ha)).length_le

end Unique

/-! ### Beam trimming laws and exactness when frontier fits -/

section Beam

/-- States discarded by `beam c width xs` (the complement slice of `beam`). -/
def beamDropped (c : α → Nat) (width : Nat) (xs : List α) : List α :=
  ((rankedByCost c xs).drop width).map Prod.snd

theorem beam_length (c : α → Nat) (w : Nat) (xs : List α) :
    (beam c w xs).length = min w xs.length := by
  simp [beam, rankedByCost, List.length_mergeSort]

theorem beamDropped_length (c : α → Nat) (w : Nat) (xs : List α) :
    (beamDropped c w xs).length = xs.length - w := by
  simp [beamDropped, rankedByCost, List.length_mergeSort]

theorem beamDropped_eq_nil_iff (c : α → Nat) (w : Nat) (xs : List α) :
    beamDropped c w xs = [] ↔ xs.length ≤ w := by
  rw [← List.length_eq_zero_iff, beamDropped_length]
  omega

theorem beamDropped_subset (c : α → Nat) (w : Nat) (xs : List α) (y : α)
    (h : y ∈ beamDropped c w xs) : y ∈ xs := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp (List.mem_of_mem_drop ha))
  exact hx

theorem beam_or_dropped (c : α → Nat) (w : Nat) (xs : List α) (y : α) (hy : y ∈ xs) :
    y ∈ beam c w xs ∨ y ∈ beamDropped c w xs := by
  let sorted := (xs.map fun x => (c x, x)).mergeSort (fun a b => a.1 ≤ b.1)
  have hmem : (c y, y) ∈ sorted :=
    List.mem_mergeSort.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
  have hsplit : sorted.take w ++ sorted.drop w = sorted := List.take_append_drop w sorted
  rw [← hsplit, List.mem_append] at hmem
  rcases hmem with htake | hdrop
  · exact .inl (List.mem_map.mpr ⟨(c y, y), htake, rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨(c y, y), hdrop, rfl⟩)

theorem beam_zero (c : α → Nat) (xs : List α) : beam c 0 xs = [] := by
  simp [beam]

theorem beam_perm_of_length_le (c : α → Nat) (w : Nat) (xs : List α) (h : xs.length ≤ w) :
    List.Perm (beam c w xs) xs := by
  unfold beam rankedByCost
  have hlen : ((xs.map fun x => (c x, x)).mergeSort (fun a b => a.1 ≤ b.1)).length ≤ w := by
    simpa [List.length_mergeSort] using h
  rw [List.take_of_length_le hlen]
  have hperm := List.mergeSort_perm (xs.map fun x => (c x, x)) (fun a b => a.1 ≤ b.1)
  have hmap : ((xs.map fun x => (c x, x)).map Prod.snd) = xs := by
    simp [Function.comp_def]
  have h := hperm.map Prod.snd
  rwa [hmap] at h

theorem beam_mem_iff_of_length_le (c : α → Nat) (w : Nat) (xs : List α) (h : xs.length ≤ w)
    (y : α) : y ∈ beam c w xs ↔ y ∈ xs :=
  (beam_perm_of_length_le c w xs h).mem_iff

theorem beam_nodup (c : α → Nat) (w : Nat) {xs : List α} (h : xs.Nodup) :
    (beam c w xs).Nodup := by
  unfold beam rankedByCost
  let ps := xs.map fun x => (c x, x)
  let sorted := ps.mergeSort (fun a b => a.1 ≤ b.1)
  have hps : ps.Nodup := h.map fun _ _ heq => (Prod.mk.inj heq).2
  have hsorted : sorted.Nodup := (List.mergeSort_perm ps (fun a b => a.1 ≤ b.1)).nodup_iff.mpr hps
  have htake : (sorted.take w).Nodup := hsorted.take
  refine List.Nodup.map_on ?_ htake
  intro p hp q hq hpq
  have hp' : p ∈ ps := List.mem_mergeSort.mp (List.mem_of_mem_take hp)
  have hq' : q ∈ ps := List.mem_mergeSort.mp (List.mem_of_mem_take hq)
  obtain ⟨xp, _, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨xq, _, rfl⟩ := List.mem_map.mp hq'
  simp only at hpq
  subst hpq
  rfl

theorem beam_head_min (c : α → Nat) {w : Nat} (hw : 0 < w) {xs : List α} (hne : xs ≠ []) :
    ∃ m ∈ beam c w xs, ∀ y ∈ xs, c m ≤ c y := by
  let le : (Nat × α) → (Nat × α) → Bool := fun a b => decide (a.1 ≤ b.1)
  let ps := xs.map fun x => (c x, x)
  let sorted := ps.mergeSort le
  have hpw : sorted.Pairwise (fun a b => le a b = true) := by
    simpa [sorted] using List.sorted_mergeSort (le := le)
      (fun a b d hab hbd => by simp only [le, decide_eq_true_eq] at hab hbd ⊢; omega)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total a.1 b.1)
      ps
  have hsne : sorted ≠ [] := by
    intro heq
    have : sorted.length = 0 := by simp [heq]
    simp [sorted, ps, List.length_mergeSort, hne] at this
  cases hs : sorted with
  | nil => exact absurd hs hsne
  | cons p rest =>
    rw [hs] at hpw
    have hp_s : p ∈ ps.mergeSort le := by
      change p ∈ sorted
      rw [hs]
      simp
    have hp_ps : p ∈ ps := List.mem_mergeSort.mp hp_s
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp_ps
    refine ⟨m, ?_, ?_⟩
    · unfold beam rankedByCost
      change m ∈ (sorted.take w).map Prod.snd
      rw [hs]
      cases w with
      | zero => omega
      | succ w' => simp
    · intro y hy
      have hy_s : (c y, y) ∈ (c m, m) :: rest := by
        rw [← hs]
        exact List.mem_mergeSort.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      rcases List.mem_cons.mp hy_s with heq | hrest
      · have := (Prod.mk.inj heq).1
        omega
      · have hrel := (List.pairwise_cons.mp hpw).1 (c y, y) hrest
        simpa [le, decide_eq_true_eq] using hrel

end Beam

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

/-- Lower bound accumulated over all discarded or unexplored search branches. -/
inductive BranchBound where
  /-- No branch has been discarded or left unexplored (`+∞`). -/
  | noneDropped
  /-- Every discarded or unexplored branch has certified cost at least `n`. -/
  | atLeast (n : Nat)
  /-- At least one branch was discarded or left unexplored without an admissible lower bound. -/
  | unknown
  deriving DecidableEq, Repr

namespace BranchBound

def meet : BranchBound → BranchBound → BranchBound
  | .noneDropped, b => b
  | a, .noneDropped => a
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .atLeast a, .atLeast b => .atLeast (min a b)

/-- Combine the best incumbent cost with the lower bound on discarded/unexplored branches. -/
def toLowerBound (incumbentCost : Nat) : BranchBound → Option Nat
  | .noneDropped => some incumbentCost
  | .atLeast b => some (min incumbentCost b)
  | .unknown => none

theorem meet_unknown_left (b : BranchBound) : meet .unknown b = .unknown := by
  cases b <;> rfl

theorem meet_unknown_right (a : BranchBound) : meet a .unknown = .unknown := by
  cases a <;> rfl

theorem meet_noneDropped_left (b : BranchBound) : meet .noneDropped b = b := by
  cases b <;> rfl

theorem meet_noneDropped_right (a : BranchBound) : meet a .noneDropped = a := by
  cases a <;> rfl

theorem meet_le_left {a b : BranchBound} {n m : Nat}
    (h : meet a b = .atLeast n) (ha : a = .atLeast m) : n ≤ m := by
  subst ha
  cases b with
  | noneDropped => simp [meet] at h; omega
  | unknown => simp [meet] at h
  | atLeast k => simp [meet] at h; omega

theorem meet_le_right {a b : BranchBound} {n m : Nat}
    (h : meet a b = .atLeast n) (hb : b = .atLeast m) : n ≤ m := by
  subst hb
  cases a with
  | noneDropped => simp [meet] at h; omega
  | unknown => simp [meet] at h
  | atLeast k => simp [meet] at h; omega

theorem meet_eq_noneDropped_iff {a b : BranchBound} :
    meet a b = .noneDropped ↔ a = .noneDropped ∧ b = .noneDropped := by
  cases a <;> cases b <;> simp [meet]

/-- Order on branch bounds: `a` dominates (is tighter or equal to) `b` if any certified lower bound
    from `a` is `≤` any certified lower bound from `b`, and `unknown` is bottom. -/
def Le : BranchBound → BranchBound → Prop
  | .unknown, _ => True
  | _, .noneDropped => True
  | .atLeast a, .atLeast b => a ≤ b
  | .atLeast _, .unknown => False
  | .noneDropped, .atLeast _ => False
  | .noneDropped, .unknown => False

theorem Le.refl (a : BranchBound) : Le a a := by
  cases a <;> simp [Le]

theorem Le.trans {a b d : BranchBound} (h1 : Le a b) (h2 : Le b d) : Le a d := by
  cases a <;> cases b <;> cases d <;> simp [Le] at h1 h2 ⊢
  omega

theorem meet_le_left_rel (a b : BranchBound) : Le (meet a b) a := by
  cases a <;> cases b <;> simp [meet, Le]
  omega

theorem meet_le_right_rel (a b : BranchBound) : Le (meet a b) b := by
  cases a <;> cases b <;> simp [meet, Le]
  omega

theorem meet_mono_left {a₁ a₂ : BranchBound} (h : Le a₁ a₂) (b : BranchBound) :
    Le (meet a₁ b) (meet a₂ b) := by
  cases a₁ <;> cases a₂ <;> cases b <;> simp [meet, Le] at h ⊢ <;> omega

theorem toLowerBound_le_of_le {u lo k : Nat} {b : BranchBound}
    (hlo : b.toLowerBound u = some lo) (hle : Le b (.atLeast k)) : lo ≤ k := by
  cases b with
  | noneDropped => simp [Le] at hle
  | unknown => simp [toLowerBound] at hlo
  | atLeast m =>
    simp only [toLowerBound, Option.some.injEq] at hlo
    simp only [Le] at hle
    omega

theorem toLowerBound_le_incumbent {u lo : Nat} {b : BranchBound}
    (hlo : b.toLowerBound u = some lo) : lo ≤ u := by
  cases b with
  | noneDropped => simp [toLowerBound] at hlo; omega
  | unknown => simp [toLowerBound] at hlo
  | atLeast m => simp [toLowerBound] at hlo; omega

end BranchBound

/-- Certified absolute optimality gap `upper - lower`, or `none` if evidence was lost. -/
def absGap (upper : Nat) : Option Nat → Option Nat
  | none => none
  | some lower => some (upper - lower)

/-- Certified relative optimality gap `(upper - lower) / lower`, with explicit zero-optimum
    and lost-evidence semantics. -/
inductive RelativeGap where
  /-- Certified exact optimality (`upper ≤ lower`, including `0 / 0`). -/
  | exact
  /-- Certified finite relative gap `num / den` with `0 < den`. -/
  | bounded (num den : Nat)
  /-- Certified lower bound is `0` while incumbent cost is positive (`0 < upper`). -/
  | unbounded
  /-- No certified lower bound available because evidence was lost. -/
  | unknown
  deriving DecidableEq, Repr

namespace RelativeGap

def ofBounds (upper : Nat) : Option Nat → RelativeGap
  | none => .unknown
  | some lower =>
    if upper ≤ lower then .exact
    else if lower = 0 then .unbounded
    else .bounded (upper - lower) lower

theorem ofBounds_none (u : Nat) : ofBounds u none = .unknown := rfl

theorem ofBounds_exact {u l : Nat} (h : u ≤ l) : ofBounds u (some l) = .exact := by
  simp [ofBounds, h]

theorem ofBounds_zero_zero : ofBounds 0 (some 0) = .exact := rfl

theorem ofBounds_zero_pos {u : Nat} (hu : 0 < u) : ofBounds u (some 0) = .unbounded := by
  simp [ofBounds, show ¬ u ≤ 0 by omega]

theorem ofBounds_bounded_spec {u l num den : Nat}
    (h : ofBounds u (some l) = .bounded num den) :
    0 < den ∧ num = u - l ∧ den = l ∧ l < u := by
  unfold ofBounds at h
  by_cases h1 : u ≤ l
  · simp [h1] at h
  · by_cases h2 : l = 0
    · subst h2
      simp only [h1, ↓reduceIte] at h
      cases h
    · simp only [h1, h2, ↓reduceIte, RelativeGap.bounded.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, rfl, rfl, by omega⟩

end RelativeGap

end SummonDB.DP
