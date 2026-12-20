import SummonDB.Search.Exploration.Alternatives
import SummonDB.Search.Memo.Key

namespace SummonDB.DP

variable {α : Type}

/-! ### Reachability algebra for finite-choice schedules -/

section ReachesLaws

theorem Reaches.append_left {fs₁ fs₂ : List (α → List α)} {x y : α} (h : Reaches fs₁ x y) :
    Reaches (fs₁ ++ fs₂) x y := by
  induction fs₁ generalizing x with
  | nil =>
    change y = x at h
    subst y
    exact Reaches.refl fs₂ x
  | cons f fs ih =>
    rcases h with skip | ⟨z, hz, path⟩
    · exact .inl (ih skip)
    · exact .inr ⟨z, hz, ih path⟩

theorem Reaches.append_iff (fs₁ fs₂ : List (α → List α)) (x y : α) :
    Reaches (fs₁ ++ fs₂) x y ↔ ∃ z, Reaches fs₁ x z ∧ Reaches fs₂ z y := by
  induction fs₁ generalizing x with
  | nil => simp [Reaches]
  | cons f fs ih =>
    simp only [List.cons_append, Reaches, ih]
    constructor
    · rintro (⟨z, h1, h2⟩ | ⟨u, hu, ⟨z, h1, h2⟩⟩)
      · exact ⟨z, .inl h1, h2⟩
      · exact ⟨z, .inr ⟨u, hu, h1⟩, h2⟩
    · rintro ⟨z, h1 | ⟨u, hu, h1⟩, h2⟩
      · exact .inl ⟨z, h1, h2⟩
      · exact .inr ⟨u, hu, ⟨z, h1, h2⟩⟩

end ReachesLaws

/-! ### Finite-choice frontier semantics and sufficient beam width -/

section ChoiceStates

variable [DecidableEq α] [Hashable α]

/-- Frontier evolution for finite-choice schedules under trimming function `trim`. -/
def choiceStates (trim : List α → List α) : List (α → List α) → List α → List α
  | [], xs => xs
  | f :: fs, xs => choiceStates trim fs (trim (expandChoices f xs).1)

theorem choiceStates_append (trim : List α → List α) (fs₁ fs₂ : List (α → List α))
    (xs : List α) :
    choiceStates trim (fs₁ ++ fs₂) xs = choiceStates trim fs₂ (choiceStates trim fs₁ xs) := by
  induction fs₁ generalizing xs with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem choiceStates_step (trim : List α → List α) (f : α → List α) (xs : List α) :
    choiceStates trim [f] xs = trim (expandChoices f xs).1 := rfl

theorem choiceStates_id_complete (fs : List (α → List α)) (xs : List α) (y : α) :
    y ∈ choiceStates id fs xs ↔ ∃ x ∈ xs, Reaches fs x y := by
  induction fs generalizing xs with
  | nil => simp [choiceStates, Reaches]
  | cons f fs ih =>
    rw [choiceStates, ih]
    simp only [id, expandChoices_mem, Reaches]
    constructor
    · rintro ⟨z, hz | ⟨x, hx, hzx⟩, h⟩
      · exact ⟨z, hz, .inl h⟩
      · exact ⟨x, hx, .inr ⟨z, hzx, h⟩⟩
    · rintro ⟨x, hx, skip | ⟨z, hzx, h⟩⟩
      · exact ⟨x, .inl hx, skip⟩
      · exact ⟨z, .inr ⟨x, hx, hzx⟩, h⟩

theorem choiceStates_id_nodup (fs : List (α → List α)) (xs : List α) (h : xs.Nodup) :
    (choiceStates id fs xs).Nodup := by
  induction fs generalizing xs with
  | nil => exact h
  | cons f fs ih => exact ih _ (unique_nodup _)

theorem choiceStates_beam_nodup (c : α → Nat) (w : Nat) (fs : List (α → List α))
    (xs : List α) (h : xs.Nodup) : (choiceStates (beam c w) fs xs).Nodup := by
  induction fs generalizing xs with
  | nil => exact h
  | cons f fs ih => exact ih _ (beam_nodup c w (unique_nodup _))

theorem choiceStates_width_nodup (c : α → Nat) (w : Option Nat) (fs : List (α → List α))
    (xs : List α) (h : xs.Nodup) : (choiceStates (w.elim id (beam c)) fs xs).Nodup := by
  cases w with
  | none => exact choiceStates_id_nodup fs xs h
  | some n => exact choiceStates_beam_nodup c n fs xs h

theorem choiceStates_id_mem_iff_of_mem_iff (fs : List (α → List α)) {xs ys : List α}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) (y : α) :
    y ∈ choiceStates id fs xs ↔ y ∈ choiceStates id fs ys := by
  simp only [choiceStates_id_complete, h]

theorem choiceStates_id_perm_of_mem_iff (fs : List (α → List α)) {xs ys : List α}
    (hxs : xs.Nodup) (hys : ys.Nodup) (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    List.Perm (choiceStates id fs xs) (choiceStates id fs ys) :=
  (List.perm_ext_iff_of_nodup (choiceStates_id_nodup fs xs hxs)
    (choiceStates_id_nodup fs ys hys)).mpr (choiceStates_id_mem_iff_of_mem_iff fs h)

omit [DecidableEq α] [Hashable α] in
private theorem length_flatMap_le {β : Type} (f : α → List β) (B : Nat)
    (hf : ∀ a, (f a).length ≤ B) (xs : List α) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hf x
    omega

theorem choiceStates_id_step_length_le_of_branching (f : α → List α) (B : Nat)
    (hf : ∀ a, (f a).length ≤ B) (xs : List α) :
    (choiceStates id [f] xs).length ≤ xs.length * (1 + B) := by
  have h1 : (expandChoices f xs).1.length ≤ (xs ++ xs.flatMap f).length :=
    unique_length_le _
  have h2 : (xs.flatMap f).length ≤ xs.length * B := length_flatMap_le f B hf xs
  rw [List.length_append] at h1
  change (expandChoices f xs).1.length ≤ xs.length * (1 + B)
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem choiceStates_id_length_le_of_branching (fs : List (α → List α)) (B : Nat)
    (hfs : ∀ f ∈ fs, ∀ a, (f a).length ≤ B) (xs : List α) :
    (choiceStates id fs xs).length ≤ xs.length * (1 + B) ^ fs.length := by
  induction fs generalizing xs with
  | nil => simp [choiceStates]
  | cons f fs ih =>
    have hstep := choiceStates_id_step_length_le_of_branching f B
      (hfs f List.mem_cons_self) xs
    have htail := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) (expandChoices f xs).1
    calc (choiceStates id (f :: fs) xs).length
        ≤ (expandChoices f xs).1.length * (1 + B) ^ fs.length := htail
      _ ≤ (xs.length * (1 + B)) * (1 + B) ^ fs.length := Nat.mul_le_mul_right _ hstep
      _ = xs.length * (1 + B) ^ (f :: fs).length := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Every intermediate deduplicated frontier of exact `choiceStates id` fits within width `w`. -/
def ExactChoicesFits (w : Nat) (fs : List (α → List α)) (xs : List α) : Prop :=
  ∀ i, i < fs.length → (choiceStates id (fs.take (i + 1)) xs).length ≤ w

/-- Every intermediate pre-trim frontier encountered by beam-bounded `choiceStates` fits within `w`. -/
def BeamChoicesFits (c : α → Nat) (w : Nat) : List (α → List α) → List α → Prop
  | [], _ => True
  | f :: fs, xs =>
    let next := (expandChoices f xs).1
    next.length ≤ w ∧ BeamChoicesFits c w fs (beam c w next)

theorem exactChoicesFits_nil (w : Nat) (xs : List α) : ExactChoicesFits w [] xs := by
  intro i hi; simp at hi

theorem exactChoicesFits_cons (w : Nat) (f : α → List α) (fs : List (α → List α)) (xs : List α) :
    ExactChoicesFits w (f :: fs) xs ↔
      (expandChoices f xs).1.length ≤ w ∧ ExactChoicesFits w fs (expandChoices f xs).1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [List.take, choiceStates] using h 0 (by simp)
    · intro i hi
      simpa [List.take, choiceStates] using h (i + 1) (by simp; omega)
  · rintro ⟨h0, hrest⟩ i hi
    cases i with
    | zero => simpa [List.take, choiceStates] using h0
    | succ j => simpa [List.take, choiceStates] using hrest j (by simp at hi; omega)

private theorem beam_choice_step_mem_iff (c : α → Nat) (w : Nat) (f : α → List α)
    {xs ys : List α} (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    (expandChoices f xs).1.length = (expandChoices f ys).1.length ∧
      ((expandChoices f xs).1.length ≤ w →
        ∀ a, a ∈ beam c w (expandChoices f xs).1 ↔ a ∈ (expandChoices f ys).1) := by
  have hstep_mem : ∀ a, a ∈ (expandChoices f xs).1 ↔ a ∈ (expandChoices f ys).1 := fun a => by
    simp only [expandChoices_mem, hmem]
  have hstep_len : (expandChoices f xs).1.length = (expandChoices f ys).1.length :=
    ((List.perm_ext_iff_of_nodup (unique_nodup _) (unique_nodup _)).mpr hstep_mem).length_eq
  exact ⟨hstep_len, fun hle a =>
    (beam_mem_iff_of_length_le c w (expandChoices f xs).1 hle a).trans (hstep_mem a)⟩

private theorem beamChoicesFits_iff_exactChoicesFits_aux (c : α → Nat) (w : Nat)
    (fs : List (α → List α)) :
    ∀ xs ys, (∀ a, a ∈ xs ↔ a ∈ ys) →
      (BeamChoicesFits c w fs xs ↔ ExactChoicesFits w fs ys) := by
  induction fs with
  | nil =>
    intro xs ys _
    simp [BeamChoicesFits, exactChoicesFits_nil]
  | cons f fs ih =>
    intro xs ys hmem
    rw [BeamChoicesFits, exactChoicesFits_cons]
    obtain ⟨hlen, hbeam⟩ := beam_choice_step_mem_iff c w f hmem
    constructor
    · rintro ⟨hle, hrest⟩
      exact ⟨hlen ▸ hle, (ih _ _ (hbeam hle)).mp hrest⟩
    · rintro ⟨hle, hrest⟩
      have hle' : (expandChoices f xs).1.length ≤ w := hlen.symm ▸ hle
      exact ⟨hle', (ih _ _ (hbeam hle')).mpr hrest⟩

theorem beamChoicesFits_iff_exactChoicesFits (c : α → Nat) (w : Nat)
    (fs : List (α → List α)) (xs : List α) :
    BeamChoicesFits c w fs xs ↔ ExactChoicesFits w fs xs :=
  beamChoicesFits_iff_exactChoicesFits_aux c w fs xs xs (fun _ => Iff.rfl)

theorem exactChoicesFits_of_branching (fs : List (α → List α)) (B : Nat)
    (hfs : ∀ f ∈ fs, ∀ a, (f a).length ≤ B) (x : α) (w : Nat)
    (hw : (1 + B) ^ fs.length ≤ w) : ExactChoicesFits w fs [x] := by
  intro i hi
  have hsub : ∀ f ∈ fs.take (i + 1), ∀ a, (f a).length ≤ B :=
    fun f hf => hfs f (List.mem_of_mem_take hf)
  have h1 := choiceStates_id_length_le_of_branching (fs.take (i + 1)) B hsub [x]
  have h2 : (fs.take (i + 1)).length ≤ fs.length := by simp; omega
  have h3 : (1 + B) ^ (fs.take (i + 1)).length ≤ (1 + B) ^ fs.length :=
    Nat.pow_le_pow_right (by omega) h2
  simp only [List.length_singleton, Nat.one_mul] at h1
  omega

private theorem choiceStates_beam_mem_iff_aux (c : α → Nat) (w : Nat) (fs : List (α → List α)) :
    ∀ xs ys, (∀ a, a ∈ xs ↔ a ∈ ys) → ExactChoicesFits w fs ys →
      ∀ y, y ∈ choiceStates (beam c w) fs xs ↔ y ∈ choiceStates id fs ys := by
  induction fs with
  | nil =>
    intro xs ys hmem _ y
    simpa [choiceStates] using hmem y
  | cons f fs ih =>
    intro xs ys hmem hfit y
    rw [exactChoicesFits_cons] at hfit
    obtain ⟨h0, hrest⟩ := hfit
    obtain ⟨hlen, hbeam⟩ := beam_choice_step_mem_iff c w f hmem
    exact ih _ _ (hbeam (hlen.symm ▸ h0)) hrest y

/-- When every intermediate frontier fits in `w`, beam-bounded finite-choice exploration visits
    the exact same state set as unbounded exploration. -/
theorem choiceStates_beam_mem_iff_of_fits (c : α → Nat) (w : Nat) (fs : List (α → List α))
    (xs : List α) (hfit : ExactChoicesFits w fs xs) (y : α) :
    y ∈ choiceStates (beam c w) fs xs ↔ y ∈ choiceStates id fs xs :=
  choiceStates_beam_mem_iff_aux c w fs xs xs (fun _ => Iff.rfl) hfit y

theorem choiceStates_beam_perm_of_fits (c : α → Nat) (w : Nat) (fs : List (α → List α))
    (xs : List α) (hxs : xs.Nodup) (hfit : ExactChoicesFits w fs xs) :
    List.Perm (choiceStates (beam c w) fs xs) (choiceStates id fs xs) :=
  (List.perm_ext_iff_of_nodup (choiceStates_beam_nodup c w fs xs hxs)
    (choiceStates_id_nodup fs xs hxs)).mpr (choiceStates_beam_mem_iff_of_fits c w fs xs hfit)

theorem choiceStates_beam_zero_eq_nil (c : α → Nat) (f : α → List α)
    (fs : List (α → List α)) (xs : List α) :
    choiceStates (beam c 0) (f :: fs) xs = [] := by
  induction fs generalizing f xs with
  | nil => simp [choiceStates, beam_zero]
  | cons g gs ih =>
    rw [choiceStates, beam_zero]
    exact ih g []

end ChoiceStates

/-! ### Resumable budget, admissible bounds, and pruning for finite-choice search -/

section ResumableBudget

/-- Suffix lower bound for finite-choice schedules. -/
abbrev ChoiceBound (α : Type) := List (α → List α) → α → Nat

/-- A suffix lower bound `lb` is admissible for `c` when `lb fs s ≤ c y` for every `y`
    reachable from `s` along the remaining finite-choice suffix `fs`. -/
def AdmissibleChoiceBound (c : α → Nat) (lb : ChoiceBound α) : Prop :=
  ∀ fs s y, Reaches fs s y → lb fs s ≤ c y

/-- Admissible branch-and-bound pruning: split a frontier into states whose lower bound
    still allows improving on `inc` (`lb fs s < inc`) and provably dominated states (`inc ≤ lb fs s`). -/
def admissiblePrune (lb : ChoiceBound α) (inc : Nat) (fs : List (α → List α))
    (xs : List α) : List α × List α :=
  xs.partition fun s => decide (lb fs s < inc)

theorem admissiblePrune_mem_iff (lb : ChoiceBound α) (inc : Nat) (fs : List (α → List α))
    (xs : List α) (s : α) :
    (s ∈ (admissiblePrune lb inc fs xs).1 ↔ s ∈ xs ∧ lb fs s < inc) ∧
    (s ∈ (admissiblePrune lb inc fs xs).2 ↔ s ∈ xs ∧ inc ≤ lb fs s) := by
  unfold admissiblePrune
  simp only [List.partition_eq_filter_filter, List.mem_filter, Function.comp_apply,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, and_self]

/-- Every state reachable from a pruned branch has cost at least `inc`. -/
theorem admissiblePrune_sound (c : α → Nat) (lb : ChoiceBound α)
    (hadm : AdmissibleChoiceBound c lb) (inc : Nat) (fs : List (α → List α))
    (xs : List α) {s y : α} (hs : s ∈ (admissiblePrune lb inc fs xs).2) (hp : Reaches fs s y) :
    inc ≤ c y := by
  have hle : inc ≤ lb fs s := ((admissiblePrune_mem_iff lb inc fs xs s).2.mp hs).2
  exact Nat.le_trans hle (hadm fs s y hp)

variable [DecidableEq α] [Hashable α]

/-- Initialize a resumable checkpoint for finite-choice search. -/
def startChoose (fs : List (α → List α)) (x : α)
    (lb : Option (ChoiceBound α) := none) : KernelState α (α → List α) :=
  KernelState.init lb fs [x]

/-- Resume a finite-choice checkpoint for up to `budget` additional stages. -/
def resumeChoose (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α) := none) (budget : Nat)
    (st : KernelState α (α → List α)) : KernelState α (α → List α) :=
  resumeKernel expandChoices c width lb budget st

/-- Run up to `maxSteps` stages of finite-choice search with optional beam width and lower bound. -/
def choosePrefix (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (maxSteps : Nat := fs.length)
    (lb : Option (ChoiceBound α) := none) : RunResult α :=
  (resumeChoose c width lb maxSteps (startChoose fs x lb)).finish c x width

/-- Resuming a checkpoint by `k₂` stages after `k₁` stages equals an uninterrupted `(k₁ + k₂)`-stage run. -/
theorem resumeChoose_add (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k₁ k₂ : Nat) (st : KernelState α (α → List α)) :
    resumeChoose c width lb (k₁ + k₂) st =
      resumeChoose c width lb k₂ (resumeChoose c width lb k₁ st) :=
  resumeKernel_add expandChoices c width lb k₁ k₂ st

/-- Finishing a resumed search equals finishing an uninterrupted search of the combined budget. -/
theorem choosePrefix_resume_eq (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (lb : Option (ChoiceBound α)) (k₁ k₂ : Nat) :
    (resumeChoose c width lb k₂ (resumeChoose c width lb k₁ (startChoose fs x lb))).finish c x width =
      choosePrefix c fs x width (k₁ + k₂) lb := by
  unfold choosePrefix
  rw [← resumeChoose_add]

theorem traceChoices_frontier (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α) :
    (traceKernel expandChoices c width lb k fs xs).1 =
      choiceStates (width.elim id (beam c)) (fs.take k) xs := by
  induction k generalizing fs xs with
  | zero => cases fs <;> rfl
  | succ k ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simpa [traceKernel, partitionBeam, choiceStates, List.take] using
        ih fs (width.elim id (beam c) (expandChoices f xs).1)

theorem traceChoices_steps_length (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α) :
    (traceKernel expandChoices c width lb k fs xs).2.1.length = min k fs.length := by
  induction k generalizing fs xs with
  | zero => cases fs <;> simp [traceKernel, partitionBeam]
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, partitionBeam]
    | cons f fs =>
      simp only [traceKernel, partitionBeam, List.length_cons, ih]
      omega

theorem traceChoices_remaining (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α) :
    (traceKernel expandChoices c width lb k fs xs).2.2.2 = fs.length - k := by
  induction k generalizing fs xs with
  | zero => cases fs <;> simp [traceKernel, partitionBeam]
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, partitionBeam]
    | cons f fs =>
      simp only [traceKernel, partitionBeam, ih, List.length_cons]
      omega

theorem choosePrefix_frontier (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x width k lb).frontier =
      choiceStates (width.elim id (beam c)) (fs.take k) [x] := by
  unfold choosePrefix KernelState.finish resumeChoose startChoose
  rw [(resumeKernel_eq_traceKernel expandChoices c width lb k fs [x]).1]
  exact traceChoices_frontier c width lb k fs [x]

theorem choose_frontier (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) :
    (choose c fs x width).frontier = choiceStates (width.elim id (beam c)) fs [x] := by
  unfold choose finish
  simpa [List.take_length] using traceChoices_frontier c width none fs.length fs [x]

theorem choosePrefix_frontier_nodup (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x width k lb).frontier.Nodup := by
  rw [choosePrefix_frontier]
  exact choiceStates_width_nodup c width (fs.take k) [x] (List.nodup_singleton x)

theorem choose_frontier_nodup (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) : (choose c fs x width).frontier.Nodup := by
  rw [choose_frontier]
  exact choiceStates_width_nodup c width fs [x] (List.nodup_singleton x)

/-- Running `choosePrefix` for the full schedule without a lower bound is identical to `choose`. -/
theorem choosePrefix_full_eq_choose (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) :
    (choosePrefix c fs x width fs.length none).plan = (choose c fs x width).plan ∧
    (choosePrefix c fs x width fs.length none).cost = (choose c fs x width).cost ∧
    (choosePrefix c fs x width fs.length none).frontier = (choose c fs x width).frontier ∧
    (choosePrefix c fs x width fs.length none).certificate.complete =
      (choose c fs x width).certificate.complete ∧
    (choosePrefix c fs x width fs.length none).certificate.lowerBound =
      (choose c fs x width).certificate.lowerBound ∧
    (choosePrefix c fs x width fs.length none).certificate.maxPreTrimFrontier =
      (choose c fs x width).certificate.maxPreTrimFrontier := by
  have heq := resumeKernel_eq_traceKernel expandChoices c width none fs.length fs [x]
  obtain ⟨hf, hs, hb, hr⟩ := heq
  unfold choosePrefix choose KernelState.finish finish Certificate.ofTrace resumeChoose startChoose
  simp only [hf, hs, hb, hr, and_self]

theorem choosePrefix_cost (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x width k lb).cost = c (choosePrefix c fs x width k lb).plan :=
  (pick_spec c _ x).2.1

theorem choosePrefix_le_input (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x width k lb).cost ≤ c x := by
  rw [choosePrefix_cost]
  exact (pick_spec c _ x).2.2 x List.mem_cons_self

private theorem choiceStates_subset (trim : List α → List α)
    (ht : ∀ xs y, y ∈ trim xs → y ∈ xs) (fs : List (α → List α)) (xs : List α)
    (y : α) (hy : y ∈ choiceStates trim fs xs) : y ∈ choiceStates id fs xs := by
  induction fs generalizing xs with
  | nil => exact hy
  | cons f fs ih =>
    rw [choiceStates] at hy ⊢
    obtain ⟨z, hz, h⟩ := (choiceStates_id_complete _ _ _).mp (ih _ hy)
    exact (choiceStates_id_complete _ _ _).mpr ⟨z, ht _ _ hz, h⟩

/-- Feasible incumbent: every prefix run returns a state reachable along `fs`. -/
theorem choosePrefix_mem (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    Reaches fs x (choosePrefix c fs x width k lb).plan := by
  have hmem := (pick_spec c (choosePrefix c fs x width k lb).frontier x).1
  rcases List.mem_cons.mp hmem with heq | hfront
  · change (pick c (choosePrefix c fs x width k lb).frontier x).2 = _ at heq
    change Reaches fs x (pick c (choosePrefix c fs x width k lb).frontier x).2
    rw [heq]
    exact Reaches.refl fs x
  · rw [choosePrefix_frontier] at hfront
    have ht : ∀ xs y, y ∈ width.elim id (beam c) xs → y ∈ xs := by
      cases width with
      | none => exact fun _ _ h => h
      | some w => exact beam_subset c w
    have hsub := choiceStates_subset _ ht (fs.take k) [x] _ hfront
    obtain ⟨a, ha, hpath⟩ := (choiceStates_id_complete (fs.take k) [x] _).mp hsub
    cases List.mem_singleton.mp ha
    have hfull := Reaches.append_left (fs₂ := fs.drop k) hpath
    rw [List.take_append_drop] at hfull
    have hf := choosePrefix_frontier c fs x width k lb
    change (resumeChoose c width lb k (startChoose fs x lb)).frontier = _ at hf
    change Reaches fs x (pick c (resumeChoose c width lb k (startChoose fs x lb)).frontier x).2
    rwa [hf]

theorem choosePrefix_zero_width (c : α → Nat) (fs : List (α → List α)) (x : α)
    (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x (some 0) k lb).plan = x ∧
      (choosePrefix c fs x (some 0) k lb).cost = c x := by
  have hfront : (choosePrefix c fs x (some 0) k lb).frontier = [] ∨
      (choosePrefix c fs x (some 0) k lb).frontier = [x] := by
    rw [choosePrefix_frontier]
    cases htake : fs.take k with
    | nil => exact .inr rfl
    | cons f rest => exact .inl (choiceStates_beam_zero_eq_nil c f rest [x])
  unfold choosePrefix KernelState.finish at hfront ⊢
  dsimp only at hfront ⊢
  rcases hfront with hnil | hsing
  · rw [hnil]; simp [pick]
  · rw [hsing]; simp [pick]

theorem choose_zero_width (c : α → Nat) (fs : List (α → List α)) (x : α) :
    (choose c fs x (some 0)).plan = x ∧ (choose c fs x (some 0)).cost = c x := by
  have h := choosePrefix_full_eq_choose c fs x (some 0)
  rw [← h.1, ← h.2.1]
  exact choosePrefix_zero_width c fs x fs.length none

private theorem pick_choice_step_le_pos (c : α → Nat) (w : Option Nat) (hw : w ≠ some 0)
    (f : α → List α) (xs : List α) (x : α) :
    c (pick c (choiceStates (w.elim id (beam c)) [f] xs) x).2 ≤ c (pick c xs x).2 := by
  have hmem := (pick_spec c xs x).1
  rcases List.mem_cons.mp hmem with heq | hxs
  · rw [heq]
    exact (pick_spec c _ x).2.2 x List.mem_cons_self
  · cases w with
    | none =>
      have hy : (pick c xs x).2 ∈ choiceStates id [f] xs := by
        simp [choiceStates, expandChoices_mem, hxs]
      exact (pick_spec c _ x).2.2 _ (List.mem_cons_of_mem _ hy)
    | some n =>
      cases n with
      | zero => exact absurd rfl hw
      | succ n =>
        have hne : (expandChoices f xs).1 ≠ [] :=
          unique_nonempty (by intro h; simp at h; exact List.ne_nil_of_mem hxs h.1)
        obtain ⟨m, hm, hmin⟩ := beam_head_min c (Nat.succ_pos n) hne
        have h1 : c (pick c (beam c (n + 1) (expandChoices f xs).1) x).2 ≤ c m :=
          (pick_spec c _ x).2.2 m (List.mem_cons_of_mem _ hm)
        have h2 : c m ≤ c (pick c xs x).2 :=
          hmin _ ((expandChoices_mem f xs _).mpr (.inl hxs))
        exact Nat.le_trans h1 h2

private theorem pick_choiceStates_le_pos (c : α → Nat) (w : Option Nat) (hw : w ≠ some 0)
    (fs : List (α → List α)) (xs : List α) (x : α) :
    c (pick c (choiceStates (w.elim id (beam c)) fs xs) x).2 ≤ c (pick c xs x).2 := by
  induction fs generalizing xs with
  | nil => exact le_rfl
  | cons f fs ih =>
    exact Nat.le_trans (ih _) (pick_choice_step_le_pos c w hw f xs x)

/-- Monotone incumbent cost across resumed budgets of the same width. -/
theorem choosePrefix_mono (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (lb : Option (ChoiceBound α)) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    (choosePrefix c fs x width k₂ lb).cost ≤ (choosePrefix c fs x width k₁ lb).cost := by
  by_cases hw : width = some 0
  · subst hw
    rw [(choosePrefix_zero_width c fs x k₂ lb).2, (choosePrefix_zero_width c fs x k₁ lb).2]
  · rw [choosePrefix_cost, choosePrefix_cost]
    have h1 : (choosePrefix c fs x width k₁ lb).plan =
        (pick c (choiceStates (width.elim id (beam c)) (fs.take k₁) [x]) x).2 := by
      have hf := choosePrefix_frontier c fs x width k₁ lb
      unfold choosePrefix KernelState.finish at hf ⊢
      dsimp only at hf ⊢
      rw [hf]
    have h2 : (choosePrefix c fs x width k₂ lb).plan =
        (pick c (choiceStates (width.elim id (beam c)) (fs.take k₂) [x]) x).2 := by
      have hf := choosePrefix_frontier c fs x width k₂ lb
      unfold choosePrefix KernelState.finish at hf ⊢
      dsimp only at hf ⊢
      rw [hf]
    rw [h1, h2]
    have hsplit : fs.take k₂ = fs.take k₁ ++ (fs.drop k₁).take (k₂ - k₁) := by
      conv_lhs => rw [show k₂ = k₁ + (k₂ - k₁) by omega, List.take_add]
    rw [hsplit, choiceStates_append]
    exact pick_choiceStates_le_pos c width hw ((fs.drop k₁).take (k₂ - k₁)) _ x

/-! ### Completeness, sufficient beam width, and complete-cost agreement -/

private theorem foldl_max_le_iff_choice (f : StepMetrics → Nat) (xs : List StepMetrics)
    (init w : Nat) :
    xs.foldl (fun acc m => max acc (f m)) init ≤ w ↔ init ≤ w ∧ ∀ m ∈ xs, f m ≤ w := by
  induction xs generalizing init with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons, forall_eq_or_imp]
    tauto

theorem traceChoices_step_spec (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α)
    (i : Nat) (hi : i < (traceKernel expandChoices c width lb k fs xs).2.1.length) :
    let m := (traceKernel expandChoices c width lb k fs xs).2.1[i]
    let enter := choiceStates (width.elim id (beam c)) (fs.take i) xs
    let f := fs[i]'(by rw [traceChoices_steps_length] at hi; omega)
    let deduped := (expandChoices f enter).1
    let kept := choiceStates (width.elim id (beam c)) (fs.take (i + 1)) xs
    m.inputStates = enter.length ∧
    m.dedupedStates = deduped.length ∧
    m.keptStates = kept.length ∧
    m.droppedStates = deduped.length - kept.length ∧
    m.scoreCalls = width.elim 0 (fun _ => deduped.length) ∧
    (m.exact = true ↔ m.droppedStates = 0) ∧
    (∀ w, width = some w → (m.exact = true ↔ deduped.length ≤ w)) := by
  induction k generalizing fs xs i with
  | zero => cases fs <;> simp [traceKernel, partitionBeam] at hi
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, partitionBeam] at hi
    | cons f fs =>
      cases i with
      | zero =>
        simp only [traceKernel, partitionBeam, List.getElem_cons_zero, List.take_zero,
          List.take_succ_cons, choiceStates]
        refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
        · cases width with
          | none => simp
          | some w =>
            simp only [Option.elim_some, List.isEmpty_iff, beamDropped_eq_nil_iff, beam_length]
            omega
        · intro w hw
          subst hw
          simp only [Option.elim_some, List.isEmpty_iff, beamDropped_eq_nil_iff]
      | succ j =>
        have hj : j < (traceKernel expandChoices c width lb k fs
            ((width.elim id (beam c)) (expandChoices f xs).1)).2.1.length := by
          simpa [traceKernel, partitionBeam] using hi
        simpa [traceKernel, partitionBeam, choiceStates, List.take_succ_cons] using
          ih fs ((width.elim id (beam c)) (expandChoices f xs).1) j hj

private theorem traceChoices_steps_exact_iff_beamFits (c : α → Nat) (w : Nat)
    (lb : Option (ChoiceBound α)) (fs : List (α → List α)) (xs : List α) :
    (traceKernel expandChoices c (some w) lb fs.length fs xs).2.1.all StepMetrics.exact = true ↔
      BeamChoicesFits c w fs xs := by
  induction fs generalizing xs with
  | nil => simp [traceKernel, partitionBeam, BeamChoicesFits]
  | cons f fs ih =>
    simp only [List.length_cons, traceKernel, partitionBeam, List.all_cons, Bool.and_eq_true,
      Option.elim_some, List.isEmpty_iff, beamDropped_eq_nil_iff, BeamChoicesFits]
    exact and_congr_right fun _ => ih (beam c w (expandChoices f xs).1)

private theorem traceChoices_steps_exact_none (c : α → Nat) (lb : Option (ChoiceBound α))
    (k : Nat) (fs : List (α → List α)) (xs : List α) :
    (traceKernel expandChoices c none lb k fs xs).2.1.all StepMetrics.exact = true := by
  induction k generalizing fs xs with
  | zero => cases fs <;> simp [traceKernel, partitionBeam]
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel, partitionBeam]
    | cons f fs => simpa [traceKernel, partitionBeam] using ih fs (expandChoices f xs).1

private theorem traceChoices_eq_of_le (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (fs : List (α → List α)) (k : Nat) (xs : List α)
    (hk : fs.length ≤ k) :
    traceKernel expandChoices c width lb k fs xs =
      traceKernel expandChoices c width lb fs.length fs xs := by
  induction fs generalizing k xs with
  | nil => simp [traceKernel, partitionBeam]
  | cons f fs ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk ⊢
      simp only [traceKernel, partitionBeam, ih k' _ (by omega)]

theorem choosePrefix_complete_iff (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x width k lb).certificate.complete = true ↔
      fs.length ≤ k ∧ width.elim True (fun w => ExactChoicesFits w fs [x]) := by
  have heq := resumeKernel_eq_traceKernel expandChoices c width lb k fs [x]
  unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose
  simp only [heq.2.1, heq.2.2.2, Bool.and_eq_true, decide_eq_true_eq, traceChoices_remaining,
    Nat.sub_eq_zero_iff_le]
  constructor
  · rintro ⟨hk, hex⟩
    refine ⟨hk, ?_⟩
    cases width with
    | none => trivial
    | some w =>
      rw [traceChoices_eq_of_le c (some w) lb fs k [x] hk] at hex
      exact (beamChoicesFits_iff_exactChoicesFits c w fs [x]).mp
        ((traceChoices_steps_exact_iff_beamFits c w lb fs [x]).mp hex)
  · rintro ⟨hk, hfit⟩
    refine ⟨hk, ?_⟩
    cases width with
    | none => exact traceChoices_steps_exact_none c lb k fs [x]
    | some w =>
      rw [traceChoices_eq_of_le c (some w) lb fs k [x] hk]
      exact (traceChoices_steps_exact_iff_beamFits c w lb fs [x]).mpr
        ((beamChoicesFits_iff_exactChoicesFits c w fs [x]).mpr hfit)

/-- Bounded `DP.choose` certifies completeness iff every exact intermediate frontier fits in `w`. -/
theorem choose_complete_iff_fits (c : α → Nat) (fs : List (α → List α)) (x : α) (w : Nat) :
    (choose c fs x (some w)).certificate.complete = true ↔ ExactChoicesFits w fs [x] := by
  rw [← (choosePrefix_full_eq_choose c fs x (some w)).2.2.2.1]
  simpa using choosePrefix_complete_iff c fs x (some w) fs.length none

theorem choose_complete_iff_maxPreTrimFrontier_le (c : α → Nat) (fs : List (α → List α))
    (x : α) (w : Nat) :
    (choose c fs x (some w)).certificate.complete = true ↔
      (choose c fs x (some w)).certificate.maxPreTrimFrontier ≤ w := by
  unfold choose finish Certificate.ofTrace
  simp only [Bool.and_eq_true, decide_eq_true_eq, traceChoices_remaining, Nat.sub_self, true_and,
    foldl_max_le_iff_choice, Nat.zero_le, List.all_eq_true]
  constructor
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hspec := traceChoices_step_spec c (some w) none fs.length fs [x] i hi
    rw [hspec.2.1]
    exact (hspec.2.2.2.2.2.2 w rfl).mp (h _ hm)
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hspec := traceChoices_step_spec c (some w) none fs.length fs [x] i hi
    have hle := h _ hm
    rw [hspec.2.1] at hle
    exact (hspec.2.2.2.2.2.2 w rfl).mpr hle

theorem choose_complete_frontier_perm_exact (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (hc : (choose c fs x width).certificate.complete = true) :
    List.Perm (choose c fs x width).frontier (choose c fs x none).frontier := by
  rw [choose_frontier, choose_frontier]
  cases width with
  | none => exact List.Perm.refl _
  | some w =>
    exact choiceStates_beam_perm_of_fits c w fs [x] (List.nodup_singleton x)
      ((choose_complete_iff_fits c fs x w).mp hc)

/-- Complete-cost agreement: when every exact intermediate frontier fits in `w`, bounded
    `DP.choose` achieves the exact same cost as unbounded `DP.choose`. -/
theorem choose_cost_eq_exact_of_fits (c : α → Nat) (fs : List (α → List α)) (x : α) (w : Nat)
    (hfit : ExactChoicesFits w fs [x]) :
    (choose c fs x (some w)).cost = (choose c fs x none).cost := by
  rw [choose_cost, choose_cost]
  have hc := (choose_complete_iff_fits c fs x w).mpr hfit
  exact Nat.le_antisymm
    (choose_complete_optimal c fs x _ (some w) hc (choose_mem c fs x none))
    (choose_optimal c fs x _ (choose_mem c fs x (some w)))

theorem choose_complete_eq_exact_cost (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (hc : (choose c fs x width).certificate.complete = true) :
    (choose c fs x width).cost = (choose c fs x none).cost := by
  cases width with
  | none => rfl
  | some w =>
    exact choose_cost_eq_exact_of_fits c fs x w ((choose_complete_iff_fits c fs x w).mp hc)

theorem choose_eq_exact_of_fits_unique (c : α → Nat) (fs : List (α → List α)) (x : α) (w : Nat)
    (hfit : ExactChoicesFits w fs [x])
    (huniq : ∀ y, Reaches fs x y → c y = (choose c fs x none).cost → y = (choose c fs x none).plan) :
    (choose c fs x (some w)).plan = (choose c fs x none).plan := by
  apply huniq _ (choose_mem c fs x (some w))
  rw [← choose_cost c fs x (some w)]
  exact choose_cost_eq_exact_of_fits c fs x w hfit

/-- Any beam width at least the exact run's measured peak frontier (`maxPreTrimFrontier`)
    is sufficient for full coverage, completeness, and exact cost agreement. -/
theorem choose_sufficient_width (c : α → Nat) (fs : List (α → List α)) (x : α) (w : Nat)
    (hw : (choose c fs x none).certificate.maxPreTrimFrontier ≤ w) :
    ExactChoicesFits w fs [x] ∧
    (choose c fs x (some w)).certificate.complete = true ∧
    (choose c fs x (some w)).cost = (choose c fs x none).cost := by
  have hfit : ExactChoicesFits w fs [x] := by
    intro i hi
    unfold choose finish Certificate.ofTrace at hw
    have hfold := (foldl_max_le_iff_choice StepMetrics.dedupedStates _ 0 w).mp hw
    have hi' : i < (traceKernel expandChoices c none none fs.length fs [x]).2.1.length := by
      rw [traceChoices_steps_length]; omega
    have hspec := traceChoices_step_spec c none none fs.length fs [x] i hi'
    have hmem : (traceKernel expandChoices c none none fs.length fs [x]).2.1[i] ∈
        (traceKernel expandChoices c none none fs.length fs [x]).2.1 := List.getElem_mem hi'
    have hle := hfold.2 _ hmem
    rw [hspec.2.1] at hle
    have heq : choiceStates id (fs.take (i + 1)) [x] =
        (expandChoices (fs[i]'hi) (choiceStates id (fs.take i) [x])).1 := by
      rw [List.take_succ_eq_append_getElem hi, choiceStates_append]
      rfl
    rw [heq]
    exact hle
  exact ⟨hfit, (choose_complete_iff_fits c fs x w).mpr hfit,
    choose_cost_eq_exact_of_fits c fs x w hfit⟩

/-- Uniform branching-factor sufficient beam width for finite-choice search. -/
theorem choose_sufficient_width_of_branching (c : α → Nat) (fs : List (α → List α)) (B : Nat)
    (hfs : ∀ f ∈ fs, ∀ a, (f a).length ≤ B) (x : α) (w : Nat)
    (hw : (1 + B) ^ fs.length ≤ w) :
    (choose c fs x (some w)).certificate.complete = true ∧
    (choose c fs x (some w)).cost = (choose c fs x none).cost := by
  have hfit := exactChoicesFits_of_branching fs B hfs x w hw
  exact ⟨(choose_complete_iff_fits c fs x w).mpr hfit,
    choose_cost_eq_exact_of_fits c fs x w hfit⟩

/-! ### Bound validity, discarded/pending tracking, and honest gaps -/

theorem traceChoices_bound_sound (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α))
    (hlb : ∀ bound, lb = some bound → AdmissibleChoiceBound c bound)
    (k : Nat) (fs : List (α → List α)) (xs : List α)
    {x y : α} (hx : x ∈ xs) (hp : Reaches fs x y) :
    y ∈ (traceKernel expandChoices c width lb k fs xs).1 ∨
      BranchBound.Le (traceKernel expandChoices c width lb k fs xs).2.2.1 (.atLeast (c y)) := by
  induction k generalizing fs xs x with
  | zero =>
    cases fs with
    | nil =>
      change y = x at hp
      subst y
      exact .inl hx
    | cons f fs =>
      right
      simp only [traceKernel, partitionBeam]
      cases h : lb with
      | none => simp [BranchBound.Le]
      | some bound =>
        have hadm : bound (f :: fs) x ≤ c y := hlb bound h (f :: fs) x y hp
        exact BranchBound.Le.trans
          (BranchBound.foldl_meet_le_of_mem (bound (f :: fs)) xs .noneDropped hx) hadm
  | succ k ih =>
    cases fs with
    | nil =>
      change y = x at hp
      subst y
      exact .inl hx
    | cons f fs =>
      simp only [traceKernel, partitionBeam]
      have hstep : ∃ s ∈ (expandChoices f xs).1, Reaches fs s y := by
        rcases hp with skip | ⟨z, hz, path⟩
        · exact ⟨x, (expandChoices_mem f xs x).mpr (.inl hx), skip⟩
        · exact ⟨z, (expandChoices_mem f xs z).mpr (.inr ⟨x, hx, hz⟩), path⟩
      obtain ⟨s, hs_dedup, hs_path⟩ := hstep
      cases width with
      | none =>
        have hs_kept : s ∈ (Option.elim none id (beam c)) (expandChoices f xs).1 := hs_dedup
        rcases ih fs _ hs_kept hs_path with hfront | hbound
        · exact .inl hfront
        · exact .inr (BranchBound.Le.trans (BranchBound.meet_le_right_rel _ _) hbound)
      | some w =>
        rcases beam_or_dropped c w (expandChoices f xs).1 s hs_dedup with hs_kept | hs_drop
        · rcases ih fs _ hs_kept hs_path with hfront | hbound
          · exact .inl hfront
          · exact .inr (BranchBound.Le.trans (BranchBound.meet_le_right_rel _ _) hbound)
        · right
          have hne : (beamDropped c w (expandChoices f xs).1).isEmpty = false := by
            rw [List.isEmpty_eq_false_iff_exists_mem]
            exact ⟨s, hs_drop⟩
          simp only [Option.elim_some, hne, evalStepBound, Bool.false_eq_true, ↓reduceIte]
          cases h : lb with
          | none =>
            rw [BranchBound.meet_unknown_left]
            simp [BranchBound.Le]
          | some bound =>
            have hadm : BranchBound.Le (.atLeast (bound fs s)) (.atLeast (c y)) :=
              hlb bound h fs s y hs_path
            have hstep_le := BranchBound.Le.trans
              (BranchBound.foldl_meet_le_of_mem (bound fs) _ .noneDropped hs_drop) hadm
            exact BranchBound.Le.trans (BranchBound.meet_le_left_rel _ _) hstep_le

/-- Bound validity for `choosePrefix`: whenever `lb` is admissible (or `none`) and a lower bound
    `lo` is reported, every reachable state `y` in the full schedule `fs` has cost at least `lo`. -/
theorem choosePrefix_lowerBound_sound (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α))
    (hlb : ∀ bound, lb = some bound → AdmissibleChoiceBound c bound)
    {lo : Nat} (hlo : (choosePrefix c fs x width k lb).certificate.lowerBound = some lo) :
    ∀ y, Reaches fs x y → lo ≤ c y := by
  intro y hp
  have heq := resumeKernel_eq_traceKernel expandChoices c width lb k fs [x]
  have hlo' : (traceKernel expandChoices c width lb k fs [x]).2.2.1.toLowerBound
      (pick c (traceKernel expandChoices c width lb k fs [x]).1 x).1 = some lo := by
    unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose at hlo
    simpa [heq.1, heq.2.2.1] using hlo
  have hspec := pick_spec c (traceKernel expandChoices c width lb k fs [x]).1 x
  rcases traceChoices_bound_sound c width lb hlb k fs [x] List.mem_cons_self hp with hfront | hle
  · have h1 : lo ≤ (pick c (traceKernel expandChoices c width lb k fs [x]).1 x).1 :=
      BranchBound.toLowerBound_le_incumbent hlo'
    have h2 : (pick c (traceKernel expandChoices c width lb k fs [x]).1 x).1 ≤ c y := by
      rw [hspec.2.1]
      exact hspec.2.2 y (List.mem_cons_of_mem _ hfront)
    exact Nat.le_trans h1 h2
  · exact BranchBound.toLowerBound_le_of_le hlo' hle

/-- Certified optimality from an exact gap: even when branches were pruned or stopped early,
    an admissible lower bound that closes the gap (`relativeGap = .exact`) certifies global optimality. -/
theorem choosePrefix_exact_gap_optimal (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α))
    (hlb : ∀ bound, lb = some bound → AdmissibleChoiceBound c bound)
    (hgap : (choosePrefix c fs x width k lb).relativeGap = .exact) :
    ∀ y, Reaches fs x y → (choosePrefix c fs x width k lb).cost ≤ c y := by
  obtain ⟨lo, hlo, hle⟩ :=
    (RelativeGap.ofBounds_eq_exact_iff _ _).mp hgap
  intro y hy
  exact Nat.le_trans hle (choosePrefix_lowerBound_sound c fs x width k lb hlb hlo y hy)

theorem choosePrefix_complete_lowerBound (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α))
    (hc : (choosePrefix c fs x width k lb).certificate.complete = true) :
    (choosePrefix c fs x width k lb).certificate.lowerBound =
      some (choosePrefix c fs x width k lb).cost ∧
    (choosePrefix c fs x width k lb).absGap = some 0 ∧
    (choosePrefix c fs x width k lb).relativeGap = .exact := by
  have heq := resumeKernel_eq_traceKernel expandChoices c width lb k fs [x]
  unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose at hc
  simp only [heq.2.1, heq.2.2.2, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hbb := traceKernel_complete_branchBound expandChoices c width lb k fs [x] hc.1 hc.2
  have hlo : (choosePrefix c fs x width k lb).certificate.lowerBound =
      some (choosePrefix c fs x width k lb).cost := by
    unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose
    simp [heq.2.2.1, hbb, BranchBound.toLowerBound]
  refine ⟨hlo, ?_, ?_⟩
  · simp [RunResult.absGap, Certificate.absGap, hlo, absGap]
  · simp [RunResult.relativeGap, Certificate.relativeGap, hlo, RelativeGap.ofBounds_exact]

theorem choosePrefix_incomplete_no_lb_unknown (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat)
    (hinc : (choosePrefix c fs x width k none).certificate.complete = false) :
    (choosePrefix c fs x width k none).certificate.lowerBound = none ∧
    (choosePrefix c fs x width k none).absGap = none ∧
    (choosePrefix c fs x width k none).relativeGap = .unknown := by
  have heq := resumeKernel_eq_traceKernel expandChoices c width none k fs [x]
  unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose at hinc
  simp only [heq.2.1, heq.2.2.2, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hinc
  have hbb := traceKernel_incomplete_no_lb expandChoices c width k fs [x] hinc
  have hlo : (choosePrefix c fs x width k none).certificate.lowerBound = none := by
    unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose
    simp [heq.2.2.1, hbb, BranchBound.toLowerBound]
  refine ⟨hlo, ?_, ?_⟩
  · simp [RunResult.absGap, Certificate.absGap, hlo, absGap]
  · simp [RunResult.relativeGap, Certificate.relativeGap, hlo, RelativeGap.ofBounds_none]

/-- Honest zero-optimum gap: an exact zero optimum certifies `.exact`, whereas a zero lower bound
    with positive incumbent certifies `.unbounded`. -/
theorem choosePrefix_zero_optimum_gap (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    ((choosePrefix c fs x width k lb).certificate.complete = true →
      (choosePrefix c fs x width k lb).cost = 0 →
      (choosePrefix c fs x width k lb).certificate.lowerBound = some 0 ∧
      (choosePrefix c fs x width k lb).absGap = some 0 ∧
      (choosePrefix c fs x width k lb).relativeGap = .exact) ∧
    ((choosePrefix c fs x width k lb).certificate.lowerBound = some 0 →
      0 < (choosePrefix c fs x width k lb).cost →
      (choosePrefix c fs x width k lb).absGap = some (choosePrefix c fs x width k lb).cost ∧
      (choosePrefix c fs x width k lb).relativeGap = .unbounded) := by
  constructor
  · intro hc h0
    have h := choosePrefix_complete_lowerBound c fs x width k lb hc
    simpa [h0] using h
  · intro hlo hpos
    refine ⟨?_, ?_⟩
    · simp [RunResult.absGap, Certificate.absGap, hlo, absGap]
    · simp [RunResult.relativeGap, Certificate.relativeGap, hlo,
        RelativeGap.ofBounds_zero_pos hpos]

/-! ### Determinism and tie-breaking -/

/-- Score extensionality: equal objective functions produce identical search results. -/
theorem choosePrefix_eq_of_score_eq {c₁ c₂ : α → Nat} (h : ∀ a, c₁ a = c₂ a)
    (fs : List (α → List α)) (x : α) (width : Option Nat) (k : Nat)
    (lb : Option (ChoiceBound α)) :
    choosePrefix c₁ fs x width k lb = choosePrefix c₂ fs x width k lb := by
  unfold choosePrefix KernelState.finish resumeChoose
  rw [resumeKernel_eq_of_score_eq expandChoices h width lb k (startChoose fs x lb)]
  rw [pick_eq_of_score_eq h]

/-- Deterministic tie-breaking: when no reachable state strictly beats `x`, `choosePrefix` retains `x`. -/
theorem choosePrefix_tie_keeps_input (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α))
    (htie : ∀ y, Reaches (fs.take k) x y → c x ≤ c y) :
    (choosePrefix c fs x width k lb).plan = x := by
  have hf := choosePrefix_frontier c fs x width k lb
  unfold choosePrefix KernelState.finish at hf ⊢
  dsimp only at hf ⊢
  apply pick_tie_keeps_input
  intro y hy
  rw [hf] at hy
  have ht : ∀ xs z, z ∈ width.elim id (beam c) xs → z ∈ xs := by
    cases width with
    | none => exact fun _ _ h => h
    | some w => exact beam_subset c w
  have hsub := choiceStates_subset _ ht (fs.take k) [x] y hy
  obtain ⟨a, ha, hpath⟩ := (choiceStates_id_complete (fs.take k) [x] y).mp hsub
  cases List.mem_singleton.mp ha
  exact htie y hpath

theorem choosePrefix_pendingBranches_eq (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x width k lb).certificate.pendingBranches =
      if fs.length ≤ k then 0 else (choosePrefix c fs x width k lb).frontier.length := by
  have hrem := resumeKernel_remaining expandChoices c width lb k (KernelState.init lb fs [x])
  unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose
  dsimp only
  rw [hrem]
  simp only [KernelState.init, List.length_drop, Nat.sub_eq_zero_iff_le]

theorem choosePrefix_pendingBound_noneDropped_of_le (c : α → Nat) (fs : List (α → List α))
    (x : α) (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) (hk : fs.length ≤ k) :
    (choosePrefix c fs x width k lb).certificate.pendingBound = .noneDropped := by
  suffices h : ∀ (k : Nat) (st : KernelState α (α → List α)),
      st.remaining.length ≤ k →
      (st.remaining = [] → st.pendingBound = .noneDropped) →
      (resumeKernel expandChoices c width lb k st).pendingBound = .noneDropped by
    exact h k (startChoose fs x lb) hk (fun hnil => by
      change fs = [] at hnil
      simp [startChoose, KernelState.init, hnil, evalPendingBound])
  intro k
  induction k with
  | zero =>
    intro st hk hnil
    have he : st.remaining = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    exact hnil he
  | succ k ih =>
    intro st hk hnil
    cases hr : st.remaining with
    | nil =>
      rw [resumeKernel_nil _ _ _ _ _ _ hr]
      exact hnil hr
    | cons f rest =>
      simp only [resumeKernel, hr]
      apply ih
      · rw [hr] at hk; simp only [List.length_cons] at hk ⊢; omega
      · intro hrest
        change rest = [] at hrest
        simp [hrest, evalPendingBound]

theorem choosePrefix_discardedBound_noneDropped_of_none (c : α → Nat) (fs : List (α → List α))
    (x : α) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePrefix c fs x none k lb).certificate.discardedBound = .noneDropped := by
  suffices h : ∀ (k : Nat) (st : KernelState α (α → List α)),
      st.discardedBound = .noneDropped →
      (resumeKernel expandChoices c none lb k st).discardedBound = .noneDropped by
    exact h k (startChoose fs x lb) rfl
  intro k
  induction k with
  | zero => intro st hd; exact hd
  | succ k ih =>
    intro st hd
    cases hr : st.remaining with
    | nil => rw [resumeKernel_nil _ _ _ _ _ _ hr]; exact hd
    | cons f rest =>
      simp only [resumeKernel, hr, partitionBeam, Option.elim_none, List.isEmpty_nil,
        evalStepBound, ↓reduceIte, BranchBound.meet_noneDropped_right]
      exact ih _ hd

theorem choosePrefix_memoKey_congr {κ : Type} (m : MemoKey α κ) (c : α → Nat)
    (fs : List (α → List α)) {x y : α} (h : m.key x = m.key y)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    choosePrefix c fs x width k lb = choosePrefix c fs y width k lb := by
  rw [m.injective h]

omit [DecidableEq α] [Hashable α] in
theorem MemoKey.same_reaches {κ : Type} (m : MemoKey α κ) {x y : α} (h : m.key x = m.key y)
    (fs : List (α → List α)) (z : α) : Reaches fs x z ↔ Reaches fs y z := by
  rw [m.injective h]

theorem MemoKey.same_choose {κ : Type} (m : MemoKey α κ) (c : α → Nat)
    (fs : List (α → List α)) {x y : α} (h : m.key x = m.key y) (width : Option Nat) :
    choose c fs x width = choose c fs y width := by
  rw [m.injective h]

theorem MemoKey.same_choiceStates {κ : Type} (m : MemoKey α κ) (trim : List α → List α)
    (fs : List (α → List α)) {x y : α} (h : m.key x = m.key y) :
    choiceStates trim fs [x] = choiceStates trim fs [y] := by
  rw [m.injective h]

/-! ### State conservation, budget accounting, and edge-case laws (zero budget, empty choices, merges) -/

private theorem foldl_add_conservation (xs : List StepMetrics) (a b d e : Nat)
    (hcons : ∀ m ∈ xs, m.inputStates + m.generatedCandidates = m.keptStates + m.droppedStates + m.memoHits) :
    xs.foldl (fun acc m => acc + m.inputStates) a +
      xs.foldl (fun acc m => acc + m.generatedCandidates) b + (d + e) =
    xs.foldl (fun acc m => acc + m.keptStates) d +
      xs.foldl (fun acc m => acc + m.droppedStates) e +
      xs.foldl (fun acc m => acc + m.memoHits) 0 + (a + b) := by
  induction xs generalizing a b d e with
  | nil => simp; omega
  | cons m ms ih =>
    have hm := hcons m List.mem_cons_self
    have hms : ∀ u ∈ ms, u.inputStates + u.generatedCandidates = u.keptStates + u.droppedStates + u.memoHits :=
      fun u hu => hcons u (List.mem_cons_of_mem _ hu)
    simp only [List.foldl_cons]
    have h1 := ih (a + m.inputStates) (b + m.generatedCandidates) (d + m.keptStates) (e + m.droppedStates) hms
    have hshift : ∀ (ys : List StepMetrics) (k : Nat),
        ys.foldl (fun acc u => acc + u.memoHits) k = ys.foldl (fun acc u => acc + u.memoHits) 0 + k := by
      intro ys
      induction ys with
      | nil => intro k; simp
      | cons y ys ihy =>
        intro k
        simp only [List.foldl_cons]
        rw [ihy (k + y.memoHits), ihy (0 + y.memoHits)]
        omega
    rw [hshift ms (0 + m.memoHits)]
    omega

private theorem traceChoices_step_conservation_aux (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α) :
    ∀ m ∈ (traceKernel expandChoices c width lb k fs xs).2.1,
      m.dedupedStates + m.memoHits = m.inputStates + m.generatedCandidates ∧
      m.keptStates + m.droppedStates = m.dedupedStates ∧
      m.inputStates + m.generatedCandidates = m.keptStates + m.droppedStates + m.memoHits := by
  induction k generalizing fs xs with
  | zero => cases fs <;> simp [traceKernel]
  | succ k ih =>
    cases fs with
    | nil => simp [traceKernel]
    | cons f fs =>
      intro m hm
      simp only [traceKernel, List.mem_cons] at hm
      rcases hm with rfl | htail
      · dsimp only
        have hdedup : (expandChoices f xs).1.length ≤ xs.length + (expandChoices f xs).2 := by
          have h1 := unique_length_le (xs ++ xs.flatMap f)
          simpa [expandChoices, List.length_append] using h1
        have hkept : (partitionBeam c width (expandChoices f xs).1).1.length ≤
            (expandChoices f xs).1.length := by
          cases width with
          | none => exact le_rfl
          | some w =>
            simp only [partitionBeam, Option.elim_some, beam_length]
            omega
        omega
      · exact ih fs _ m htail

/-- Per-step state conservation for `choosePrefix`: every input state plus every generated
    candidate is accounted for as kept, dropped, or merged (`memoHits`). -/
theorem choosePrefix_step_conservation (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    ∀ m ∈ (choosePrefix c fs x width k lb).certificate.steps,
      m.dedupedStates + m.memoHits = m.inputStates + m.generatedCandidates ∧
      m.keptStates + m.droppedStates = m.dedupedStates ∧
      m.inputStates + m.generatedCandidates = m.keptStates + m.droppedStates + m.memoHits := by
  have heq := resumeKernel_eq_traceKernel expandChoices c width lb k fs [x]
  unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose
  dsimp only
  rw [heq.2.1]
  exact traceChoices_step_conservation_aux c width lb k fs [x]

/-- Aggregate state conservation across an entire `choosePrefix` certificate. -/
theorem choosePrefix_total_conservation (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    let cert := (choosePrefix c fs x width k lb).certificate
    cert.steps.foldl (fun acc m => acc + m.inputStates) 0 + cert.totalGenerated =
      cert.steps.foldl (fun acc m => acc + m.keptStates) 0 + cert.totalDropped + cert.totalMemoHits := by
  have hcons := fun m hm => (choosePrefix_step_conservation c fs x width k lb m hm).2.2
  have h := foldl_add_conservation (choosePrefix c fs x width k lb).certificate.steps 0 0 0 0 hcons
  simpa [choosePrefix, KernelState.finish, Certificate.ofTrace] using h

/-- Stage budget accounting for `choosePrefix`: executed + remaining = schedule length,
    finalFrontier matches the returned frontier, and pendingBranches tracks the unexpanded frontier. -/
theorem choosePrefix_budget_accounting (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    let res := choosePrefix c fs x width k lb
    res.certificate.stepsExecuted = min k fs.length ∧
    res.certificate.stepsRemaining = fs.length - k ∧
    res.certificate.stepsExecuted + res.certificate.stepsRemaining = fs.length ∧
    res.certificate.finalFrontier = res.frontier.length ∧
    res.certificate.pendingBranches = if fs.length ≤ k then 0 else res.certificate.finalFrontier := by
  have heq := resumeKernel_eq_traceKernel expandChoices c width lb k fs [x]
  have hlen := traceChoices_steps_length c width lb k fs [x]
  have hrem := traceChoices_remaining c width lb k fs [x]
  have hpend := choosePrefix_pendingBranches_eq c fs x width k lb
  unfold choosePrefix KernelState.finish Certificate.ofTrace resumeChoose startChoose at hpend ⊢
  dsimp only at hpend ⊢
  rw [heq.2.1, heq.2.2.2, hlen, hrem]
  refine ⟨rfl, rfl, by omega, rfl, ?_⟩
  simpa [heq.2.2.2, hrem] using hpend

/-- Zero step budget (`k = 0`) preserves the input as incumbent, executes 0 stages, leaves
    the full schedule pending, and certifies completeness iff the schedule is empty. -/
theorem choosePrefix_zero_steps (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (lb : Option (ChoiceBound α)) :
    let res := choosePrefix c fs x width 0 lb
    res.plan = x ∧
    res.cost = c x ∧
    res.frontier = [x] ∧
    res.certificate.stepsExecuted = 0 ∧
    res.certificate.stepsRemaining = fs.length ∧
    res.certificate.totalGenerated = 0 ∧
    res.certificate.totalMemoHits = 0 ∧
    res.certificate.totalDropped = 0 ∧
    res.certificate.pendingBranches = (if fs.isEmpty then 0 else 1) ∧
    res.certificate.complete = fs.isEmpty := by
  cases fs with
  | nil =>
    simp [choosePrefix, startChoose, resumeChoose, resumeKernel, KernelState.init,
      KernelState.finish, KernelState.branchBound, Certificate.ofTrace, pick]
  | cons f fs =>
    simp [choosePrefix, startChoose, resumeChoose, resumeKernel, KernelState.init,
      KernelState.finish, KernelState.branchBound, Certificate.ofTrace, pick]

/-- Empty schedule (`fs = []`) terminates immediately with exact certificate and zero gap,
    even under zero beam width (`width = some 0`) or zero step budget (`k = 0`). -/
theorem choosePrefix_nil_schedule (c : α → Nat) (x : α) (width : Option Nat) (k : Nat)
    (lb : Option (ChoiceBound α)) :
    let res := choosePrefix c [] x width k lb
    res.plan = x ∧
    res.cost = c x ∧
    res.frontier = [x] ∧
    res.certificate.stepsExecuted = 0 ∧
    res.certificate.stepsRemaining = 0 ∧
    res.certificate.pendingBranches = 0 ∧
    res.certificate.complete = true ∧
    res.certificate.lowerBound = some (c x) ∧
    res.absGap = some 0 ∧
    res.relativeGap = .exact := by
  cases k <;>
    simp [choosePrefix, startChoose, resumeChoose, resumeKernel, KernelState.init,
      KernelState.finish, KernelState.branchBound, evalPendingBound, Certificate.ofTrace,
      BranchBound.meet, BranchBound.toLowerBound, pick, RunResult.absGap, Certificate.absGap,
      absGap, RunResult.relativeGap, Certificate.relativeGap, RelativeGap.ofBounds]

/-- Empty choice step (`f = fun _ => []`) generates 0 candidates and incurs 0 memo hits
    on any duplicate-free frontier. -/
theorem expandChoices_empty (xs : List α) (hnd : xs.Nodup) :
    (expandChoices (fun _ => []) xs).2 = 0 ∧
    (expandChoices (fun _ => []) xs).1.length = xs.length ∧
    xs.length + (expandChoices (fun _ => []) xs).2 - (expandChoices (fun _ => []) xs).1.length = 0 := by
  have hflat : xs.flatMap (fun _ => ([] : List α)) = [] := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hlen : (unique xs).length = xs.length := by
    have hperm : List.Perm (unique xs) xs :=
      (unique_perm_dedup xs).trans (by rw [List.Nodup.dedup hnd])
    exact hperm.length_eq
  simp [expandChoices, hflat, hlen]

/-- Shared-state merge accounting: whenever an offered candidate `z ∈ f a` already exists in
    the frontier `xs`, memo deduplication records at least one memo hit without rebuilding duplicates. -/
theorem expandChoices_memoHits_pos_of_existing (f : α → List α) (xs : List α)
    {a z : α} (ha : a ∈ xs) (hz : z ∈ f a) (hzx : z ∈ xs) :
    0 < xs.length + (expandChoices f xs).2 - (expandChoices f xs).1.length := by
  have hmem_gen : z ∈ xs.flatMap f := List.mem_flatMap.mpr ⟨a, ha, hz⟩
  have hsub : ∀ u ∈ xs ++ xs.flatMap f, u ∈ xs ++ (xs.flatMap f).erase z := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact List.mem_append_left _ h1
    · by_cases huz : u = z
      · subst huz; exact List.mem_append_left _ hzx
      · exact List.mem_append_right _ ((List.mem_erase_of_ne huz).mpr h2)
  have hperm_iff : ∀ u, u ∈ xs ++ xs.flatMap f ↔ u ∈ xs ++ (xs.flatMap f).erase z := by
    intro u
    constructor
    · exact hsub u
    · intro hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_of_mem_erase h2)
  have hlen_eq : (unique (xs ++ xs.flatMap f)).length =
      (unique (xs ++ (xs.flatMap f).erase z)).length :=
    unique_length_eq_of_mem_iff hperm_iff
  have hle : (unique (xs ++ (xs.flatMap f).erase z)).length ≤
      (xs ++ (xs.flatMap f).erase z).length := unique_length_le _
  have herase : ((xs.flatMap f).erase z).length + 1 = (xs.flatMap f).length := by
    rw [List.length_erase_of_mem hmem_gen]
    have hpos : 0 < (xs.flatMap f).length := List.length_pos_of_mem hmem_gen
    omega
  simp only [expandChoices]
  rw [hlen_eq]
  rw [List.length_append] at hle
  omega

end ResumableBudget

end SummonDB.DP
