import SummonDB.Search.Certificate

namespace SummonDB.DP

variable {α : Type}

/-- At each scheduled position retain the incumbent or take one offered alternative. -/
def Reaches : List (α → List α) → α → α → Prop
  | [], x, y => y = x
  | f :: fs, x, y => Reaches fs x y ∨ ∃ z ∈ f x, Reaches fs z y

theorem Reaches.refl (fs : List (α → List α)) (x : α) : Reaches fs x x := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => exact .inl ih

theorem Reaches.invariant (P : α → Prop) (fs : List (α → List α)) (x y : α)
    (h : Reaches fs x y) (hx : P x) (step : ∀ f ∈ fs, ∀ a, P a → ∀ b ∈ f a, P b) :
    P y := by
  induction fs generalizing x with
  | nil => exact (show y = x from h).symm ▸ hx
  | cons f fs ih =>
    have tail : ∀ g ∈ fs, ∀ a, P a → ∀ b ∈ g a, P b :=
      fun g hg => step g (List.mem_cons_of_mem _ hg)
    rcases h with skip | ⟨z, hz, path⟩
    · exact ih x skip hx tail
    · exact ih z path (step f (by simp) x hx z hz) tail

theorem reaches_singleton (fs : List (α → α)) (x y : α) :
    Reaches (fs.map fun f a => [f a]) x y ↔ Path fs x y := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => simp [Reaches, Path, ih]

variable [DecidableEq α] [Hashable α]

def expandChoices (f : α → List α) (xs : List α) : List α × Nat :=
  let generated := xs.flatMap f
  (unique (xs ++ generated), generated.length)

theorem expandChoices_mem (f : α → List α) (xs : List α) (z : α) :
    z ∈ (expandChoices f xs).1 ↔ z ∈ xs ∨ ∃ x ∈ xs, z ∈ f x := by
  simp [expandChoices, mem_unique]

def choose (c : α → Nat) (fs : List (α → List α)) (x : α) (width : Option Nat) :
    RunResult α :=
  finish c x width (traceKernel expandChoices c width none fs.length fs [x])

private theorem trace_mem (c : α → Nat) (fs : List (α → List α))
    (width : Option Nat) (xs : List α) (y : α)
    (hy : y ∈ (traceKernel expandChoices c width none fs.length fs xs).1) :
    ∃ x ∈ xs, Reaches fs x y := by
  induction fs generalizing xs with
  | nil => exact ⟨y, hy, rfl⟩
  | cons f fs ih =>
    simp only [List.length_cons, traceKernel, partitionBeam] at hy
    obtain ⟨z, hz, h⟩ := ih _ hy
    have hm : z ∈ (expandChoices f xs).1 := by
      cases width with
      | none => exact hz
      | some w => exact beam_subset c w _ z hz
    rcases (expandChoices_mem _ _ _).mp hm with hx | ⟨x, hx, hz⟩
    · exact ⟨z, hx, .inl h⟩
    · exact ⟨x, hx, .inr ⟨z, hz, h⟩⟩

private theorem trace_covers (c : α → Nat) (fs : List (α → List α))
    (width : Option Nat) (xs : List α) (x y : α) (hx : x ∈ xs) (h : Reaches fs x y)
    (hc : (traceKernel expandChoices c width none fs.length fs xs).2.1.all StepMetrics.exact) :
    y ∈ (traceKernel expandChoices c width none fs.length fs xs).1 := by
  induction fs generalizing xs x with
  | nil => exact (show y = x from h).symm ▸ hx
  | cons f fs ih =>
    simp only [List.length_cons, traceKernel, partitionBeam, List.all_cons,
      Bool.and_eq_true] at hc ⊢
    obtain ⟨hfull, htail⟩ := hc
    have avail (z : α) (hz : z ∈ (expandChoices f xs).1) :
        z ∈ width.elim id (beam c) (expandChoices f xs).1 := by
      cases width with
      | none => exact hz
      | some w =>
        rcases beam_or_dropped c w _ z hz with hit | miss
        · exact hit
        · simp only [Option.elim_some, List.isEmpty_iff] at hfull
          simp [hfull] at miss
    rcases h with skip | ⟨z, hz, path⟩
    · exact ih _ x (avail x ((expandChoices_mem _ _ _).mpr (.inl hx))) skip htail
    · exact ih _ z (avail z ((expandChoices_mem _ _ _).mpr (.inr ⟨x, hx, hz⟩))) path htail

theorem choose_frontier_mem (c : α → Nat) (fs : List (α → List α)) (x y : α)
    (width : Option Nat) (hm : y ∈ (choose c fs x width).frontier) : Reaches fs x y := by
  obtain ⟨a, ha, p⟩ := trace_mem c fs width [x] y hm
  cases List.mem_singleton.mp ha
  exact p

theorem choose_frontier_iff (c : α → Nat) (fs : List (α → List α)) (x y : α)
    (width : Option Nat) (hc : (choose c fs x width).certificate.complete) :
    y ∈ (choose c fs x width).frontier ↔ Reaches fs x y :=
  ⟨choose_frontier_mem c fs x y width,
    fun path => trace_covers c fs width [x] x y (by simp) path (Bool.and_eq_true_iff.mp hc).2⟩

theorem choose_mem (c : α → Nat) (fs : List (α → List α)) (x : α) (width : Option Nat) :
    Reaches fs x (choose c fs x width).plan := by
  have hm := (pick_spec c (traceKernel expandChoices c width none fs.length fs [x]).1 x).1
  rcases List.mem_cons.mp hm with eq | mem
  · unfold choose finish
    simp only [eq]
    exact Reaches.refl _ _
  · exact choose_frontier_mem c fs x _ width mem

theorem choose_cost (c : α → Nat) (fs : List (α → List α)) (x : α) (width : Option Nat) :
    (choose c fs x width).cost = c (choose c fs x width).plan :=
  (pick_spec _ _ _).2.1

theorem choose_le (c : α → Nat) (fs : List (α → List α)) (x : α) (width : Option Nat) :
    c (choose c fs x width).plan ≤ c x :=
  (pick_spec c (traceKernel expandChoices c width none fs.length fs [x]).1 x).2.2 x (by simp)

theorem choose_complete_optimal (c : α → Nat) (fs : List (α → List α)) (x y : α)
    (width : Option Nat) (hc : (choose c fs x width).certificate.complete)
    (h : Reaches fs x y) : c (choose c fs x width).plan ≤ c y := by
  have ha := (Bool.and_eq_true_iff.mp hc).2
  have hm := trace_covers c fs width [x] x y (by simp) h ha
  exact (pick_spec c _ x).2.2 y (List.mem_cons_of_mem _ hm)

theorem choose_exact_complete (c : α → Nat) (fs : List (α → List α)) (x : α) :
    (choose c fs x none).certificate.complete := by
  suffices h : ∀ xs, (traceKernel expandChoices c none none fs.length fs xs).2.2.2 = 0 ∧
      (traceKernel expandChoices c none none fs.length fs xs).2.1.all StepMetrics.exact by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h [x]).1, (h [x]).2⟩
  induction fs with
  | nil => intro xs; exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    intro xs
    simp only [List.length_cons, traceKernel, partitionBeam, Option.elim_none, id_eq,
      List.all_cons, Bool.and_eq_true]
    exact ⟨(ih _).1, rfl, (ih _).2⟩

theorem choose_optimal (c : α → Nat) (fs : List (α → List α)) (x y : α)
    (h : Reaches fs x y) : c (choose c fs x none).plan ≤ c y :=
  choose_complete_optimal c fs x y none (choose_exact_complete c fs x) h

theorem choose_lowerBound (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) :
    (choose c fs x width).certificate.lowerBound =
      if (choose c fs x width).certificate.complete then some (choose c fs x width).cost else none := by
  cases hc : (choose c fs x width).certificate.complete with
  | true =>
    unfold choose finish Certificate.ofTrace at hc ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hb := traceKernel_complete_branchBound expandChoices c width none fs.length fs [x] hc.1 hc.2
    simp [hb, BranchBound.toLowerBound]
  | false =>
    unfold choose finish Certificate.ofTrace at hc ⊢
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
    have hb := traceKernel_incomplete_no_lb expandChoices c width fs.length fs [x] hc
    simp [hb, BranchBound.toLowerBound]

end SummonDB.DP
