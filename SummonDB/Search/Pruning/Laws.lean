import SummonDB.Search.Memo
import SummonDB.Search.Selection
import SummonDB.Search.Budget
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

theorem unique_singleton (x : α) : unique [x] = [x] :=
  List.perm_singleton.mp (by simpa using unique_perm_dedup [x])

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

theorem rankedByCost_eq_of_score_eq {c₁ c₂ : α → Nat} (h : ∀ a, c₁ a = c₂ a) (xs : List α) :
    rankedByCost c₁ xs = rankedByCost c₂ xs := by
  unfold rankedByCost
  have hmap : (xs.map fun x => (c₁ x, x)) = (xs.map fun x => (c₂ x, x)) := by
    apply List.map_congr_left
    intro x _
    rw [h x]
  rw [hmap]

theorem beam_eq_of_score_eq {c₁ c₂ : α → Nat} (h : ∀ a, c₁ a = c₂ a) (w : Nat) (xs : List α) :
    beam c₁ w xs = beam c₂ w xs := by
  simp [beam, rankedByCost_eq_of_score_eq h xs]

theorem beamDropped_eq_of_score_eq {c₁ c₂ : α → Nat} (h : ∀ a, c₁ a = c₂ a) (w : Nat)
    (xs : List α) : beamDropped c₁ w xs = beamDropped c₂ w xs := by
  simp [beamDropped, rankedByCost_eq_of_score_eq h xs]

end Beam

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

theorem meet_comm (a b : BranchBound) : meet a b = meet b a := by
  cases a <;> cases b <;> simp [meet, Nat.min_comm]

theorem meet_assoc (a b d : BranchBound) : meet (meet a b) d = meet a (meet b d) := by
  cases a <;> cases b <;> cases d <;> simp [meet, Nat.min_assoc]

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

theorem meet_mono_right (a : BranchBound) {b₁ b₂ : BranchBound} (h : Le b₁ b₂) :
    Le (meet a b₁) (meet a b₂) := by
  rw [meet_comm a b₁, meet_comm a b₂]
  exact meet_mono_left h a

theorem foldl_meet_le_init {β : Type} (f : β → Nat) (xs : List β) (init : BranchBound) :
    Le (xs.foldl (fun b a => b.meet (.atLeast (f a))) init) init := by
  induction xs generalizing init with
  | nil => exact Le.refl init
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact Le.trans (ih _) (meet_le_left_rel init _)

theorem foldl_meet_le_of_mem {β : Type} (f : β → Nat) (xs : List β) (init : BranchBound)
    {s : β} (hs : s ∈ xs) :
    Le (xs.foldl (fun b a => b.meet (.atLeast (f a))) init) (.atLeast (f s)) := by
  induction xs generalizing init with
  | nil => cases hs
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hs with rfl | htl
    · exact Le.trans (foldl_meet_le_init f tl _) (meet_le_right_rel init (.atLeast (f s)))
    · exact ih _ htl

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

theorem ofBounds_eq_exact_iff (u : Nat) (lo : Option Nat) :
    ofBounds u lo = .exact ↔ ∃ l, lo = some l ∧ u ≤ l := by
  cases lo with
  | none => simp [ofBounds]
  | some l =>
    unfold ofBounds
    by_cases h1 : u ≤ l
    · simp [h1]
    · by_cases h2 : l = 0
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem ofBounds_eq_unknown_iff (u : Nat) (lo : Option Nat) :
    ofBounds u lo = .unknown ↔ lo = none := by
  cases lo with
  | none => simp [ofBounds]
  | some l =>
    unfold ofBounds
    by_cases h1 : u ≤ l
    · simp [h1]
    · by_cases h2 : l = 0
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem ofBounds_eq_unbounded_iff (u : Nat) (lo : Option Nat) :
    ofBounds u lo = .unbounded ↔ lo = some 0 ∧ 0 < u := by
  cases lo with
  | none => simp [ofBounds]
  | some l =>
    unfold ofBounds
    by_cases h1 : u ≤ l
    · simp [h1]
      omega
    · by_cases h2 : l = 0
      · subst h2
        simp [h1]
        omega
      · simp [h1, h2]

end RelativeGap

end SummonDB.DP
