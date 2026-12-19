import Mathlib.Data.List.Dedup
import SummonDB.Search
import Std.Data.HashSet.Lemmas

namespace SummonDB.DP
variable {α : Type}

/-- Subsequence semantics, independent of the memo table. -/
def Path : List (α → α) → α → α → Prop
  | [], x, y => y = x
  | f :: fs, x, y => Path fs x y ∨ Path fs (f x) y

variable [DecidableEq α] [Hashable α]

/-- Keep the first occurrence. Equality checks resolve hash collisions. -/
private def collect (seen : Std.HashSet α) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: xs =>
    if x ∈ seen then collect seen acc xs
    else collect (seen.insert x) (x :: acc) xs

private theorem collect_mem (seen : Std.HashSet α) (acc xs : List α) (a : α) :
    a ∈ collect seen acc xs ↔ a ∈ acc ∨ (a ∉ seen ∧ a ∈ xs) := by
  induction xs generalizing seen acc with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect]
    split <;> rw [ih] <;> simp only [List.mem_cons, Std.HashSet.mem_insert, beq_iff_eq]
    all_goals by_cases h : a = x
    all_goals first | (subst a; simp_all) | (simp_all [Ne.symm h])

def unique (xs : List α) := collect ∅ [] xs

theorem mem_unique (xs : List α) (a : α) : a ∈ unique xs ↔ a ∈ xs := by
  simp [unique, collect_mem]

private theorem collect_nodup (seen : Std.HashSet α) (acc xs : List α)
    (ha : acc.Nodup) (hs : ∀ a ∈ acc, a ∈ seen) : (collect seen acc xs).Nodup := by
  induction xs generalizing seen acc with
  | nil => exact List.nodup_reverse.mpr ha
  | cons x xs ih =>
    rw [collect]
    split
    · exact ih _ _ ha hs
    · next h =>
      apply ih
      · exact List.nodup_cons.mpr ⟨fun hx => h (hs x hx), ha⟩
      · intro a hm
        rcases List.mem_cons.mp hm with rfl | hm
        · simp
        · exact Std.HashSet.mem_insert.mpr (.inr (hs a hm))

theorem unique_nodup (xs : List α) : (unique xs).Nodup :=
  collect_nodup ∅ [] xs (by simp) (by simp)

/-- The key is (pass position, entire plan). Equal keys have identical futures. -/
def states (trim : List α → List α) : List (α → α) → List α → List α
  | [], xs => xs
  | f :: fs, xs => states trim fs (trim (unique (xs ++ xs.map f)))

theorem complete (fs : List (α → α)) (xs : List α) (y : α) :
    y ∈ states id fs xs ↔ ∃ x ∈ xs, Path fs x y := by
  induction fs generalizing xs with
  | nil => simp [states, Path]
  | cons f fs ih =>
    rw [states, ih]
    simp only [id, mem_unique, List.mem_append, List.mem_map, Path]
    constructor
    · rintro ⟨z, hz | ⟨x, hx, rfl⟩, h⟩
      · exact ⟨z, hz, .inl h⟩
      · exact ⟨x, hx, .inr h⟩
    · rintro ⟨x, hx, h | h⟩
      · exact ⟨x, .inl hx, h⟩
      · exact ⟨f x, .inr ⟨x, hx, rfl⟩, h⟩

theorem subset (trim : List α → List α) (ht : ∀ xs y, y ∈ trim xs → y ∈ xs)
    (fs : List (α → α)) (xs : List α) (y : α) (hy : y ∈ states trim fs xs) :
    y ∈ states id fs xs := by
  induction fs generalizing xs with
  | nil => exact hy
  | cons f fs ih =>
    rw [states] at hy ⊢
    obtain ⟨z, hz, h⟩ := (complete _ _ _).mp (ih _ hy)
    exact (complete _ _ _).mpr ⟨z, ht _ _ hz, h⟩

/-- Cache the score of the incumbent instead of repeatedly costing it. -/
def pick (c : α → Nat) : List α → α → Nat × α
  | [], x => (c x, x)
  | y :: ys, x =>
    let a := pick c ys x
    let v := c y
    if v < a.1 then (v, y) else a

omit [DecidableEq α] [Hashable α] in
theorem pick_spec (c : α → Nat) (xs : List α) (x : α) :
    (pick c xs x).2 ∈ x :: xs ∧ (pick c xs x).1 = c (pick c xs x).2 ∧
    ∀ y ∈ x :: xs, c (pick c xs x).2 ≤ c y := by
  induction xs with
  | nil => simp [pick]
  | cons z zs ih =>
    obtain ⟨hm, he, hl⟩ := ih
    rw [pick]
    split
    · refine ⟨by simp, rfl, ?_⟩
      intro y hy
      change c z ≤ c y
      rcases List.mem_cons.mp hy with rfl | hy
      · have := hl y (by simp)
        omega
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      have := hl y (by simp [hy])
      omega
    · refine ⟨by simp only [List.mem_cons] at *; tauto, he, ?_⟩
      intro y hy
      by_cases h : y = z
      · subst y; omega
      apply hl
      simp only [List.mem_cons] at *
      tauto

def beam (c : α → Nat) (width : Nat) (xs : List α) :=
  (((xs.map fun x => (c x, x)).mergeSort (fun a b => a.1 ≤ b.1)).take width).map Prod.snd

omit [DecidableEq α] [Hashable α] in
theorem beam_subset (c : α → Nat) (w : Nat) (xs : List α) (y : α)
    (h : y ∈ beam c w xs) : y ∈ xs := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp (List.mem_of_mem_take ha))
  exact hx

def solve (c : α → Nat) (fs : List (α → α)) (x : α) (width : Option Nat := none) :=
  (pick c (states (width.elim id (beam c)) fs [x]) x).2

theorem solve_mem (c : α → Nat) (fs : List (α → α)) (x : α) (w : Option Nat) :
    Path fs x (solve c fs x w) := by
  have self (rs : List (α → α)) : Path rs x x := by
    induction rs with
    | nil => rfl
    | cons _ _ ih => exact .inl ih
  have ht : ∀ xs y, y ∈ w.elim id (beam c) xs → y ∈ xs := by
    cases w with
    | none => exact fun _ _ h => h
    | some n => exact beam_subset c n
  have h : solve c fs x w ∈ x :: states (w.elim id (beam c)) fs [x] := (pick_spec _ _ _).1
  rcases List.mem_cons.mp h with h | h
  · rw [h]; exact self fs
  · simpa using (complete _ _ _).mp (subset _ ht fs _ _ h)

theorem solve_le (c : α → Nat) (fs : List (α → α)) (x : α) (w : Option Nat) :
    c (solve c fs x w) ≤ c x :=
  (pick_spec c (states (w.elim id (beam c)) fs [x]) x).2.2 x (by simp)

theorem optimal (c : α → Nat) (fs : List (α → α)) (x y : α) (h : Path fs x y) :
    c (solve c fs x) ≤ c y :=
  (pick_spec c (states id fs [x]) x).2.2 y
    (List.mem_cons_of_mem _ ((complete _ _ _).mpr ⟨x, by simp, h⟩))

end SummonDB.DP

namespace SummonDB

theorem paths_eq (rs : List Rule) (x y : Plan) :
    DP.Path (rs.map Rule.apply) x y ↔ Reachable rs x y := by
  induction rs generalizing x <;> simp_all [DP.Path, Reachable]

def optimizeDP (c : Cost) (rs : List Rule) (x : Plan) (width : Option Nat := none) :=
  DP.solve c (rs.map Rule.apply) x width

theorem optimizeDP_sound (c : Cost) (rs : List Rule) (x : Plan) (w : Option Nat) :
    Equivalent (optimizeDP c rs x w) x := by
  obtain ⟨i, _, h⟩ := (covers rs x _).mp ((paths_eq rs x _).mp
    (DP.solve_mem c (rs.map Rule.apply) x w))
  unfold optimizeDP
  rw [← h]
  exact candidate_sound _ _ _

theorem dp_matches_perfect (c : Cost) (rs : List Rule) (x : Plan) :
    c (optimizeDP c rs x) = c (perfect c rs x) := by
  apply Nat.le_antisymm
  · exact DP.optimal _ _ _ _ ((paths_eq rs x _).mpr (bounded_reachable c rs x _))
  · exact perfect_optimal _ _ _ _ ((paths_eq rs x _).mp (DP.solve_mem _ _ _ _))

end SummonDB
