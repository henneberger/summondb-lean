import SummonDB.Rewrite.Pass

namespace SummonDB.DAG

/-- Apply one full deterministic round of checked passes in order. -/
def hepRound (rs : List Pass) (g : MultiRoot) : MultiRoot :=
  rs.foldl (fun acc r => MultiRoot.step r acc) g

theorem hepRound_nil (g : MultiRoot) : hepRound [] g = g := rfl

theorem hepRound_cons (r : Pass) (rs : List Pass) (g : MultiRoot) :
    hepRound (r :: rs) g = hepRound rs (MultiRoot.step r g) := rfl

theorem hepRound_append (rs₁ rs₂ : List Pass) (g : MultiRoot) :
    hepRound (rs₁ ++ rs₂) g = hepRound rs₂ (hepRound rs₁ g) := by
  simp [hepRound, List.foldl_append]

theorem hepRound_sound (rs : List Pass) (g : MultiRoot) (db : DB) :
    MultiRoot.eval db (hepRound rs g) = MultiRoot.eval db g := by
  induction rs generalizing g with
  | nil => rfl
  | cons r rs ih => rw [hepRound_cons, ih, MultiRoot.step_sound]

theorem hepRound_equivalent (rs : List Pass) (g : MultiRoot) :
    MultiRoot.Equivalent (hepRound rs g) g :=
  fun db => hepRound_sound rs g db

theorem hepRound_valid (rs : List Pass) (g : MultiRoot) (h : MultiRoot.valid g) :
    MultiRoot.valid (hepRound rs g) := by
  induction rs generalizing g with
  | nil => exact h
  | cons r rs ih => exact ih (MultiRoot.step r g) (MultiRoot.step_valid r g h)

/-- Reference fuelled HEP executing exactly `n` full rounds without early termination. -/
def hepFuel (rs : List Pass) (g : MultiRoot) : Nat → MultiRoot
  | 0 => g
  | n + 1 => hepRound rs (hepFuel rs g n)

theorem hepFuel_zero (rs : List Pass) (g : MultiRoot) :
    hepFuel rs g 0 = g := rfl

theorem hepFuel_succ (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hepFuel rs g (n + 1) = hepRound rs (hepFuel rs g n) := rfl

theorem hepFuel_round_comm (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hepFuel rs (hepRound rs g) n = hepRound rs (hepFuel rs g n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hepFuel_succ, ih, hepFuel_succ]

theorem hepFuel_succ_left (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hepFuel rs g (n + 1) = hepFuel rs (hepRound rs g) n :=
  (hepFuel_round_comm rs g n).symm

theorem hepFuel_add (rs : List Pass) (g : MultiRoot) (m n : Nat) :
    hepFuel rs g (m + n) = hepFuel rs (hepFuel rs g m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, hepFuel_succ, ih, hepFuel_succ]

theorem hepFuel_sound (rs : List Pass) (g : MultiRoot) (n : Nat) (db : DB) :
    MultiRoot.eval db (hepFuel rs g n) = MultiRoot.eval db g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hepFuel_succ, hepRound_sound, ih]

theorem hepFuel_equivalent (rs : List Pass) (g : MultiRoot) (n : Nat) :
    MultiRoot.Equivalent (hepFuel rs g n) g :=
  fun db => hepFuel_sound rs g n db

theorem hepFuel_valid (rs : List Pass) (g : MultiRoot) (n : Nat) (h : MultiRoot.valid g) :
    MultiRoot.valid (hepFuel rs g n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact hepRound_valid rs _ ih

/-- A graph `g` is a HEP fixed point for `rs` when one full round leaves it unchanged. -/
def IsHepFixedPoint (rs : List Pass) (g : MultiRoot) : Prop :=
  hepRound rs g = g

instance (rs : List Pass) (g : MultiRoot) : Decidable (IsHepFixedPoint rs g) :=
  inferInstanceAs (Decidable (hepRound rs g = g))

theorem hepFuel_fixed (rs : List Pass) (g : MultiRoot) (h : IsHepFixedPoint rs g) (n : Nat) :
    hepFuel rs g n = g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hepFuel_succ, ih, h]

theorem hepFuel_stable (rs : List Pass) (g : MultiRoot) {k m : Nat}
    (h : IsHepFixedPoint rs (hepFuel rs g k)) (hkm : k ≤ m) :
    hepFuel rs g m = hepFuel rs g k := by
  have hm : k + (m - k) = m := Nat.add_sub_of_le hkm
  rw [← hm, hepFuel_add, hepFuel_fixed rs _ h]

/-- Early-terminating HEP over identical full rounds, up to `n` rounds. -/
def hepFixedPoint (rs : List Pass) (g : MultiRoot) : Nat → MultiRoot
  | 0 => g
  | n + 1 =>
    let next := hepRound rs g
    if next = g then g else hepFixedPoint rs next n

theorem hepFixedPoint_zero (rs : List Pass) (g : MultiRoot) :
    hepFixedPoint rs g 0 = g := rfl

theorem hepFixedPoint_one (rs : List Pass) (g : MultiRoot) :
    hepFixedPoint rs g 1 = hepRound rs g := by
  simp only [hepFixedPoint]
  split
  · next h => exact h.symm
  · rfl

theorem hepFixedPoint_eq_hepFuel (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hepFixedPoint rs g n = hepFuel rs g n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [hepFixedPoint]
    split
    · next h => exact (hepFuel_fixed rs g h (n + 1)).symm
    · rw [ih, hepFuel_round_comm, hepFuel_succ]

theorem hepFixedPoint_sound (rs : List Pass) (g : MultiRoot) (n : Nat) (db : DB) :
    MultiRoot.eval db (hepFixedPoint rs g n) = MultiRoot.eval db g := by
  rw [hepFixedPoint_eq_hepFuel]
  exact hepFuel_sound rs g n db

theorem hepFixedPoint_equivalent (rs : List Pass) (g : MultiRoot) (n : Nat) :
    MultiRoot.Equivalent (hepFixedPoint rs g n) g :=
  fun db => hepFixedPoint_sound rs g n db

theorem hepFixedPoint_valid (rs : List Pass) (g : MultiRoot) (n : Nat) (h : MultiRoot.valid g) :
    MultiRoot.valid (hepFixedPoint rs g n) := by
  rw [hepFixedPoint_eq_hepFuel]
  exact hepFuel_valid rs g n h

theorem hepFixedPoint_fixed (rs : List Pass) (g : MultiRoot) (h : IsHepFixedPoint rs g) (n : Nat) :
    hepFixedPoint rs g n = g := by
  rw [hepFixedPoint_eq_hepFuel]
  exact hepFuel_fixed rs g h n

theorem hepFixedPoint_stable (rs : List Pass) (g : MultiRoot) {k m : Nat}
    (h : IsHepFixedPoint rs (hepFixedPoint rs g k)) (hkm : k ≤ m) :
    hepFixedPoint rs g m = hepFixedPoint rs g k := by
  simp only [hepFixedPoint_eq_hepFuel] at h ⊢
  exact hepFuel_stable rs g h hkm

theorem hepFixedPoint_idempotent (rs : List Pass) (g : MultiRoot) (n m : Nat)
    (h : IsHepFixedPoint rs (hepFixedPoint rs g n)) :
    hepFixedPoint rs (hepFixedPoint rs g n) m = hepFixedPoint rs g n :=
  hepFixedPoint_fixed rs _ h m

/-- Distinguishes observing a full-round fixed point from exhausting the round budget. -/
inductive HepStopReason where
  | fixedPoint
  | fuelExhausted
  deriving Repr, DecidableEq, Hashable

/-- Result of running early-terminating HEP with round accounting and termination status. -/
structure HepResult where
  graph : MultiRoot
  rounds : Nat
  reason : HepStopReason
  deriving Repr, DecidableEq

/-- Tail-recursive worker for `hepRun`. -/
def hepRunAux (rs : List Pass) (done : Nat) (g : MultiRoot) : Nat → HepResult
  | 0 => { graph := g, rounds := done, reason := .fuelExhausted }
  | n + 1 =>
    let next := hepRound rs g
    if next = g then
      { graph := g, rounds := done + 1, reason := .fixedPoint }
    else
      hepRunAux rs (done + 1) next n

/-- Execute HEP with early termination over identical full rounds, recording work and stop reason. -/
def hepRun (rs : List Pass) (g : MultiRoot) (fuel : Nat) : HepResult :=
  hepRunAux rs 0 g fuel

theorem hepRunAux_add (rs : List Pass) (done k : Nat) (g : MultiRoot) (fuel : Nat) :
    hepRunAux rs (done + k) g fuel =
      let res := hepRunAux rs done g fuel
      { res with rounds := res.rounds + k } := by
  induction fuel generalizing done g with
  | zero => rfl
  | succ n ih =>
    simp only [hepRunAux]
    split
    · simp only [Nat.add_right_comm]
    · have h1 : done + k + 1 = (done + 1) + k := by omega
      rw [h1]
      exact ih (done + 1) (hepRound rs g)

theorem hepRun_zero (rs : List Pass) (g : MultiRoot) :
    hepRun rs g 0 = { graph := g, rounds := 0, reason := .fuelExhausted } := rfl

theorem hepRun_succ (rs : List Pass) (g : MultiRoot) (n : Nat) :
    hepRun rs g (n + 1) =
      if hepRound rs g = g then
        { graph := g, rounds := 1, reason := .fixedPoint }
      else
        { hepRun rs (hepRound rs g) n with rounds := (hepRun rs (hepRound rs g) n).rounds + 1 } := by
  simp only [hepRun, hepRunAux]
  split
  · rfl
  · simpa using hepRunAux_add rs 0 1 (hepRound rs g) n

theorem hepRun_graph_eq_hepFixedPoint (rs : List Pass) (g : MultiRoot) (fuel : Nat) :
    (hepRun rs g fuel).graph = hepFixedPoint rs g fuel := by
  induction fuel generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [hepRun_succ, hepFixedPoint]
    by_cases h : hepRound rs g = g
    · simp [h]
    · simp [h, ih]

theorem hepRun_graph_eq_hepFuel (rs : List Pass) (g : MultiRoot) (fuel : Nat) :
    (hepRun rs g fuel).graph = hepFuel rs g fuel :=
  (hepRun_graph_eq_hepFixedPoint rs g fuel).trans (hepFixedPoint_eq_hepFuel rs g fuel)

theorem hepRun_graph_eq_rounds (rs : List Pass) (g : MultiRoot) (fuel : Nat) :
    (hepRun rs g fuel).graph = hepFuel rs g (hepRun rs g fuel).rounds := by
  induction fuel generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [hepRun_succ]
    by_cases h : hepRound rs g = g
    · simp [h, hepFuel_succ, hepFuel_zero]
    · simp only [if_neg h, hepFuel_succ_left]
      exact ih (hepRound rs g)

theorem hepRun_sound (rs : List Pass) (g : MultiRoot) (fuel : Nat) (db : DB) :
    MultiRoot.eval db (hepRun rs g fuel).graph = MultiRoot.eval db g := by
  rw [hepRun_graph_eq_hepFuel]
  exact hepFuel_sound rs g fuel db

theorem hepRun_equivalent (rs : List Pass) (g : MultiRoot) (fuel : Nat) :
    MultiRoot.Equivalent (hepRun rs g fuel).graph g :=
  fun db => hepRun_sound rs g fuel db

theorem hepRun_valid (rs : List Pass) (g : MultiRoot) (fuel : Nat) (h : MultiRoot.valid g) :
    MultiRoot.valid (hepRun rs g fuel).graph := by
  rw [hepRun_graph_eq_hepFuel]
  exact hepFuel_valid rs g fuel h

theorem hepRun_rounds_le (rs : List Pass) (g : MultiRoot) (fuel : Nat) :
    (hepRun rs g fuel).rounds ≤ fuel := by
  induction fuel generalizing g with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [hepRun_succ]
    by_cases h : hepRound rs g = g
    · simp [h]
    · simp only [if_neg h]
      exact Nat.succ_le_succ (ih (hepRound rs g))

theorem hepRun_fixedPoint_spec (rs : List Pass) (g : MultiRoot) (fuel : Nat)
    (h : (hepRun rs g fuel).reason = .fixedPoint) :
    IsHepFixedPoint rs (hepRun rs g fuel).graph ∧
      1 ≤ (hepRun rs g fuel).rounds ∧
      (hepRun rs g fuel).graph = hepFuel rs g ((hepRun rs g fuel).rounds - 1) := by
  induction fuel generalizing g with
  | zero => cases h
  | succ n ih =>
    rw [hepRun_succ] at h ⊢
    by_cases hfp : hepRound rs g = g
    · simp [hfp, IsHepFixedPoint, hepFuel_zero]
    · simp only [if_neg hfp] at h ⊢
      obtain ⟨hfp', hpos, hprev⟩ := ih (hepRound rs g) h
      refine ⟨hfp', by omega, ?_⟩
      have hsub : (hepRun rs (hepRound rs g) n).rounds + 1 - 1 =
          ((hepRun rs (hepRound rs g) n).rounds - 1) + 1 := by omega
      rw [hsub, hepFuel_succ_left]
      exact hprev

theorem hepRun_fixedPoint_stable (rs : List Pass) (g : MultiRoot) (fuel : Nat)
    (h : (hepRun rs g fuel).reason = .fixedPoint) (k : Nat) :
    hepFixedPoint rs (hepRun rs g fuel).graph k = (hepRun rs g fuel).graph :=
  hepFixedPoint_fixed rs _ (hepRun_fixedPoint_spec rs g fuel h).1 k

theorem hepRun_fixedPoint_extra_fuel (rs : List Pass) (g : MultiRoot) (fuel m : Nat)
    (h : (hepRun rs g fuel).reason = .fixedPoint)
    (hm : (hepRun rs g fuel).rounds ≤ m) :
    hepRun rs g m = hepRun rs g fuel := by
  induction fuel generalizing g m with
  | zero => cases h
  | succ n ih =>
    rw [hepRun_succ] at h hm ⊢
    by_cases hfp : hepRound rs g = g
    · simp only [if_pos hfp] at hm ⊢
      cases m with
      | zero => omega
      | succ m' =>
        rw [hepRun_succ]
        simp [hfp]
    · simp only [if_neg hfp] at h hm ⊢
      cases m with
      | zero => omega
      | succ m' =>
        rw [hepRun_succ]
        simp only [if_neg hfp]
        have hsub := ih (hepRound rs g) m' h (by omega)
        rw [hsub]

theorem hepRun_fixedPoint_minimal (rs : List Pass) (g : MultiRoot) (fuel : Nat)
    (h : (hepRun rs g fuel).reason = .fixedPoint) :
    ∀ j < (hepRun rs g fuel).rounds - 1, ¬ IsHepFixedPoint rs (hepFuel rs g j) := by
  induction fuel generalizing g with
  | zero => cases h
  | succ n ih =>
    rw [hepRun_succ] at h ⊢
    by_cases hfp : hepRound rs g = g
    · simp [hfp]
    · simp only [if_neg hfp] at h ⊢
      intro j hj
      cases j with
      | zero => exact hfp
      | succ j' =>
        have hpos := (hepRun_fixedPoint_spec rs (hepRound rs g) n h).2.1
        rw [hepFuel_succ_left]
        exact ih (hepRound rs g) h j' (by omega)

theorem hepRun_fuelExhausted_spec (rs : List Pass) (g : MultiRoot) (fuel : Nat)
    (h : (hepRun rs g fuel).reason = .fuelExhausted) :
    (hepRun rs g fuel).rounds = fuel ∧
      ∀ i < fuel, ¬ IsHepFixedPoint rs (hepFuel rs g i) := by
  induction fuel generalizing g with
  | zero =>
    refine ⟨rfl, fun i hi => by omega⟩
  | succ n ih =>
    rw [hepRun_succ] at h ⊢
    by_cases hfp : hepRound rs g = g
    · simp [hfp] at h
    · simp only [if_neg hfp] at h ⊢
      obtain ⟨hr, hall⟩ := ih (hepRound rs g) h
      refine ⟨by omega, ?_⟩
      intro i hi
      cases i with
      | zero => exact hfp
      | succ i' =>
        rw [hepFuel_succ_left]
        exact hall i' (by omega)

theorem hepRun_reason_fixedPoint_iff (rs : List Pass) (g : MultiRoot) (fuel : Nat) :
    (hepRun rs g fuel).reason = .fixedPoint ↔
      ∃ k < fuel, IsHepFixedPoint rs (hepFuel rs g k) := by
  constructor
  · intro h
    obtain ⟨hfp, hpos, hprev⟩ := hepRun_fixedPoint_spec rs g fuel h
    have hle := hepRun_rounds_le rs g fuel
    refine ⟨(hepRun rs g fuel).rounds - 1, by omega, ?_⟩
    rw [← hprev]
    exact hfp
  · rintro ⟨k, hk, hfp⟩
    cases h : (hepRun rs g fuel).reason with
    | fixedPoint => rfl
    | fuelExhausted =>
      exact False.elim ((hepRun_fuelExhausted_spec rs g fuel h).2 k hk hfp)

theorem hepRun_fixed_input (rs : List Pass) (g : MultiRoot) (h : IsHepFixedPoint rs g) (n : Nat) :
    hepRun rs g (n + 1) = { graph := g, rounds := 1, reason := .fixedPoint } := by
  rw [hepRun_succ]
  simp [IsHepFixedPoint] at h
  simp [h]

end SummonDB.DAG
