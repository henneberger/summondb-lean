import SummonDB.Search.Exploration.Budget

namespace SummonDB.DP

variable {α : Type}

/-! ### Safe dominance over remaining finite-choice schedules -/

/-- State `d` safely dominates state `s` along remaining schedule `rem` if every completion
    reachable from `s` is matched or beaten in cost by some completion reachable from `d`. -/
def Dominates (c : α → Nat) (rem : List (α → List α)) (d s : α) : Prop :=
  ∀ y, Reaches rem s y → ∃ z, Reaches rem d z ∧ c z ≤ c y

namespace Dominates

theorem refl (c : α → Nat) (rem : List (α → List α)) (x : α) :
    Dominates c rem x x :=
  fun y hy => ⟨y, hy, le_rfl⟩

theorem trans {c : α → Nat} {rem : List (α → List α)} {a b d : α}
    (hab : Dominates c rem a b) (hbd : Dominates c rem b d) :
    Dominates c rem a d := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hbd y hy
  obtain ⟨w, hw, hwz⟩ := hab z hz
  exact ⟨w, hw, Nat.le_trans hwz hzy⟩

theorem of_key_eq {κ : Type} (m : MemoKey α κ) (c : α → Nat) (rem : List (α → List α))
    {d s : α} (h : m.key d = m.key s) : Dominates c rem d s := by
  rw [m.injective h]
  exact refl c rem s

theorem of_nil (c : α → Nat) {d s : α} :
    Dominates c [] d s ↔ c d ≤ c s := by
  constructor
  · intro h
    obtain ⟨z, hz, hle⟩ := h s rfl
    change z = d at hz
    subst z
    exact hle
  · intro h y hy
    change y = s at hy
    subst y
    exact ⟨d, rfl, h⟩

/-- Admissible lower-bound dominance: if `c d ≤ lb rem s`, then `d` safely dominates `s`
    along `rem` because `d` is already reachable via `Reaches.refl`. -/
theorem of_admissible {c : α → Nat} {lb : ChoiceBound α}
    (hadm : AdmissibleChoiceBound c lb) {rem : List (α → List α)} {d s : α}
    (hle : c d ≤ lb rem s) : Dominates c rem d s := by
  intro y hy
  exact ⟨d, Reaches.refl rem d, Nat.le_trans hle (hadm rem s y hy)⟩

end Dominates

/-! ### Frontier dominance pruning -/

private def dominancePruneAux (dom : α → α → Bool) :
    List α → List α → List α → List α × List α
  | [], keptRev, prunedRev => (keptRev.reverse, prunedRev.reverse)
  | s :: ss, keptRev, prunedRev =>
    if keptRev.any (fun d => dom d s) then
      dominancePruneAux dom ss keptRev (s :: prunedRev)
    else
      dominancePruneAux dom ss (s :: keptRev) prunedRev

/-- Partition a frontier into `(kept, pruned)` by discarding any state dominated by an
    earlier kept state under `dom`. -/
def dominancePrune (dom : α → α → Bool) (xs : List α) : List α × List α :=
  dominancePruneAux dom xs [] []

private theorem dominancePruneAux_spec (dom : α → α → Bool)
    (xs keptRev prunedRev : List α)
    (hdom : ∀ s ∈ prunedRev, ∃ d ∈ keptRev, dom d s = true) :
    let res := dominancePruneAux dom xs keptRev prunedRev
    (∀ a, a ∈ res.1 ∨ a ∈ res.2 ↔ a ∈ xs ∨ a ∈ keptRev ∨ a ∈ prunedRev) ∧
    res.1.length + res.2.length = xs.length + keptRev.length + prunedRev.length ∧
    (∀ s ∈ res.2, ∃ d ∈ res.1, dom d s = true) ∧
    (∀ a ∈ keptRev, a ∈ res.1) := by
  induction xs generalizing keptRev prunedRev with
  | nil =>
    simp only [dominancePruneAux, List.mem_reverse, List.length_reverse, List.length_nil,
      List.not_mem_nil, false_or, Nat.zero_add, iff_self, implies_true, true_and]
    exact ⟨hdom, fun _ h => h⟩
  | cons s ss ih =>
    simp only [dominancePruneAux]
    split
    · next h =>
      obtain ⟨d, hd, hds⟩ := List.any_eq_true.mp h
      have hdom' : ∀ u ∈ s :: prunedRev, ∃ k ∈ keptRev, dom k u = true := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨d, hd, hds⟩
        · exact hdom u hu
      have hrec := ih keptRev (s :: prunedRev) hdom'
      refine ⟨fun a => ?_, ?_, hrec.2.2.1, hrec.2.2.2⟩
      · rw [hrec.1 a]
        simp only [List.mem_cons]
        tauto
      · rw [hrec.2.1]
        simp only [List.length_cons]
        omega
    · next _ =>
      have hdom' : ∀ u ∈ prunedRev, ∃ k ∈ s :: keptRev, dom k u = true := by
        intro u hu
        obtain ⟨d, hd, hdu⟩ := hdom u hu
        exact ⟨d, List.mem_cons_of_mem _ hd, hdu⟩
      have hrec := ih (s :: keptRev) prunedRev hdom'
      refine ⟨fun a => ?_, ?_, hrec.2.2.1, fun a ha => hrec.2.2.2 a (List.mem_cons_of_mem _ ha)⟩
      · rw [hrec.1 a]
        simp only [List.mem_cons]
        tauto
      · rw [hrec.2.1]
        simp only [List.length_cons]
        omega

private theorem dominancePruneAux_kept_subset (dom : α → α → Bool)
    (xs keptRev prunedRev : List α) {a : α}
    (ha : a ∈ (dominancePruneAux dom xs keptRev prunedRev).1) :
    a ∈ xs ∨ a ∈ keptRev := by
  induction xs generalizing keptRev prunedRev with
  | nil =>
    simp only [dominancePruneAux, List.mem_reverse] at ha
    exact .inr ha
  | cons s ss ih =>
    simp only [dominancePruneAux] at ha
    split at ha
    · rcases ih keptRev (s :: prunedRev) ha with h1 | h2
      · exact .inl (List.mem_cons_of_mem _ h1)
      · exact .inr h2
    · rcases ih (s :: keptRev) prunedRev ha with h1 | h2
      · exact .inl (List.mem_cons_of_mem _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact .inl List.mem_cons_self
        · exact .inr h2

private theorem dominancePruneAux_kept_nodup (dom : α → α → Bool)
    (xs keptRev prunedRev : List α)
    (hxs : xs.Nodup) (hk : keptRev.Nodup) (hdisj : ∀ a ∈ xs, a ∉ keptRev) :
    (dominancePruneAux dom xs keptRev prunedRev).1.Nodup := by
  induction xs generalizing keptRev prunedRev with
  | nil =>
    simp only [dominancePruneAux, List.nodup_reverse]
    exact hk
  | cons s ss ih =>
    obtain ⟨hs_ss, hss⟩ := List.nodup_cons.mp hxs
    simp only [dominancePruneAux]
    split
    · exact ih keptRev (s :: prunedRev) hss hk (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))
    · apply ih (s :: keptRev) prunedRev hss
      · exact List.nodup_cons.mpr ⟨hdisj s List.mem_cons_self, hk⟩
      · intro a ha hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hs_ss ha
        · exact hdisj a (List.mem_cons_of_mem _ ha) hmem

theorem dominancePrune_mem_iff (dom : α → α → Bool) (xs : List α) (a : α) :
    a ∈ (dominancePrune dom xs).1 ∨ a ∈ (dominancePrune dom xs).2 ↔ a ∈ xs := by
  simpa [dominancePrune] using
    (dominancePruneAux_spec dom xs [] [] (by simp)).1 a

theorem dominancePrune_length (dom : α → α → Bool) (xs : List α) :
    (dominancePrune dom xs).1.length + (dominancePrune dom xs).2.length = xs.length := by
  simpa [dominancePrune] using
    (dominancePruneAux_spec dom xs [] [] (by simp)).2.1

theorem dominancePrune_kept_subset (dom : α → α → Bool) (xs : List α) {a : α}
    (ha : a ∈ (dominancePrune dom xs).1) : a ∈ xs := by
  simpa using dominancePruneAux_kept_subset dom xs [] [] ha

theorem dominancePrune_kept_nodup (dom : α → α → Bool) {xs : List α} (h : xs.Nodup) :
    (dominancePrune dom xs).1.Nodup :=
  dominancePruneAux_kept_nodup dom xs [] [] h List.nodup_nil (by simp)

theorem dominancePrune_pruned_dominated (dom : α → α → Bool) (xs : List α) :
    ∀ s ∈ (dominancePrune dom xs).2, ∃ d ∈ (dominancePrune dom xs).1, dom d s = true :=
  (dominancePruneAux_spec dom xs [] [] (by simp)).2.2.1

/-- Safe dominance pruning preserves the optimal reachable cost over `rem`: every completion `y`
    reachable from any state in `xs` is matched or beaten by a completion reachable from a kept state. -/
theorem dominancePrune_preserves_opt (c : α → Nat) (rem : List (α → List α))
    (dom : α → α → Bool)
    (hsound : ∀ d s, dom d s = true → Dominates c rem d s)
    (xs : List α) {x y : α} (hx : x ∈ xs) (hp : Reaches rem x y) :
    ∃ d ∈ (dominancePrune dom xs).1, ∃ z, Reaches rem d z ∧ c z ≤ c y := by
  rcases (dominancePrune_mem_iff dom xs x).mpr hx with hkept | hpruned
  · exact ⟨x, hkept, y, hp, le_rfl⟩
  · obtain ⟨d, hd, hdom⟩ := dominancePrune_pruned_dominated dom xs x hpruned
    obtain ⟨z, hz, hle⟩ := hsound d x hdom y hp
    exact ⟨d, hd, z, hz, hle⟩

/-! ### Branch-and-bound lower-bound pruned finite-choice search -/

section BranchAndBound

variable [DecidableEq α] [Hashable α]

/-- Branch-and-bound exploration kernel with admissible lower-bound pruning against a live
    reachable incumbent `(incCost, incPlan)` and optional beam width `width`. -/
def tracePruned (c : α → Nat) (width : Option Nat) (lb : Option (ChoiceBound α)) :
    Nat → List (α → List α) → List α → Nat × α →
      (Nat × α) × List α × List StepMetrics × BranchBound × Nat
  | _, [], xs, inc => (inc, xs, [], .noneDropped, 0)
  | 0, f :: fs, xs, inc =>
    let remBound := evalPendingBound lb (f :: fs) xs
    (inc, xs, [], remBound, (f :: fs).length)
  | k + 1, f :: fs, xs, inc =>
    let expansion := expandChoices f xs
    let deduped := expansion.1
    let best := pick c deduped inc.2
    let nextInc := if best.1 < inc.1 then best else inc
    let splitLB := match lb with
      | none => (deduped, [])
      | some bound => admissiblePrune bound nextInc.1 fs deduped
    let promising := splitLB.1
    let splitBeam := partitionBeam c width promising
    let kept := splitBeam.1
    let beamDrop := splitBeam.2
    let exact := beamDrop.isEmpty
    let m : StepMetrics := {
      inputStates := xs.length
      generatedCandidates := expansion.2
      dedupedStates := deduped.length
      memoHits := xs.length + expansion.2 - deduped.length
      keptStates := kept.length
      droppedStates := deduped.length - kept.length
      scoreCalls := deduped.length + width.elim 0 (fun _ => promising.length)
      exact := exact
    }
    let stepBound := evalStepBound lb exact fs beamDrop
    let res := tracePruned c width lb k fs kept nextInc
    (res.1, res.2.1, m :: res.2.2.1, stepBound.meet res.2.2.2.1, res.2.2.2.2)

/-- Run up to `maxSteps` stages of branch-and-bound finite-choice search. When `lb` is admissible,
    states with `incumbent ≤ lb rem s` are safely pruned without losing optimality or lowering the
    certified bound. -/
def choosePruned (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat := none) (maxSteps : Nat := fs.length)
    (lb : Option (ChoiceBound α) := none) : RunResult α :=
  let res := tracePruned c width lb maxSteps fs [x] (c x, x)
  {
    plan := res.1.2
    cost := res.1.1
    frontier := res.2.1
    certificate := Certificate.ofTrace width 1 res.1.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
  }

private theorem tracePruned_inc_spec (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α)
    (inc : Nat × α) (hinc : inc.1 = c inc.2) :
    let res := tracePruned c width lb k fs xs inc
    res.1.1 = c res.1.2 ∧
    res.1.1 ≤ inc.1 ∧
    (res.1.2 = inc.2 ∨ ∃ a ∈ xs, Reaches fs a res.1.2) := by
  induction k generalizing fs xs inc with
  | zero =>
    cases fs <;> exact ⟨hinc, le_rfl, .inl rfl⟩
  | succ k ih =>
    cases fs with
    | nil => exact ⟨hinc, le_rfl, .inl rfl⟩
    | cons f fs =>
      simp only [tracePruned]
      let deduped := (expandChoices f xs).1
      let best := pick c deduped inc.2
      have hbest := pick_spec c deduped inc.2
      let nextInc := if best.1 < inc.1 then best else inc
      have hnext_eq : nextInc.1 = c nextInc.2 := by
        dsimp only [nextInc]
        split
        · exact hbest.2.1
        · exact hinc
      have hnext_le : nextInc.1 ≤ inc.1 := by
        dsimp only [nextInc]
        split <;> omega
      have hnext_reach : nextInc.2 = inc.2 ∨ ∃ a ∈ xs, Reaches (f :: fs) a nextInc.2 := by
        dsimp only [nextInc]
        split
        · rcases List.mem_cons.mp hbest.1 with heq | hmem
          · exact .inl heq
          · rcases (expandChoices_mem f xs _).mp hmem with hxs | ⟨a, ha, hfa⟩
            · exact .inr ⟨best.2, hxs, .inl (Reaches.refl fs _)⟩
            · exact .inr ⟨a, ha, .inr ⟨best.2, hfa, Reaches.refl fs _⟩⟩
        · exact .inl rfl
      let promising := (match lb with
        | none => (deduped, [])
        | some bound => admissiblePrune bound nextInc.1 fs deduped).1
      let kept := (partitionBeam c width promising).1
      have hrec := ih fs kept nextInc hnext_eq
      refine ⟨hrec.1, Nat.le_trans hrec.2.1 hnext_le, ?_⟩
      rcases hrec.2.2 with heq | ⟨s, hs, hpath⟩
      · rw [heq]; exact hnext_reach
      · have hs_prom : s ∈ promising := by
          cases width with
          | none => exact hs
          | some w => exact beam_subset c w _ s hs
        have hs_dedup : s ∈ deduped := by
          cases lb with
          | none => exact hs_prom
          | some bound => exact ((admissiblePrune_mem_iff bound nextInc.1 fs deduped s).1.mp hs_prom).1
        rcases (expandChoices_mem f xs s).mp hs_dedup with hxs | ⟨a, ha, hfa⟩
        · exact .inr ⟨s, hxs, .inl hpath⟩
        · exact .inr ⟨a, ha, .inr ⟨s, hfa, hpath⟩⟩

/-- Incumbent reachability on completion or interruption: `choosePruned` always returns a
    reachable state along `fs`. -/
theorem choosePruned_mem (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    Reaches fs x (choosePruned c fs x width k lb).plan := by
  have h := (tracePruned_inc_spec c width lb k fs [x] (c x, x) rfl).2.2
  rcases h with heq | ⟨a, ha, hp⟩
  · change (tracePruned c width lb k fs [x] (c x, x)).1.2 = x at heq
    unfold choosePruned
    dsimp only
    rw [heq]
    exact Reaches.refl fs x
  · cases List.mem_singleton.mp ha
    exact hp

theorem choosePruned_cost (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePruned c fs x width k lb).cost = c (choosePruned c fs x width k lb).plan :=
  (tracePruned_inc_spec c width lb k fs [x] (c x, x) rfl).1

theorem choosePruned_le_input (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    (choosePruned c fs x width k lb).cost ≤ c x :=
  (tracePruned_inc_spec c width lb k fs [x] (c x, x) rfl).2.1

private theorem tracePruned_bound_sound (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α))
    (hlb : ∀ bound, lb = some bound → AdmissibleChoiceBound c bound)
    (k : Nat) (fs : List (α → List α)) (xs : List α) (inc : Nat × α)
    (hinc : inc.1 = c inc.2) (hcov : ∀ a ∈ xs, inc.1 ≤ c a)
    {x y : α} (hx : x ∈ xs) (hp : Reaches fs x y) :
    let res := tracePruned c width lb k fs xs inc
    res.1.1 ≤ c y ∨ BranchBound.Le res.2.2.2.1 (.atLeast (c y)) := by
  induction k generalizing fs xs inc x with
  | zero =>
    cases fs with
    | nil =>
      change y = x at hp
      subst y
      exact .inl (hcov x hx)
    | cons f fs =>
      right
      simp only [tracePruned, evalPendingBound]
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
      exact .inl (hcov x hx)
    | cons f fs =>
      simp only [tracePruned]
      let deduped := (expandChoices f xs).1
      let best := pick c deduped inc.2
      have hbest := pick_spec c deduped inc.2
      let nextInc := if best.1 < inc.1 then best else inc
      have hnext_eq : nextInc.1 = c nextInc.2 := by
        dsimp only [nextInc]
        split
        · exact hbest.2.1
        · exact hinc
      have hnext_cov_dedup : ∀ a ∈ deduped, nextInc.1 ≤ c a := by
        intro a ha
        have hba : best.1 ≤ c a := by
          rw [hbest.2.1]
          exact hbest.2.2 a (List.mem_cons_of_mem _ ha)
        dsimp only [nextInc]
        split <;> omega
      have hnext_cov_kept : ∀ a ∈ (partitionBeam c width (match lb with
            | none => (deduped, [])
            | some bound => admissiblePrune bound nextInc.1 fs deduped).1).1,
            nextInc.1 ≤ c a := by
        intro a ha
        have ha_prom : a ∈ (match lb with
            | none => (deduped, [])
            | some bound => admissiblePrune bound nextInc.1 fs deduped).1 := by
          cases width with
          | none => exact ha
          | some w => exact beam_subset c w _ a ha
        have ha_dedup : a ∈ deduped := by
          cases lb with
          | none => exact ha_prom
          | some bound => exact ((admissiblePrune_mem_iff bound nextInc.1 fs deduped a).1.mp ha_prom).1
        exact hnext_cov_dedup a ha_dedup
      have hstep : ∃ s ∈ deduped, Reaches fs s y := by
        rcases hp with skip | ⟨z, hz, path⟩
        · exact ⟨x, (expandChoices_mem f xs x).mpr (.inl hx), skip⟩
        · exact ⟨z, (expandChoices_mem f xs z).mpr (.inr ⟨x, hx, hz⟩), path⟩
      obtain ⟨s, hs_dedup, hs_path⟩ := hstep
      have hprom_or_pruned :
          s ∈ (match lb with
            | none => (deduped, [])
            | some bound => admissiblePrune bound nextInc.1 fs deduped).1 ∨
          nextInc.1 ≤ c y := by
        cases h : lb with
        | none => exact .inl hs_dedup
        | some bound =>
          by_cases hlt : bound fs s < nextInc.1
          · exact .inl ((admissiblePrune_mem_iff bound nextInc.1 fs deduped s).1.mpr ⟨hs_dedup, hlt⟩)
          · right
            have hadm : bound fs s ≤ c y := hlb bound h fs s y hs_path
            omega
      rcases hprom_or_pruned with hs_prom | hpruned_le
      · cases width with
        | none =>
          have hs_kept : s ∈ (partitionBeam c none (match lb with
              | none => (deduped, [])
              | some bound => admissiblePrune bound nextInc.1 fs deduped).1).1 := hs_prom
          rcases ih fs _ nextInc hnext_eq hnext_cov_kept hs_kept hs_path with hle | hbb
          · exact .inl hle
          · exact .inr (BranchBound.Le.trans (BranchBound.meet_le_right_rel _ _) hbb)
        | some w =>
          rcases beam_or_dropped c w _ s hs_prom with hs_kept | hs_drop
          · rcases ih fs _ nextInc hnext_eq hnext_cov_kept hs_kept hs_path with hle | hbb
            · exact .inl hle
            · exact .inr (BranchBound.Le.trans (BranchBound.meet_le_right_rel _ _) hbb)
          · right
            have hne : (beamDropped c w (match lb with
                | none => (deduped, [])
                | some bound => admissiblePrune bound nextInc.1 fs deduped).1).isEmpty = false := by
              rw [List.isEmpty_eq_false_iff_exists_mem]
              exact ⟨s, hs_drop⟩
            cases h : lb with
            | none =>
              have hne' : (beamDropped c w (expandChoices f xs).1).isEmpty = false := by
                simpa [h, deduped] using hne
              simp [partitionBeam, evalStepBound, hne', BranchBound.meet_unknown_left, BranchBound.Le]
            | some bound =>
              have hne' : (beamDropped c w (admissiblePrune bound nextInc.1 fs deduped).1).isEmpty = false := by
                simpa [h] using hne
              have hs_drop' : s ∈ beamDropped c w (admissiblePrune bound nextInc.1 fs deduped).1 := by
                simpa [h] using hs_drop
              have hadm : BranchBound.Le (.atLeast (bound fs s)) (.atLeast (c y)) :=
                hlb bound h fs s y hs_path
              have hdrop_le : BranchBound.Le
                  ((beamDropped c w (admissiblePrune bound nextInc.1 fs deduped).1).foldl
                    (fun b u => b.meet (.atLeast (bound fs u))) .noneDropped)
                  (.atLeast (c y)) :=
                BranchBound.Le.trans
                  (BranchBound.foldl_meet_le_of_mem (bound fs) _ .noneDropped hs_drop') hadm
              simp only [partitionBeam, Option.elim_some, evalStepBound]
              change BranchBound.Le
                ((if (beamDropped c w (admissiblePrune bound nextInc.1 fs deduped).1).isEmpty = true
                  then BranchBound.noneDropped
                  else (beamDropped c w (admissiblePrune bound nextInc.1 fs deduped).1).foldl
                    (fun b u => b.meet (.atLeast (bound fs u))) .noneDropped).meet _)
                (.atLeast (c y))
              rw [hne', if_neg Bool.false_ne_true]
              exact BranchBound.Le.trans (BranchBound.meet_le_left_rel _ _) hdrop_le
      · left
        have htail := (tracePruned_inc_spec c width lb k fs
          (partitionBeam c width (match lb with
            | none => (deduped, [])
            | some bound => admissiblePrune bound nextInc.1 fs deduped).1).1
          nextInc hnext_eq).2.1
        exact Nat.le_trans htail hpruned_le

/-- Soundness of certified lower bounds for branch-and-bound pruned search `choosePruned`,
    even under interruption or beam trimming. -/
theorem choosePruned_lowerBound_sound (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α))
    (hlb : ∀ bound, lb = some bound → AdmissibleChoiceBound c bound)
    {lo : Nat} (hlo : (choosePruned c fs x width k lb).certificate.lowerBound = some lo) :
    ∀ y, Reaches fs x y → lo ≤ c y := by
  intro y hp
  have hlo' : (tracePruned c width lb k fs [x] (c x, x)).2.2.2.1.toLowerBound
      (tracePruned c width lb k fs [x] (c x, x)).1.1 = some lo := hlo
  have hcov : ∀ a ∈ ([x] : List α), (c x, x).1 ≤ c a := by
    intro a ha; cases List.mem_singleton.mp ha; exact le_rfl
  rcases tracePruned_bound_sound c width lb hlb k fs [x] (c x, x) rfl hcov
      List.mem_cons_self hp with hinc | hbb
  · exact Nat.le_trans (BranchBound.toLowerBound_le_incumbent hlo') hinc
  · exact BranchBound.toLowerBound_le_of_le hlo' hbb

private theorem tracePruned_complete_branchBound (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α)
    (inc : Nat × α)
    (hrem : (tracePruned c width lb k fs xs inc).2.2.2.2 = 0)
    (hex : (tracePruned c width lb k fs xs inc).2.2.1.all StepMetrics.exact = true) :
    (tracePruned c width lb k fs xs inc).2.2.2.1 = .noneDropped := by
  induction k generalizing fs xs inc with
  | zero =>
    cases fs with
    | nil => rfl
    | cons f fs => simp [tracePruned] at hrem
  | succ k ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simp only [tracePruned, evalStepBound, partitionBeam, List.all_cons, Bool.and_eq_true] at hex hrem ⊢
      obtain ⟨h0, hrest⟩ := hex
      rw [if_pos h0, BranchBound.meet_noneDropped_left]
      exact ih fs _ _ hrem hrest

/-- Complete branch-and-bound search with an admissible lower bound is globally optimal over
    all finite reachable states, even when dominated branches were pruned by `admissiblePrune`. -/
theorem choosePruned_complete_optimal (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α))
    (hlb : ∀ bound, lb = some bound → AdmissibleChoiceBound c bound)
    (hc : (choosePruned c fs x width k lb).certificate.complete = true) :
    ∀ y, Reaches fs x y → (choosePruned c fs x width k lb).cost ≤ c y := by
  unfold choosePruned Certificate.ofTrace at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hbb := tracePruned_complete_branchBound c width lb k fs [x] (c x, x) hc.1 hc.2
  have hlo : (choosePruned c fs x width k lb).certificate.lowerBound =
      some (choosePruned c fs x width k lb).cost := by
    unfold choosePruned Certificate.ofTrace
    simp [hbb, BranchBound.toLowerBound]
  exact choosePruned_lowerBound_sound c fs x width k lb hlb hlo

private theorem tracePruned_exact_complete (c : α → Nat) (lb : Option (ChoiceBound α))
    (k : Nat) (fs : List (α → List α)) (xs : List α) (inc : Nat × α) (hk : fs.length ≤ k) :
    (tracePruned c none lb k fs xs inc).2.2.2.2 = 0 ∧
    (tracePruned c none lb k fs xs inc).2.2.1.all StepMetrics.exact = true := by
  induction fs generalizing k xs inc with
  | nil =>
    cases k <;> exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [tracePruned, partitionBeam, Option.elim_none, List.isEmpty_nil,
        List.all_cons, Bool.and_eq_true, true_and]
      exact ih k _ _ (by omega)

/-- Unbounded branch-and-bound search (`width = none`, `fs.length ≤ k`) with an admissible
    lower bound is always complete and globally optimal over `Reaches fs x`. -/
theorem choosePruned_exact_optimal (c : α → Nat) (fs : List (α → List α)) (x : α)
    (k : Nat) (hk : fs.length ≤ k) (lb : Option (ChoiceBound α))
    (hlb : ∀ bound, lb = some bound → AdmissibleChoiceBound c bound) :
    (choosePruned c fs x none k lb).certificate.complete = true ∧
    ∀ y, Reaches fs x y → (choosePruned c fs x none k lb).cost ≤ c y := by
  have h := tracePruned_exact_complete c lb k fs [x] (c x, x) hk
  have hc : (choosePruned c fs x none k lb).certificate.complete = true := by
    unfold choosePruned Certificate.ofTrace
    simp [h.1, h.2]
  exact ⟨hc, choosePruned_complete_optimal c fs x none k lb hlb hc⟩

private theorem tracePruned_step_conservation_aux (c : α → Nat) (width : Option Nat)
    (lb : Option (ChoiceBound α)) (k : Nat) (fs : List (α → List α)) (xs : List α)
    (inc : Nat × α) :
    ∀ m ∈ (tracePruned c width lb k fs xs inc).2.2.1,
      m.dedupedStates + m.memoHits = m.inputStates + m.generatedCandidates ∧
      m.keptStates + m.droppedStates = m.dedupedStates ∧
      m.inputStates + m.generatedCandidates = m.keptStates + m.droppedStates + m.memoHits := by
  induction k generalizing fs xs inc with
  | zero =>
    cases fs <;> simp [tracePruned]
  | succ k ih =>
    cases fs with
    | nil => simp [tracePruned]
    | cons f fs =>
      intro m hm
      simp only [tracePruned, List.mem_cons] at hm
      rcases hm with rfl | htail
      · dsimp only
        have hdedup : (expandChoices f xs).1.length ≤ xs.length + (expandChoices f xs).2 := by
          have h1 := unique_length_le (xs ++ xs.flatMap f)
          simpa [expandChoices, List.length_append] using h1
        have hprom_le : (match lb with
            | none => ((expandChoices f xs).1, [])
            | some bound =>
              admissiblePrune bound
                (if (pick c (expandChoices f xs).1 inc.2).1 < inc.1
                 then pick c (expandChoices f xs).1 inc.2 else inc).1 fs (expandChoices f xs).1).1.length ≤
            (expandChoices f xs).1.length := by
          cases lb with
          | none => exact le_rfl
          | some bound =>
            simp only [admissiblePrune, List.partition_eq_filter_filter]
            exact List.length_filter_le _ _
        have hkept_le : (partitionBeam c width (match lb with
            | none => ((expandChoices f xs).1, [])
            | some bound =>
              admissiblePrune bound
                (if (pick c (expandChoices f xs).1 inc.2).1 < inc.1
                 then pick c (expandChoices f xs).1 inc.2 else inc).1 fs (expandChoices f xs).1).1).1.length ≤
            (expandChoices f xs).1.length := by
          cases width with
          | none => exact hprom_le
          | some w =>
            simp only [partitionBeam, Option.elim_some, beam_length]
            omega
        omega
      · exact ih fs _ _ m htail

/-- Every step of `choosePruned` conserves state counts:
    `inputStates + generatedCandidates = keptStates + droppedStates + memoHits`. -/
theorem choosePruned_step_conservation (c : α → Nat) (fs : List (α → List α)) (x : α)
    (width : Option Nat) (k : Nat) (lb : Option (ChoiceBound α)) :
    ∀ m ∈ (choosePruned c fs x width k lb).certificate.steps,
      m.dedupedStates + m.memoHits = m.inputStates + m.generatedCandidates ∧
      m.keptStates + m.droppedStates = m.dedupedStates ∧
      m.inputStates + m.generatedCandidates = m.keptStates + m.droppedStates + m.memoHits :=
  tracePruned_step_conservation_aux c width lb k fs [x] (c x, x)

end BranchAndBound

end SummonDB.DP