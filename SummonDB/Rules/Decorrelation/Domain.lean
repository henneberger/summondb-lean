import SummonDB.Rules.Decorrelation.Eliminate
import SummonDB.Rules.JoinOrder.Algebra

namespace SummonDB.Rules.Decorrelation
open DAG

private theorem restrict_eq (p : Pred) (l r : Table) (wl wr : Nat)
    (hl : ∀ a ∈ l, a.length = wl) (hr : ∀ b ∈ r, b.length = wr)
    (hp : predColsBelow (wl + wr) p) (a : Row) (ha : a ∈ l) :
    let domain := (l ++ l).eraseDups
    let reduced := joinRows .semi (predSwapSides wl wr p) r domain
    reduced.filter (fun b => test p (a ++ b)) = r.filter (fun b => test p (a ++ b)) := by
  intro domain reduced
  unfold reduced
  simp only [joinRows, limitRows, List.filter_filter]
  apply List.filter_congr
  intro b hb
  cases h : test p (a ++ b) with
  | false => rfl
  | true =>
    have hs : test (predSwapSides wl wr p) (b ++ a) = true := by
      have hh := predSwapSides_test a b p (by rwa [hl a ha, hr b hb])
      rw [hl a ha, hr b hb, h] at hh
      exact hh
    have hi : a ∈ domain.filter (fun x => test (predSwapSides wl wr p) (b ++ x)) :=
      List.mem_filter.mpr ⟨SetEq.mem_eraseDups.mpr (List.mem_append_left _ ha), hs⟩
    simp [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hi)]

theorem restrict_domain (p : Pred) (l r : Table) (wl wr : Nat)
    (hl : ∀ a ∈ l, a.length = wl) (hr : ∀ b ∈ r, b.length = wr)
    (hp : predColsBelow (wl + wr) p) (k : JoinKind) (hk : k = .semi ∨ k = .anti)
    (n : Nat) :
    joinRows k p l (joinRows .semi (predSwapSides wl wr p) r (l ++ l).eraseDups) =
      joinRows k p l r (some (n+1)) := by
  rcases hk with rfl | rfl
  · rw [joinRows_semi_some_succ]
    apply List.filter_congr
    intro a ha
    simp only [limitRows, restrict_eq p l r wl wr hl hr hp a ha]
  · rw [joinRows_anti_some_succ]
    apply List.filter_congr
    intro a ha
    simp only [limitRows, restrict_eq p l r wl wr hl hr hp a ha]

def restrictDomainRule : Expansion where
  apply g n := match n with
    | .correlate k p (some (_+1)) i j =>
      let widths := DAG.read (tabulate rowWidthProperty.derive g)
      match widths i, widths j with
      | some wl, some wr =>
        if (k = .semi ∨ k = .anti) ∧ predColsBelow (wl + wr) p then
          ⟨[.join k p (i+2) 0, .join .semi (predSwapSides wl wr p) (j+1) 0,
             .union false i i], 0⟩
        else .keep n
      | _, _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k p f i j =>
      dsimp only
      split
      · next wl wr hi hj =>
        split
        · next h =>
          exact restrict_domain p _ _ wl wr (rowWidthProperty.correct db trivial g i wl hi)
            (rowWidthProperty.correct db trivial g j wr hj) h.2 k h.1 f
        · rfl
      · rfl
    · rfl

def eliminateDomainRule : Expansion where
  apply g n := match n with
    | .join k p i j =>
      match prior g j with
      | .join .semi q b d =>
        let widths := DAG.read (tabulate rowWidthProperty.derive g)
        match widths i, widths b with
        | some wl, some wr =>
          if (k = .semi ∨ k = .anti) ∧ predColsBelow (wl + wr) p ∧
              q = predSwapSides wl wr p ∧ prior g d = .union false i i then
            .keep (.join k p i b)
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next k p i j =>
      split
      · next q b d hj =>
        dsimp only
        split
        · next wl wr hi hb =>
          split
          · next h =>
            obtain ⟨hk, hp, rfl, hd⟩ := h
            have hr := restrict_domain p _ _ wl wr (rowWidthProperty.correct db trivial g i wl hi)
              (rowWidthProperty.correct db trivial g b wr hb) hp k hk 0
            have hj' := (prior_exec db g j).symm
            rw [hj] at hj'
            simp only [Node.exec] at hj'
            rw [← prior_exec db g d, hd] at hj'
            change joinRows k p (DAG.read (tables db g) i) (DAG.read (tables db g) b) =
              joinRows k p (DAG.read (tables db g) i) (DAG.read (tables db g) j)
            rw [hj']
            rcases hk with rfl | rfl
            · rw [joinRows_semi_some_succ] at hr; exact hr.symm
            · rw [joinRows_anti_some_succ] at hr; exact hr.symm
          · rfl
        · rfl
      · rfl
    · rfl

end SummonDB.Rules.Decorrelation

namespace SummonDB.Rules.Decorrelation
open DAG

/-! ## Magic set: distinct outer bindings

`restrictDomainRule` rewrites a bounded (`.some (n + 1)`) `.semi` / `.anti` correlate into a
residual join whose right side is a semi-join of the inner block against the deduplicated
outer *domain* `(l ++ l).eraseDups` — the distinct outer bindings, i.e. the magic set.
-/

/-- The distinct correlation-key values of the deduplicated outer domain. -/
def magicSet (keyCols : List Nat) (domain : Table) : Table :=
  (domain.map fun r => keyCols.map fun c => r.getD c .null).eraseDups

/-- Every magic-set key is the key projection of a row of the outer domain. -/
theorem magicSet_mem (keyCols : List Nat) (domain : Table) {k : Row}
    (hk : k ∈ magicSet keyCols domain) :
    ∃ a ∈ domain, keyCols.map (fun c => a.getD c .null) = k := by
  have h' : k ∈ (domain.map fun r => keyCols.map fun c => r.getD c .null).eraseDups := hk
  have hm := SetEq.mem_eraseDups.mp h'
  rcases List.mem_map.mp hm with ⟨a, ha, hk⟩
  exact ⟨a, ha, hk⟩

/-- The magic set is contained in the key projection of the outer domain. -/
theorem magicSet_subset (keyCols : List Nat) (domain : Table) :
    ∀ k ∈ magicSet keyCols domain, k ∈ domain.map fun r => keyCols.map fun c => r.getD c .null := by
  intro k hk
  exact SetEq.mem_eraseDups.mp hk

end SummonDB.Rules.Decorrelation
