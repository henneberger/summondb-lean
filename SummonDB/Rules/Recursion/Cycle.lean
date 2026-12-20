import SummonDB.DAG.Inputs
import SummonDB.Metadata.Iteration
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rewrite.Schema

namespace SummonDB.DAG

/-!
# Certified Cycle-Detection Elision (`rec.cycle-elide`)

Eliminates `DISTINCT` (`spec.all := false` → `spec.all := true`) in a bounded
`repeatUnion` when both the seed and edge relation are literal `.values` tables
and bounded execution proves:
1. the seed table is duplicate-free (`seed.eraseDups = seed`), and
2. every non-empty iteration step within `spec.limit` produces duplicate-free rows
   disjoint from all previously accumulated rows (no in-step duplicates and no revisits).

Because `all := false` and `all := true` then produce identical `fresh` batches at
every step, the rewritten `repeatUnion` is exact-order semantically equivalent and
schema-preserving.
-/

private def filter_eq_self_of_all {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → xs.filter p = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.filter_cons, h.1, ↓reduceIte]
    exact congrArg (x :: ·) (filter_eq_self_of_all p xs h.2)

/-- Step function for a `repeatUnion` specification over a fixed edge table. -/
def iterationAdvance (spec : Iteration) (links : Table) (delta : Table) : Table :=
  (joinRows .inner spec.condition delta links).map (SummonDB.project spec.project)

/-- Bounded simulator verifying that each step up to `n` produces duplicate-free rows
    with no revisits into `acc`. -/
def noRevisitsGo (advance : Table → Table) (acc delta : Table) : Nat → Bool
  | 0 => true
  | n + 1 =>
    if delta.isEmpty then true
    else
      let next := advance delta
      (next.eraseDups == next) && next.all (!acc.contains ·) &&
        noRevisitsGo advance (acc ++ next) next n

/-- Computable soundness certificate for eliding `DISTINCT` on literal `seed` and `links`. -/
def cycleElideSafe (spec : Iteration) (seed links : Table) : Bool :=
  (seed.eraseDups == seed) && noRevisitsGo (iterationAdvance spec links) seed seed spec.limit

theorem iterateRows_go_false_eq_true (advance : Table → Table) :
    ∀ (n : Nat) (acc delta : Table),
      noRevisitsGo advance acc delta n = true →
      iterateRows.go false advance acc delta n = iterateRows.go true advance acc delta n
  | 0, _, _, _ => rfl
  | n + 1, acc, delta, h => by
    unfold iterateRows.go
    unfold noRevisitsGo at h
    dsimp only at h ⊢
    cases hd : delta.isEmpty with
    | true => simp [hd]
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hnd, hdisj⟩, hrest⟩ := h
      rw [hnd, filter_eq_self_of_all (!acc.contains ·) (advance delta) hdisj]
      exact iterateRows_go_false_eq_true advance n (acc ++ advance delta) (advance delta) hrest

theorem iterateRows_false_eq_true (limit : Nat) (seed : Table) (advance : Table → Table)
    (hseed : seed.eraseDups = seed)
    (hgo : noRevisitsGo advance seed seed limit = true) :
    iterateRows false limit seed advance = iterateRows true limit seed advance := by
  unfold iterateRows
  simp only [Bool.false_eq_true, ↓reduceIte, hseed]
  exact iterateRows_go_false_eq_true advance limit seed seed hgo

theorem Iteration.run_cycleElide_sound (spec : Iteration) (seed links : Table)
    (h : cycleElideSafe spec seed links = true) :
    { spec with all := true }.run seed links = spec.run seed links := by
  cases hall : spec.all with
  | true =>
    cases spec
    simp only at hall
    subst hall
    rfl
  | false =>
    simp only [cycleElideSafe, Bool.and_eq_true, beq_iff_eq] at h
    unfold Iteration.run
    simp only [hall]
    exact (iterateRows_false_eq_true spec.limit seed (iterationAdvance spec links) h.1 h.2).symm

/-- Local DAG expansion that switches a bounded `DISTINCT` `repeatUnion` to `ALL`
    when literal seed and edge tables are provably duplicate-free and revisit-free. -/
def cycleElideRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      if !spec.all && spec.limit != 0 then
        match prior g i, prior g j with
        | .values _ seed, .values _ links =>
          if cycleElideSafe spec seed links then
            .keep (.repeatUnion { spec with all := true } i j)
          else .keep n
        | _, _ => .keep n
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | repeatUnion spec i j =>
      dsimp only
      split
      · cases hpi : prior g i with
        | values _ seed =>
          cases hpj : prior g j with
          | values _ links =>
            simp only [hpi, hpj]
            split
            · next _ hsafe =>
              have hseed : read (tables db g) i = seed := by
                rw [← prior_exec db g i, hpi]; rfl
              have hlinks : read (tables db g) j = links := by
                rw [← prior_exec db g j, hpj]; rfl
              change { spec with all := true }.run (read (tables db g) i) (read (tables db g) j) =
                spec.run (read (tables db g) i) (read (tables db g) j)
              rw [hseed, hlinks]
              exact Iteration.run_cycleElide_sound spec seed links hsafe
            · rfl
          | _ => simp only [hpi, hpj]; rfl
        | _ => simp only [hpi]; rfl
      · rfl
    | _ => rfl

theorem cycleElideRule_typed : cycleElideRule.Typed := by
  intro src g n hv hs
  cases n with
  | repeatUnion spec i j =>
    simp only [cycleElideRule]
    split
    · cases hpi : prior g i with
      | values _ seed =>
        cases hpj : prior g j with
        | values _ links =>
          simp only [hpi, hpj]
          split
          · refine ⟨hv, Nat.zero_lt_succ _, ?_, rfl⟩
            exact hs
          · exact Replacement.keep_typed _ _ _ hv hs
        | _ =>
          simp only [hpi, hpj]
          exact Replacement.keep_typed _ _ _ hv hs
      | _ =>
        simp only [hpi]
        exact Replacement.keep_typed _ _ _ hv hs
    · exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

/-- Graph-wide pass eliding provably unnecessary `DISTINCT` cycle checks in `repeatUnion`. -/
def cycleElide : Pass := cycleElideRule.toPass "rec.cycle-elide"

theorem cycleElide_equivalent (g : Graph) : Equivalent (cycleElide.apply g) g :=
  fun db => cycleElide.sound db g

theorem cycleElide_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (cycleElide.apply g) = some s :=
  cycleElideRule_typed.validate_apply "rec.cycle-elide" none sources g s h

/-- Certified exploration rule for `rec.cycle-elide` (priority 45). -/
def CycleTopicRule : Rule :=
  .ofExpansion
    ⟨"rec.cycle-elide", "recursion", [.explore], 45,
     fun | .repeatUnion spec _ _ => !spec.all && spec.limit != 0 | _ => false⟩
    cycleElideRule

end SummonDB.DAG
