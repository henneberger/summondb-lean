import SummonDB.Metadata.Cardinality.Singleton
import Mathlib.Algebra.Order.Field.Rat
import SummonDB.DAG.Inputs
import SummonDB.Metadata.Iteration
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rewrite.Schema

namespace SummonDB.DAG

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

private def tick : Expr := .add (.col 0) (.lit (.num 1))

private theorem clockSafe (spec : Iteration) (es : List Expr) (hp : spec.project = tick :: es)
    (edge : Row) (n : Nat) (acc : Table) (d : ℚ) (tail : Row)
    (past : ∀ r ∈ acc, ∃ x : ℚ, Row.atCol r 0 = .num x ∧ x ≤ d) :
    noRevisitsGo (iterationAdvance spec [edge]) acc [.num d :: tail] n := by
  induction n generalizing acc d tail with
  | zero => rfl
  | succ n ih =>
    let joined : Row := (Cell.num d :: tail) ++ edge
    let rest := SummonDB.project es joined
    let next : Row := .num (d + 1) :: rest
    have inc : d < d + 1 := lt_add_of_pos_right _ zero_lt_one
    have fresh : next ∉ acc := by
      intro hm
      obtain ⟨x, hx, le⟩ := past next hm
      change Cell.num (d + 1) = Cell.num x at hx
      simp only [Cell.num, Cell.scalar.injEq, Atom.num.injEq] at hx
      exact not_le_of_gt inc (hx.trans_le le)
    have more := ih (acc ++ [next]) (d+1) rest (by
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨x, hx, le⟩ := past r h
        exact ⟨x, hx, le.trans inc.le⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨_, rfl, le_rfl⟩)
    have step : iterationAdvance spec [edge] [.num d :: tail] =
        if test spec.condition joined then [next] else [] := by
      simp only [iterationAdvance, joinRows, List.flatMap_cons, List.flatMap_nil,
        List.map_cons, List.map_nil, List.append_nil, List.filter_cons, List.filter_nil, hp]
      change (if test spec.condition joined then [joined] else []).map _ = _
      split <;> rfl
    simp only [noRevisitsGo, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, step]
    split
    · have hn : acc.contains next = false := by simp [fresh]
      change (([next].eraseDups == [next]) && [next].all (!acc.contains ·) &&
        noRevisitsGo (iterationAdvance spec [edge]) (acc ++ [next]) [next] n) = true
      rw [more, List.all_cons, hn]
      simp [eraseDups_eq_self_of_nodup (List.nodup_singleton next)]
    · have stop : noRevisitsGo (iterationAdvance spec [edge]) acc [] n = true := by
        cases n <;> rfl
      simp [stop, eraseDups_nil]

/-- Bounded, strictly increasing traced clock column: the step writes a fresh positive copy of
    the traced value (`lit d + lit 1`), ignoring the seed row, so every step is a fresh row.

    This is the clock fragment: `spec.project.head? == some (.add (.col 0) (.lit 1))` and the
    seed is an exact one-row node whose traced column is not reused. Acyclicity comes from the
    strictly increasing key, so neither termination nor trail/node semantics need the history.
-/
private def cycleSafeAt (g : Graph) (spec : Iteration) (i j : Nat) : Bool :=
  match prior g i with
  | .values _ seed =>
    match prior g j with
    | .values _ links => cycleElideSafe spec seed links
    | _ => false
  | .project (.lit (.scalar (.num d)) :: _) k =>
    spec.project.head? == some tick && isExactOneRow g k && isExactOneRow g j
  | _ => false

private theorem cycleSafeAt_sound (db : DB) (g : Graph) (spec : Iteration) (i j : Nat)
    (h : cycleSafeAt g spec i j) :
    cycleElideSafe spec (read (tables db g) i) (read (tables db g) j) := by
  unfold cycleSafeAt at h
  split at h
  · next _ seed hi =>
    split at h
    · next _ links hj =>
      rw [← prior_exec db g i, hi, ← prior_exec db g j, hj]
      exact h
    · cases h
  · next d exprs k hi =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨head, hk⟩, hj⟩ := h
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (isExactOneRow_sound db g k hk)
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (isExactOneRow_sound db g j hj)
    rw [← prior_exec db g i, hi, Node.exec, ha, hb]
    cases hp : spec.project with
    | nil => simp [hp] at head
    | cons e es =>
      simp [hp] at head
      subst e
      let tail := SummonDB.project exprs a
      change cycleElideSafe spec [.num d :: tail] [b] = true
      rw [cycleElideSafe, Bool.and_eq_true]
      refine ⟨by simp [eraseDups_eq_self_of_nodup (List.nodup_singleton (Cell.num d :: tail))], clockSafe spec es hp b _ _ d tail ?_⟩
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨d, rfl, le_rfl⟩
  · cases h

def cycleElideRule : Expansion where
  apply g n := match n with
    | .repeatUnion spec i j =>
      if !spec.all && spec.limit != 0 && cycleSafeAt g spec i j then
        .keep (.repeatUnion { spec with all := true } i j)
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | repeatUnion spec i j =>
      simp only [cycleElideRule]
      split
      · next h =>
        simp only [Bool.and_eq_true] at h
        exact Iteration.run_cycleElide_sound spec _ _
          (cycleSafeAt_sound db g spec i j h.2)
      · rfl
    | _ => rfl

theorem cycleElideRule_typed : cycleElideRule.Typed := by
  intro src g n hv hs
  cases n with
  | repeatUnion spec i j =>
    simp only [cycleElideRule]
    split
    · exact ⟨hv, Nat.zero_lt_succ _, hs, rfl⟩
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
