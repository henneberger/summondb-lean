/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Analysis/Equivalence.lean. -/
import SummonDB.Portfolio.Algebra.Saturation

/-! Equality facts over caller-defined identifiers. Supply only edges valid
in the current scope. An isolated root need not have a present value. -/
namespace SummonDB.Portfolio.Algebra.Analysis.Equivalence

variable {K V : Type} [BEq K]

private def extend (xs : List K) (a b : K) :=
  if xs.contains a && !xs.contains b then xs ++ [b] else xs

private def fire (acc : List K) (e : K × K) :=
  extend (extend acc e.1 e.2) e.2 e.1

/-- Symmetric closure in discovery order, including the root. -/
def classOf (edges : List (K × K)) (root : K) :=
  Saturation.loop fire edges edges.length [root]

variable [LawfulBEq K] {P : K → Prop}

private theorem extend_preserves {xs : List K} {a b : K}
    (h : ∀ x ∈ xs, P x) (edge : P a → P b) :
    ∀ x ∈ extend xs a b, P x := by
  unfold extend
  split
  · rename_i cond
    simp only [Bool.and_eq_true] at cond
    have ha : a ∈ xs := by simpa using cond.1
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact edge (h a ha)
  · exact h

/-- Induction on the executable class. Any invariant closed under the supplied
equalities holds for every returned member. -/
theorem inductionOn {edges : List (K × K)} {root : K} (base : P root)
    (edge : ∀ e ∈ edges, P e.1 ↔ P e.2) :
    ∀ x ∈ classOf edges root, P x := by
  have sweep : ∀ xs : List K, (∀ x ∈ xs, P x) → ∀ x ∈ edges.foldl fire xs, P x := by
    intro xs h
    clear base
    induction edges generalizing xs with
    | nil => exact h
    | cons e es ih =>
      have he := edge e (by simp)
      exact ih (fun f hf => edge f (by simp [hf])) _
        (extend_preserves (extend_preserves h he.mp) he.mpr)
  suffices ∀ n (xs : List K), (∀ x ∈ xs, P x) → ∀ x ∈ Saturation.loop fire edges n xs, P x from
    this _ [root] (by simpa)
  intro n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro xs h
    rw [Saturation.loop]
    split
    · exact h
    · exact ih _ (sweep xs h)

private def both (xs : List K) (e : K × K) := xs.contains e.1 && xs.contains e.2

private theorem progress : Saturation.Progress (fire (K := K)) both where
  grow xs e := by
    have grow (ys : List K) (a b : K) : ys.Sublist (extend ys a b) := by
      unfold extend
      split
      · exact List.sublist_append_left _ _
      · exact List.Sublist.refl _
    exact (grow xs e.1 e.2).trans (grow _ e.2 e.1)
  mono := by
    intro xs ys h e
    simp only [both,Bool.and_eq_true,List.contains_iff_mem]
    exact fun ⟨ha,hb⟩ => ⟨h ha,h hb⟩
  change xs e := by
    by_cases a : e.1 ∈ xs <;> by_cases b : e.2 ∈ xs <;>
      simp [fire,extend,both,a,b]

/-- Exact symmetric transitive closure. The right side quantifies over all
properties preserved by the input edges, independently of the traversal. -/
theorem classOf_iff (edges : List (K × K)) (root x : K) :
    x ∈ classOf edges root ↔ ∀ P : K → Prop, P root →
      (∀ e ∈ edges, P e.1 ↔ P e.2) → P x := by
  constructor
  · exact fun hx P base edge => inductionOn base edge x hx
  intro h
  have sat := Saturation.saturated progress edges [root]
  apply h (fun k => k ∈ classOf edges root) (sat.1 (by simp))
  intro e he
  have fixed : fire (classOf edges root) e = classOf edges root := sat.2 e he
  by_cases a : e.1 ∈ classOf edges root <;> by_cases b : e.2 ∈ classOf edges root <;>
    simp [fire,extend,a,b] at fixed ⊢

theorem sound (value : K → V) {edges : List (K × K)} (root : K)
    (valid : ∀ e ∈ edges, value e.1 = value e.2) :
    ∀ x ∈ classOf edges root, value x = value root :=
  inductionOn (P := fun x => value x = value root) rfl
    (fun e he => by simp [valid e he])

/-- A successful strict equality additionally establishes presence when
crossing to a different identifier. -/
theorem present (value : K → Option V) {edges : List (K × K)} (root : K)
    (valid : ∀ e ∈ edges, ∃ v, value e.1 = some v ∧ value e.2 = some v) :
    ∀ x ∈ classOf edges root, value x = value root ∧
      (x ≠ root → ∃ v, value root = some v) := by
  apply inductionOn (P := fun x => value x = value root ∧
    (x ≠ root → ∃ v, value root = some v)) (root := root)
  · simp
  intro e he
  obtain ⟨v,ha,hb⟩ := valid e he
  rw [ha,hb]
  exact ⟨fun h => ⟨h.1,fun _ => ⟨v,h.1.symm⟩⟩,fun h => ⟨h.1,fun _ => ⟨v,h.1.symm⟩⟩⟩

variable [BEq V]

private def transfer (xs : List (K × V)) (a b : K) :=
  xs ++ xs.filterMap fun (k,v) =>
    if k == a && !xs.contains (b,v) then some (b,v) else none

def propagateStep (edges : List (K × K)) (xs : List (K × V)) :=
  edges.foldl (fun acc (a,b) => transfer (transfer acc a b) b a) xs

def propagateLoop (edges : List (K × K)) : Nat → List (K × V) → List (K × V)
  | 0, xs => xs
  | n+1, xs =>
    let ys := propagateStep edges xs
    if ys.length == xs.length then xs else propagateLoop edges n ys

/-- Keep conflicting bindings so callers can check contradictions under
their own literal semantics. -/
def propagate (edges : List (K × K)) (xs : List (K × V)) :=
  propagateLoop edges edges.length xs

variable {R : K → V → Prop}

private theorem transfer_sound {xs : List (K × V)} {a b : K}
    (h : ∀ k v, (k,v) ∈ xs → R k v) (edge : ∀ v, R a v → R b v) :
    ∀ k v, (k,v) ∈ transfer xs a b → R k v := by
  intro k v hm
  rcases List.mem_append.mp hm with hx | hx
  · exact h k v hx
  obtain ⟨⟨j,w⟩,hj,he⟩ := List.mem_filterMap.mp hx
  dsimp only at he
  split at he
  · rename_i cond
    simp only [Bool.and_eq_true,beq_iff_eq] at cond
    cases he
    exact edge v (h a v (cond.1 ▸ hj))
  · contradiction

theorem propagateLoop_sound {edges : List (K × K)}
    (edge : ∀ e ∈ edges, ∀ v, R e.1 v ↔ R e.2 v) (n : Nat) (xs : List (K × V))
    (seed : ∀ k v, (k,v) ∈ xs → R k v) :
    ∀ k v, (k,v) ∈ propagateLoop edges n xs → R k v := by
  have sweep : ∀ ys : List (K × V), (∀ k v, (k,v) ∈ ys → R k v) →
      ∀ k v, (k,v) ∈ propagateStep edges ys → R k v := by
    intro ys h
    unfold propagateStep
    induction edges generalizing ys with
    | nil => exact h
    | cons e es ih =>
      have he := edge e (by simp)
      exact ih (fun f hf => edge f (by simp [hf])) _
        (transfer_sound (transfer_sound h (fun v => (he v).mp)) (fun v => (he v).mpr))
  induction n generalizing xs with
  | zero => exact seed
  | succ n ih =>
    rw [propagateLoop]
    split
    · exact seed
    · exact ih _ (sweep xs seed)

theorem propagate_sound {edges : List (K × K)} {xs : List (K × V)}
    (edge : ∀ e ∈ edges, ∀ v, R e.1 v ↔ R e.2 v)
    (seed : ∀ k v, (k,v) ∈ xs → R k v) :
    ∀ k v, (k,v) ∈ propagate edges xs → R k v :=
  propagateLoop_sound edge _ xs seed

end SummonDB.Portfolio.Algebra.Analysis.Equivalence
