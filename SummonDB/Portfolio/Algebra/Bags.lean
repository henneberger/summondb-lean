/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Bags.lean. -/
import SummonDB.Portfolio.Algebra.Predicates

namespace SummonDB.Portfolio.Algebra.Compiler.ReadFactor

-- A single shared join can consume both bags in one input. UNION ALL
-- remains below it, so overlapping predicates still yield two matches.
def expand {α β γ : Type} (xs : List α) (ys : List β) (pair : α → β → List γ) :=
  ys.flatMap fun y => xs.flatMap fun x => pair x y

theorem expand_append {α β γ : Type} (xs : List α) (ys zs : List β) (pair : α → β → List γ) :
    expand xs (ys ++ zs) pair = expand xs ys pair ++ expand xs zs pair := by
  simp [expand]

theorem disjoint_sound {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x → q x = false) :
    (xs.filter p ++ xs.filter q).Perm (xs.filter fun x => p x || q x) := by
  have eq := List.filter_append_perm p (xs.filter fun x => p x || q x)
  rw [List.filter_filter,List.filter_filter] at eq
  have a : (fun x => p x && (p x || q x)) = p := by
    funext x
    cases p x <;> simp
  have b : (fun x => !p x && (p x || q x)) = q := by
    funext x
    cases hx : p x <;> simp [*,h]
  rwa [a,b] at eq

def factorOr {α : Type} (both either : α → α → α) (a b c : α) := both a (either b c)

open SummonDB.Portfolio.Algebra in
theorem factorOr_sound (a b c : Option Bool) :
    factorOr and3 or3 a b c = or3 (and3 a b) (and3 a c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

def reconstruct {α β κ : Type} (roots : List κ) (xs : List (κ × α)) (ys : List (κ × β))
    (eq : κ → κ → Bool) :=
  roots.flatMap fun k =>
    expand (xs.filter fun x => eq k x.1) (ys.filter fun y => eq k y.1)
      fun x y => [(k,x.2,y.2)]

theorem reconstruct_sound {α β κ L R : Type} (roots : List κ) (xs : List L) (ys : List R)
    (lk : L → κ) (lv : L → α) (rk : R → κ) (rv : R → β) (eq : κ → κ → Bool) :
    reconstruct roots (xs.map fun x => (lk x,lv x)) (ys.map fun y => (rk y,rv y)) eq =
    roots.flatMap fun k =>
      expand (xs.filter fun x => eq k (lk x)) (ys.filter fun y => eq k (rk y))
        fun x y => [(k,lv x,rv y)] := by
  simp [reconstruct,expand,List.filter_map,List.flatMap_map,Function.comp_def]

-- A prefix of an ordered stream cannot observe any element beyond the
-- same prefix of one of its ordered blocks.
def cap {α : Type} (n : Nat) (xs : List α) := xs.take n

theorem cap_sound {α : Type} (n : Nat) (xs ys : List α) :
    (cap n xs ++ ys).take n = (xs ++ ys).take n := by
  unfold cap
  by_cases h : n ≤ xs.length
  · rw [List.take_append_of_le_length (by simp [Nat.min_eq_left h] : n ≤ (xs.take n).length),
        List.take_take, Nat.min_self, List.take_append_of_le_length h]
  · rw [List.take_of_length_le (by omega : xs.length ≤ n)]

end SummonDB.Portfolio.Algebra.Compiler.ReadFactor

namespace SummonDB.Portfolio.Algebra
export Compiler.ReadFactor (expand expand_append disjoint_sound factorOr factorOr_sound
  reconstruct reconstruct_sound cap cap_sound)
end SummonDB.Portfolio.Algebra
