/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/SemiJoin.lean. -/
namespace SummonDB.Portfolio.Algebra

theorem semiJoin {β γ : Type} (dedup : List β → List β)
    (one : ∀ (v : β) (tail : List β) (k : Nat),
      dedup (List.replicate (k+1) v ++ tail) = dedup (v :: tail))
    (cons : ∀ (v : β) {ys zs}, dedup ys = dedup zs → dedup (v :: ys) = dedup (v :: zs))
    (xs : List γ) (f : γ → β) (n : γ → Nat) :
    dedup (xs.flatMap fun x => List.replicate (n x) (f x)) =
      dedup (xs.flatMap fun x => if n x = 0 then [] else [f x]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases hn : n x with
    | zero => simpa using ih
    | succ k =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, List.singleton_append]
      rw [one, cons (f x) ih]

end SummonDB.Portfolio.Algebra
