/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/ListSum.lean. -/
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace SummonDB.Portfolio.Algebra

/-- Adjacent terms may exchange places in the right fold defining list sum. -/
theorem sumPermOfLeftComm {A : Type} [Add A] [Zero A]
    (comm : ∀ x y z : A, x + (y + z) = y + (x + z))
    {xs ys : List A} (h : xs.Perm ys) : xs.sum = ys.sum :=
  h.foldr_eq' (f := (· + ·)) (fun x _ y _ => comm y x) 0

/-- Splitting a sum at a list boundary needs no commutativity or right identity. -/
theorem sumAppendOfAssoc {A : Type} [Add A] [Zero A]
    [Std.Associative (α := A) (· + ·)] [Std.LawfulLeftIdentity (α := A) (· + ·) 0]
    (xs ys : List A) : (xs ++ ys).sum = xs.sum + ys.sum := by
  rw [List.sum, List.foldr_append]
  simpa only [Std.LawfulLeftIdentity.left_id] using
    (List.foldr_assoc (op := (· + ·)) (l := xs) (a₁ := 0) (a₂ := ys.sum))

theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum :=
  List.sum_append

end SummonDB.Portfolio.Algebra

namespace SummonDB.Portfolio.Algebra.Database.GroupModel.Additive
theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum :=
  List.sum_append
end SummonDB.Portfolio.Algebra.Database.GroupModel.Additive
