import Std.Data.HashMap
import SummonDB.Semantics.Joins

namespace SummonDB.Physical

def firstMatch (p : Pred) (l r : Table) : Table :=
  l.filter fun a => r.any fun b => test p (a ++ b)

private theorem anyMatch_eq (p : Pred) (a : Row) (r : Table) :
    (r.any fun b => test p (a ++ b)) =
      !(limitRows (some 1) (r.filter fun b => test p (a ++ b))).isEmpty := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    simp only [List.any_cons, List.filter_cons]
    cases test p (a ++ b) <;> simp [ih, limitRows]

theorem firstMatch_correct (p : Pred) (l r : Table) :
    firstMatch p l r = joinRows .semi p l r (some 1) := by
  apply List.filter_congr
  intro a _
  exact anyMatch_eq p a r

private def memoFilter (probe : Row → Bool) : Table → Std.HashMap Row Bool → Table → Table
  | [], _, acc => acc.reverse
  | a :: rest, cache, acc =>
    match cache[a]? with
    | some hit => memoFilter probe rest cache (if hit then a :: acc else acc)
    | none =>
      let hit := probe a
      memoFilter probe rest (cache.insert a hit) (if hit then a :: acc else acc)

private theorem memoFilter_correct (probe : Row → Bool) (l : Table) (cache : Std.HashMap Row Bool)
    (acc : Table) (h : ∀ a hit, cache[a]? = some hit → hit = probe a) :
    memoFilter probe l cache acc = acc.reverse ++ l.filter probe := by
  induction l generalizing cache acc with
  | nil => simp [memoFilter]
  | cons a l ih =>
    rw [memoFilter, List.filter_cons]
    split
    · next hit ha =>
      rw [ih _ _ h, h a hit ha]
      cases probe a <;> simp
    · have hi : ∀ x hit, (cache.insert a (probe a))[x]? = some hit → hit = probe x := by
        intro x hit hx
        rw [Std.HashMap.getElem?_insert] at hx
        split at hx
        · next he => simp [beq_iff_eq.mp he] at hx; exact hx.symm
        · exact h x hit hx
      rw [ih _ _ hi]
      cases probe a <;> simp

def cachedFirstMatch (p : Pred) (l r : Table) : Table :=
  memoFilter (fun a => r.any fun b => test p (a ++ b)) l ∅ []

theorem cachedFirstMatch_correct (p : Pred) (l r : Table) :
    cachedFirstMatch p l r = joinRows .semi p l r (some 1) := by
  rw [← firstMatch_correct, cachedFirstMatch, memoFilter_correct _ _ _ _ (by simp)]
  rfl

def cachedAntiMatch (p : Pred) (l r : Table) : Table :=
  memoFilter (fun a => !(r.any fun b => test p (a ++ b))) l ∅ []

theorem cachedAntiMatch_correct (p : Pred) (l r : Table) :
    cachedAntiMatch p l r = joinRows .anti p l r (some 1) := by
  rw [cachedAntiMatch, memoFilter_correct _ _ _ _ (by simp), List.reverse_nil, List.nil_append]
  apply List.filter_congr
  intro a _
  change (!(r.any fun b => test p (a ++ b))) =
    (limitRows (some 1) (r.filter fun b => test p (a ++ b))).isEmpty
  rw [anyMatch_eq, Bool.not_not]

end SummonDB.Physical
