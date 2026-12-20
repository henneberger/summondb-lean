import SummonDB.Semantics.Joins

namespace SummonDB.Physical

def firstMatch (p : Pred) (l r : Table) : Table :=
  l.filter fun a => r.any fun b => test p (a ++ b)

theorem firstMatch_correct (p : Pred) (l r : Table) :
    firstMatch p l r = joinRows .semi p l r (some 1) := by
  apply List.filter_congr
  intro a _
  change (r.any fun b => test p (a ++ b)) =
    !(limitRows (some 1) (r.filter fun b => test p (a ++ b))).isEmpty
  induction r with
  | nil => rfl
  | cons b r ih =>
    simp only [List.any_cons, List.filter_cons]
    cases test p (a ++ b) <;> simp [ih, limitRows]

end SummonDB.Physical
