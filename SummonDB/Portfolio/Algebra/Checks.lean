import SummonDB.Portfolio.Algebra.Separation
import SummonDB.Portfolio.Algebra.Multiplicity
import SummonDB.Portfolio.Algebra.Products
import SummonDB.Portfolio.Algebra.Bags
import SummonDB.Portfolio.Algebra.Delta
import SummonDB.Portfolio.Algebra.Arrangements
import SummonDB.Portfolio.Algebra.SemiJoin

namespace SummonDB.Portfolio.Algebra

#guard separators 1 ["l","p","s"] [["l","p"],["l","s"]] == [["l"]]
#guard separators 1 ["l","p","s"] [["l","p","s"]] == []
#guard residualComponents ["l","p","s","o"] [["l","p","s"],["l","o"]] ["l"] ==
  [["p","s"],["o"]]
#guard residualComponents ["a","b","c","d"] [["c","d"],["b","c"],["a","b"]] [] ==
  [["a","b","c","d"]]
#guard countMatches (histogram [1,1,2]) (histogram [1,1,1]) (· == ·) == 6
#guard meanStats List.sum [none,some 2,none,some 4] == (6,2)
#guard or3 none (some true) == some true
#guard and3 none (some false) == some false
#guard paths [(2,-1),(3,4),(1,1)] == 8

/-- An integer-valued SUM with arbitrary key and filter can consume a
binary join update schedule in a single epoch. This includes inserts and
withdrawals on both sides. The domain must cover all contributing pairs
once to interpret the finite sum as the SQL aggregate. -/
theorem filteredJoinUpdate {α β κ : Type} [DecidableEq κ]
    (l dl : ZSet α) (r dr : ZSet β)
    (dom : List (α × β)) (keep : α × β → Bool)
    (key : α × β → κ) (amount : α × β → Int) :
    let fold := fun z => zGroupSum dom key amount (zFilter keep z)
    zAdd (fold (zJoin l r))
      (fold (joinTerms.foldr (fun (a,b) acc =>
        zAdd (zJoin (if a then dl else l) (if b then dr else r)) acc) zZero)) =
      fold (zJoin (zAdd l dl) (zAdd r dr)) :=
  schedule_sound true l dl r dr (by simp)
    (fun z => zGroupSum dom key amount (zFilter keep z))
    (filteredSum_linear dom keep key amount)

end SummonDB.Portfolio.Algebra
