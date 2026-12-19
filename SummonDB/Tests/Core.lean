import SummonDB.Optimizer
import SummonDB.Tests.CostFixtures
import SummonDB.Verification.Exhaustive

namespace SummonDB.Tests
open DAG

#guard eval db q == [[8], [8], [10]]
#guard step pushDown q == pushed
#guard bounded (costAt 1000) [pushDown] q 0 == q
#guard bounded (costAt 1000) [pushDown] q 1 == pushed
#guard perfect (costAt 1000) schedule q == pushed
#guard perfect (costAt 9000) schedule q == q
#guard hep schedule q 2 == pushed
#guard count (eval db q) == 3
#guard avg (.col 0) (eval db q) == some (26 / 3)
#guard avg (.col 0) [] == none
#guard count [] == 0
#guard (Pred.or (.const false) (.gt (.add (.lit 1) (.lit 2)) (.lit 2))).simplify == .const true
#guard eval db (step pushDown (.filter (.eq (.col 1) (.lit 0)) 0 :: .project [] 0 :: q)) == []
#guard eval db (hep schedule (.filter (.const true) 0 :: .union true 0 1 :: .values [] [] :: q) 1) == eval db pushed
#guard (eval db [.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "a", .scan "b"]).length == 6

def both : Graph := [.filter (.gt (.col 0) (.lit 4)) 0, .union true 0 0, .scan "items"]
#guard step pushDown both == [.union true 0 1, .filter (.gt (.col 0) (.lit 4)) 2, .filter (.gt (.col 0) (.lit 4)) 1, .values [] [], .scan "items"]
#guard eval db (optimize (costAt 1000) both) == [[5],[5]]

example (o : Optimizer) (g : Graph) (db : DB) (fs : List Aggregate) :
    o.graphAggregate fs g db = fs.map (Aggregate.eval (eval db g)) :=
  o.graphAggregate_sound fs g db none

end SummonDB.Tests
