import SummonDB.Verification.Scheduling
import SummonDB.Tests.Driver
import SummonDB.Optimizer
import SummonDB.Tests.CostFixtures
import SummonDB.Verification.Exhaustive

namespace SummonDB.Tests
open DAG

#guard eval db q == [[8], [8], [10]]
#guard step pushDown q == pushed
#guard bounded ((costAt 1000) ∘ MultiRoot.graph) [pushDown] (.single q) 0 == .single q
#guard bounded ((costAt 1000) ∘ MultiRoot.graph) [pushDown] (.single q) 1 == .single pushed
#guard perfect ((costAt 1000) ∘ MultiRoot.graph) schedule (.single q) == .single normalizedPush
#guard perfect ((costAt 9000) ∘ MultiRoot.graph) schedule (.single q) == .single normalizedPush
#guard hep schedule (.single q) 2 == .single normalizedPush
#guard count (eval db q) == 3
#guard avg (.col 0) (eval db q) == some (26 / 3)
#guard avg (.col 0) [] == none
#guard count [] == 0
#guard (Pred.or (.const false) (.gt (.add (.lit 1) (.lit 2)) (.lit 2))).simplify == .const true
#guard eval db (step pushDown (.filter (.eq (.col 1) (.lit 0)) 0 :: .project [] 0 :: q)) == []
#guard eval db (hepGraph schedule (.filter (.const true) 0 :: .union true 0 1 :: .values [] [] :: q) 1) == eval db pushed
#guard (eval db [.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "a", .scan "b"]).length == 6

def both : Graph := [.filter (.gt (.col 0) (.lit 4)) 0, .union true 0 0, .scan "items"]
#guard step pushDown both == [.union true 0 1, .filter (.gt (.col 0) (.lit 4)) 2, .filter (.gt (.col 0) (.lit 4)) 1, .values [] [], .scan "items"]
#guard eval db (optimize ((costAt 1000) ∘ MultiRoot.graph) (.single both)).first == [[5],[5]]

example (o : Optimizer) (g : Graph) (db : DB) (fs : List Aggregate)
    (r : OptimizationResult o {plan := .single (globalAggregate fs g), sources := numericSources}) :
    numericResult (eval db r.plan.first) = fs.map (Aggregate.eval (eval db g)) := by
  rw [MultiRoot.eval_first, r.sound]
  exact global_result fs g db

end SummonDB.Tests
