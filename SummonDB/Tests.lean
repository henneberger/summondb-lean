import SummonDB

-- Keep the reference semantics and retired optimizer APIs out of the public import.
run_cmd do
  let env ← Lean.getEnv
  for n in [`SummonDB.Plan, `SummonDB.Rule, `SummonDB.Optimizer.tree,
            `SummonDB.optimizeDP, `SummonDB.AggregatePlan, `SummonDB.Optimizer.aggregate,
            `SummonDB.DAG.Reference.Term, `SummonDB.perfect, `SummonDB.bounded] do
    if env.contains n then throwError "unexpected API {n}"

namespace SummonDB.Tests
open DAG

def db : DB := fun _ => [[1], [4], [4], [5]]
def double : Expr := .mul (.col 0) (.lit 2)
def q : Graph := [.filter (.gt (.col 0) (.lit 6)) 0, .project [double] 0, .scan "items"]
def pushed : Graph := [.filterProject (.gt double (.lit 6)) [double] 1, .empty, .scan "items"]
def costAt (bp : Nat) := DAG.cost { rows := fun _ => 100, selectivity := fun _ => bp } {}

#guard eval db q == [[8], [8], [10]]
#guard step pushDown q == pushed
#guard costAt 1000 q == 800
#guard costAt 1000 pushed == 640
#guard costAt 9000 pushed == 960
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
#guard eval db (step pushDown (.filter (.eq (.col 1) (.lit 0)) 0 :: .project [] 0 :: q)) == [[],[],[]]
#guard eval db (hep schedule (.filter (.const true) 0 :: .unionAll 0 1 :: .empty :: q) 1) == eval db pushed
#guard (eval db [.join (.eq (.col 0) (.col 1)) 0 1, .scan "a", .scan "b"]).length == 6

def both : Graph := [.filter (.gt (.col 0) (.lit 4)) 0, .unionAll 0 0, .scan "items"]
#guard step pushDown both == [.filterUnion (.gt (.col 0) (.lit 4)) 1 1, .empty, .scan "items"]
#guard eval db (optimize (costAt 1000) both) == [[5],[5]]

example (o : Optimizer) (g : Graph) (db : DB) (fs : List Aggregate) :
    o.graphAggregate fs g db = fs.map (Aggregate.eval (eval db g)) :=
  o.graphAggregate_sound fs g db none

end SummonDB.Tests
