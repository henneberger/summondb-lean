import SummonDB.Tests

namespace SummonDB.Tests
open DAG

def s : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
def score : Graph → Nat := DAG.cost s {}
def single : Graph := [.filter (.gt (.col 0) (.lit 6)) 0, .project [double] 0, .scan "items"]
def diamond : Graph := .unionAll 0 1 :: single
def duplicate : Graph := [.unionAll 0 1, .scan "items", .scan "items"]

#guard valid diamond
#guard !valid [.filter (.const true) 0]
#guard expand single == q
#guard score single == 800
#guard score (optimize score single) == 640
#guard score (optimize score single (perNode single) (some 1)) == 640
#guard optimize score single DAG.schedule (some 0) == single
#guard eval db diamond == [[8],[8],[10],[2],[8],[8],[10]]
#guard eval db (step DAG.pushDown diamond) == eval db diamond
#guard score diamond == 910
#guard score (step DAG.pushDown diamond) == 1150
#guard optimize score diamond == diamond
#guard eval db (optimize score duplicate) == db "items" ++ db "items"
#guard optimize score duplicate == [.unionAll 0 1, .alias 0, .scan "items"]
#guard score duplicate == 400
#guard score (optimize score duplicate) == 300
#guard score [.unionAll 0 0, .scan "items"] == 300
#guard score [.join (.const true) 0 0, .scan "items"] == 30100
#guard (eval db [.join (.const true) 0 0, .scan "items"]).length == 16

-- A repeated idempotent rewrite has only two distinct final states.
def repeated := List.replicate 24 SummonDB.pushDown.apply
#guard (DP.states id repeated [q]).length == 2
#guard optimizeDP (model s) SummonDB.schedule q == pushed
#guard optimizeDP (model s) SummonDB.schedule q (some 1) == pushed

end SummonDB.Tests
