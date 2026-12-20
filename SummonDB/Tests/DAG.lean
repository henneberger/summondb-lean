import SummonDB.Tests.Driver
import SummonDB.Optimizer
import SummonDB.Verification.Exhaustive
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests
open DAG

private def choose (c : Graph → Nat) (g : Graph) (rs : List Pass := schedule) (w : Option Nat := none) :=
  (optimize (c ∘ MultiRoot.graph) (.single g) rs w).first

def s : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
def score : Graph → Nat := DAG.cost s {}
def single := q
def diamond : Graph := .union true 0 1 :: single
def duplicate : Graph := [.union true 0 1, .scan "items", .scan "items"]

#guard valid diamond
#guard !valid [.filter (.const true) 0]
#guard eval db single == [[8],[8],[10]]
#guard score single == 800
#guard score (choose score single) == 440
#guard score (choose score single (perNode (.single single)) (some 1)) == 440
#guard choose score single DAG.schedule (some 0) == single
#guard eval db diamond == [[8],[8],[10],[2],[8],[8],[10]]
#guard eval db (step DAG.pushDown diamond) == eval db diamond
#guard score diamond == 910
#guard score (step DAG.pushDown diamond) == 1150
#guard choose score diamond == diamond
#guard eval db (choose score duplicate) == db "items" ++ db "items"
#guard choose score duplicate == [.union true 0 0, .scan "items"]
#guard score duplicate == 400
#guard score (choose score duplicate) == 300
#guard score [.union true 0 0, .scan "items"] == 300
#guard score [.join .inner (.const true) 0 0, .scan "items"] == 30100
#guard (eval db [.join .inner (.const true) 0 0, .scan "items"]).length == 16

-- A repeated idempotent rewrite has only two distinct final states.
def repeated := List.replicate 24 (MultiRoot.step pushDown)
#guard (DP.states id repeated [.single q]).length == 2
#guard choose score q schedule == normalizedPush
#guard choose score q schedule (some 1) == normalizedPush

def selective : Pred := .gt (.col 0) (.lit 4)
def expensive : Pred := .gt double (.lit 0)
def chain : Graph := [.filter selective 0, .filter expensive 0, .scan "items"]
def selectCost := DAG.cost { s with selectivity := fun p => if p = selective then 1000 else 9000 } {}
#guard choose selectCost chain == [.filter selective 2, .values [] [], .values [] [], .scan "items"]
#guard eval db (step swapFilters (.union true 0 1 :: chain)) == [[5],[1],[4],[4],[5]]
#guard selectCost (choose selectCost chain) == selectCost (perfect (selectCost ∘ MultiRoot.graph) schedule (.single chain)).first

def opt : Optimizer := { stats := s }
def measures : List Aggregate := [.count, .sum (.col 0), .avg (.col 0)]
def shared : Graph := [.union true 0 0, .scan "items"]

#guard selectedGraph opt q == normalizedPush
#guard selectedGraph opt q (some 1) == normalizedPush
#guard opt.objective (.single shared) == score shared
#guard Cost.weightedScore .allNodes opt.stats opt.weights opt.sizing opt.prices measures shared == 1301
#guard aggregateNumbers opt measures shared db == [some 8, some 28, some (7/2)]
#guard aggregateNumbers opt measures shared db (some 1) == [some 8, some 28, some (7/2)]
#guard aggregateNumbers opt measures [.values [.number] []] db == [some 0, none, none]
#guard (Aggregate.avg (.col 0)).partition [[1], [2]] [[4]] == some (7/3)
#guard (Aggregate.avg (.col 0)).partition [] [] == none
#guard (Aggregate.sum (.col 0)).partition [[-2]] [] == some (-2)
#guard (Expr.abs (.abs (.col 0))).simplify == .abs (.col 0)
#guard (Expr.abs (.lit (-9))).simplify == .lit 9
#guard (Expr.mul (.col 0) (.lit 0)).simplify == .mul (.col 0) (.lit 0)
#guard (Pred.and (.const true) selective).simplify == selective
#guard (Pred.neg (.neg selective)).simplify == selective
#guard eval db (selectedGraph opt (.window {functions := [.rowNumber]} 0 :: q)) == [[8,1],[8,2],[10,3]]
#guard eval db (step pushDown [.filter (.gt (.abs (.col 0)) (.lit 2)) 0,
    .project [.mul (.lit (-1)) (.col 0)] 0, .scan "items"]) == [[-4],[-4],[-5]]

end SummonDB.Tests
