import SummonDB.Tests.Driver
import SummonDB

namespace SummonDB.Tests.Relational
open DAG

def schema : Schema := [.number]
def sources : Schemas := fun s => if s == "t" then some schema else none
def db : DB := fun _ => [[1],[2],[2],[.null]]
def opt : Optimizer := {stats := Stats.collect db}
def nums (xs : Table) : Node := .values schema xs
def eq : Pred := .eq (.col 0) (.col 1)
def a := nums [[1],[2],[2],[.null]]
def b := nums [[2],[3],[.null]]
def joined (k : JoinKind) : Graph := [.join k eq 0 1, a, b]

#guard eval db (joined .inner) == [[2,2],[2,2]]
#guard eval db (joined .semi) == [[2],[2]]
#guard eval db (joined .anti) == [[1],[.null]]
#guard eval db (joined (.left 1)) == [[1,.null],[2,2],[2,2],[.null,.null]]
#guard eval db (joined (.right 1)) == [[2,2],[2,2],[.null,3],[.null,.null]]
#guard eval db (joined (.full 1 1)) == [[1,.null],[2,2],[2,2],[.null,.null],[.null,3],[.null,.null]]
#guard eval db [.correlate .inner eq (some 1) 0 1, b, a] == [[2,2]]
#guard eval db [.intersect true 0 1, a, b] == [[2],[.null]]
#guard eval db [.minus true 0 1, a, b] == [[1],[2]]
#guard eval db [.minus false 0 1, a, b] == [[1]]
#guard eval db [.union false 0 1, a, b] == [[1],[2],[.null],[3]]
#guard eval db [.sort [{col := 0, descending := true}] 1 (some 2) 0, a] == [[2],[1]]
#guard eval db [.sortExchange (.hash [0]) [{col := 0}] 0, .exchange .single 0,
  .tableSpool 0, nums [[2],[1]]] == [[1],[2]]
#guard eval db [.tableFunctionScan (.series 5 0 (-2))] == [[5],[3],[1]]
#guard eval db [.uncollect 0 true 0, .values [.array .number] [[.array [.num 3,.num 2]]]] ==
  [[3,1],[2,2]]
#guard eval db [.snapshot 0 1 5 0, .values [.number,.number] [[1,5],[5,8],[6,.null]]] == [[5,8]]
#guard eval db [.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0,a] == [[1,2]]
#guard eval db [.asofJoin {condition := .const true, leftTime := 0, rightTime := 0, rightWidth := some 1}
    0 1, nums [[1],[4]], nums [[3],[2]]] == [[1,.null],[4,3]]
#guard eval db [.tableModify "t" .delete 0, nums [[2]]] == [[1],[2],[.null]]
#guard eval db [.tableModify "t" .insert 0, nums [[9]]] == db "t" ++ [[9]]
#guard eval db [.tableModify "t" (.update (.const true) [.lit 9]) 0, nums [[1]]] ==
  [[9],[2],[2],[.null]]

def closure : Graph :=
  [.repeatUnion {condition := eq, project := [.col 2], limit := 8} 0 1,
   nums [[1]], .values [.number,.number] [[1,2],[2,3],[3,1]]]
#guard eval db closure == [[1],[2],[3]]
#guard validate sources closure == some schema
#guard eval db (selectedGraph opt closure) == eval db closure

def stats : Grouping := { calls := [
  {fn := .count}, {fn := .countExpr (.col 0)}, {fn := .sum (.col 0)},
  {fn := .avg (.col 0)}, {fn := .min (.col 0)}, {fn := .max (.col 0)},
  {fn := .sum (.col 0), distinct := true}, {fn := .count, filter := .isNull (.col 0)}] }
#guard eval db [.aggregate stats 0, a] == [[4,3,5,.num (5/3),1,2,3,1]]
#guard eval db [.aggregate stats 0, nums []] == [[0,0,.null,.null,.null,.null,.null,0]]
#guard eval db [.aggregate {keys := [.col 0], sets := some [[0],[]], calls := [{fn := .count}]} 0,a] ==
  [[1,1],[2,2],[.null,1],[.null,4]]

def win : Window := {order := [{col := 0}], functions :=
  [.rowNumber,.rank,.denseRank,.lead 0 1 .null,.lag 0 1 .null,
    .aggregate {fn := .sum (.col 0)} (.rows none (some 0)),
    .aggregate {fn := .sum (.col 0)} (.range none (some 0))]}
#guard eval db [.window win 0, nums [[2],[1],[3],[2]]] ==
  [[1,1,1,1,2,.null,1,1],[2,2,2,2,2,1,3,5],[2,3,2,2,3,2,5,5],[3,4,4,3,.null,2,8,8]]
#guard validate sources [.window win 0, a] == some (List.replicate 8 .number)
#guard validate sources [.project [.col 1] 0, a] == none
#guard validate sources [.filter (.gt (.col 1) (.lit 1)) 0, a] == none
#guard validate sources [.union true 0 1, a, .values [.scalar .text] [[.text "a"]]] == none
#guard validate sources (joined (.left 2)) == none
#guard validate sources [.sort [{col := 9}] 0 none 0, a] == none
#guard validate sources [.window { functions := [.aggregate {fn := .count} (.rows (some 1) (some 0))]} 0,a] == none
#guard validate sources [.values schema [[.text "bad"]]] == none
#guard singletonPlan opt sources [.scan "missing"] == none
#guard singletonPlan opt sources [.filter (.const true) 0, a] == some [a]
#guard singletonPlan opt sources [.project [.col 99] 0,a] == none
#guard (Pred.eq (.lit .null) (.lit .null)).simplify == .unknown
#guard (Pred.notDistinct (.lit .null) (.lit .null)).simplify == .const true
#guard (Pred.and .unknown (.const false)).eval [] == some false
#guard (Pred.or .unknown (.const true)).eval [] == some true
#guard (Pred.neg .unknown).eval [] == none
#guard (Expr.mul (.lit .null) (.lit 0)).simplify == .lit .null

def shared : Graph := [.union true 0 1, .filter (.gt (.col 0) (.lit 1)) 0, .union true 0 1, a,b]
#guard eval db (step pushDown shared) == eval db shared
#guard validate sources (step pushDown shared) == some schema
#guard eval db (selectedGraph opt shared (some 2)) == eval db shared
#guard step pushDown (.filter (.isNull (.col 1)) 0 :: joined (.left 1)) ==
  (.filter (.isNull (.col 1)) 0 :: joined (.left 1))

def folded : Graph := [.aggregate {calls := [{fn := .sum (.add (.lit 2) (.lit 3))}]} 0,a]
#guard step simplify folded == [.aggregate {calls := [{fn := .sum (.lit 5)}]} 0,a]
#guard eval db (selectedGraph opt folded) == [[20]]
#guard eval db [.tableModify "t" (.update (.const true) [.lit 7]) 0, nums [[2]]] ==
  [[1],[7],[2],[.null]]
#guard eval db [.window {partitionBy := [0], functions := [.rowNumber]} 0,a] ==
  [[1,1],[2,1],[2,2],[.null,1]]
#guard eval db [.minus true 0 1, a, nums [[2]]] == [[1],[2],[.null]]
#guard eval db [.aggregate {calls := [{fn := .sum (.col 0)}]} 0, nums [[.null]]] == [[.null]]
#guard aggregateNumbers opt [.avg (.col 0), .sum (.col 0)] [.union true 0 1, a,b] db ==
  [some 2, some 10]

end SummonDB.Tests.Relational
