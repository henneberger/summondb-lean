import SummonDB.Semantics.Refinement
import SummonDB.DAG.Evaluation

namespace SummonDB.Tests.Semantics.Acceptance

open SummonDB
open SummonDB.DAG

private def emptyDB : DB := fun _ => []

/-! ## 1. NULL logic, NULL * 0, self-comparison, unknown vs false through negation/filtering -/

#guard (Expr.mul (.lit .null) (.lit 0)).eval [] == .null
#guard (Expr.mul (.col 0) (.lit 0)).eval [.null] == .null
#guard (Expr.mul (.lit 0) (.col 0)).eval [.null] == .null
#guard (Expr.add (.col 0) (.lit 5)).eval [.null] == .null
#guard (Expr.abs (.col 0)).eval [.null] == .null

-- Self-comparison on NULL vs non-NULL
#guard (Pred.eq (.col 0) (.col 0)).eval [.null] == none
#guard (Pred.eq (.col 0) (.col 0)).eval [5] == some true
#guard test (.eq (.col 0) (.col 0)) [.null] == false
#guard test (.neg (.eq (.col 0) (.col 0))) [.null] == false
#guard (Pred.notDistinct (.col 0) (.col 0)).eval [.null] == some true
#guard test (.notDistinct (.col 0) (.col 0)) [.null] == true

-- Unknown vs false through negation and filtering
#guard Truth.accept none == false
#guard Truth.accept (some false) == false
#guard Truth.accept (Truth.neg none) == false
#guard Truth.accept (Truth.neg (some false)) == true
#guard Truth.and none (some false) == some false
#guard Truth.and none (some true) == none
#guard Truth.or none (some true) == some true
#guard Truth.or none (some false) == none

private def nullRows : Table := [[1], [.null], [2]]
#guard nullRows.filter (test (.eq (.col 0) (.col 0))) == [[1], [2]]
#guard nullRows.filter (test (.neg (.eq (.col 0) (.col 0)))) == []
#guard nullRows.filter (test (.notDistinct (.col 0) (.col 0))) == [[1], [.null], [2]]
#guard nullRows.filter (test (.or (.eq (.col 0) (.lit 1)) (.isNull (.col 0)))) == [[1], [.null]]
#guard nullRows.filter (test (.neg (.eq (.col 0) (.lit 1)))) == [[2]]

/-! ## 2. Duplicate NULL keys across joins, set ops, grouping, and windows -/

private def dupNulls : Table := [[.null], [.null], [1]]
private def eq01 : Pred := .eq (.col 0) (.col 1)
private def nd01 : Pred := .notDistinct (.col 0) (.col 1)

-- SQL equality never matches NULLs; IS NOT DISTINCT FROM matches all 2x2 = 4 NULL pairs
#guard joinRows .inner eq01 dupNulls dupNulls == [[1, 1]]
#guard joinRows .inner nd01 dupNulls dupNulls ==
  [[.null, .null], [.null, .null], [.null, .null], [.null, .null], [1, 1]]
#guard joinRows (.left 1) eq01 [[.null], [.null]] [[.null]] == [[.null, .null], [.null, .null]]
#guard joinRows .semi eq01 [[.null], [.null], [1]] [[.null], [1]] == [[1]]
#guard joinRows .anti eq01 [[.null], [.null], [1]] [[.null], [1]] == [[.null], [.null]]

-- Grouping and window partitioning treat NULL keys as equal (one group / one partition)
#guard (Grouping.run {keys := [.col 0], calls := [{fn := .count}]} dupNulls) ==
  [[.null, 2], [1, 1]]
#guard (Window.run {partitionBy := [0], functions := [.rowNumber]} dupNulls) ==
  [[.null, 1], [.null, 2], [1, 1]]

-- Bag set ops treat identical NULL rows as matching elements
#guard matchBag true [[.null], [.null]] [[.null]] == [[.null]]
#guard matchBag false [[.null], [.null]] [[.null]] == [[.null]]
#guard setRows false [[.null], [.null]] == [[.null]]

/-! ## 3. Empty outer sides (left, right, full, semi, anti) -/

private def nonEmptyA : Table := [[1], [2]]
private def nonEmptyB : Table := [[3], [4]]

#guard joinRows (.left 1) (.const true) [] nonEmptyB == []
#guard joinRows (.left 1) (.const true) nonEmptyA [] == [[1, .null], [2, .null]]
#guard joinRows (.right 1) (.const true) [] nonEmptyB == [[.null, 3], [.null, 4]]
#guard joinRows (.right 1) (.const true) nonEmptyA [] == []
#guard joinRows (.full 1 1) (.const true) [] nonEmptyB == [[.null, 3], [.null, 4]]
#guard joinRows (.full 1 1) (.const true) nonEmptyA [] == [[1, .null], [2, .null]]
#guard joinRows (.full 1 1) (.const true) [] [] == []
#guard joinRows .semi (.const true) nonEmptyA [] == []
#guard joinRows .anti (.const true) nonEmptyA [] == nonEmptyA
#guard joinRows .semi (.const true) [] nonEmptyB == []
#guard joinRows .anti (.const true) [] nonEmptyB == []

/-! ## 4. Nonempty zero-column relations -/

private def twoEmptyRows : Table := [[], []]
private def threeEmptyRows : Table := [[], [], []]

#guard SummonDB.count twoEmptyRows == 2
#guard twoEmptyRows.filter (test (.const true)) == [[], []]
#guard nonEmptyA.map (SummonDB.project []) == [[], []]
#guard joinRows .inner (.const true) twoEmptyRows threeEmptyRows == List.replicate 6 []
#guard Grouping.run {calls := [{fn := .count}]} twoEmptyRows == [[2]]
#guard setRows false (twoEmptyRows ++ [[]]) == [[]]
#guard setRows true (twoEmptyRows ++ [[]]) == threeEmptyRows
#guard matchBag true twoEmptyRows [[]] == [[]]
#guard matchBag false twoEmptyRows [[]] == [[]]

/-! ## 5. Empty global aggregates vs grouped aggregates and grouping sets -/

private def allAggs : List AggCall :=
  [{fn := .count}, {fn := .countExpr (.col 0)}, {fn := .sum (.col 0)},
   {fn := .avg (.col 0)}, {fn := .min (.col 0)}, {fn := .max (.col 0)}]

-- Empty global aggregate emits 1 row: COUNT = 0, SUM/AVG/MIN/MAX = NULL
#guard Grouping.run {calls := allAggs} [] == [[0, 0, .null, .null, .null, .null]]
-- Grouped aggregate with nonempty key set emits 0 rows on empty input
#guard Grouping.run {keys := [.col 0], calls := [{fn := .count}]} [] == []
-- Empty grouping set `sets := some [[]]` emits 1 row on empty input
#guard Grouping.run {keys := [.col 0], sets := some [[]], calls := [{fn := .count}]} [] ==
  [[.null, 0]]
-- All-NULL input to aggregates: count = 2, countExpr = 0, sum/avg/min/max = NULL
#guard Grouping.run {calls := allAggs} [[.null], [.null]] ==
  [[2, 0, .null, .null, .null, .null]]
-- Distinct aggregate with filter
#guard (AggCall.run {fn := .sum (.col 0), distinct := true, filter := .gt (.col 0) (.lit 1)}
  [[1], [2], [2], [3], [.null]]) == 5

/-! ## 6. Tied rank boundaries (including NULL ties and nullsFirst) -/

private def rankWin (nf : Bool) : Window :=
  { order := [{col := 0, nullsFirst := nf}]
    functions := [.rowNumber, .rank, .denseRank] }

#guard Window.run (rankWin false) [[1], [2], [2], [3]] ==
  [[1, 1, 1, 1], [2, 2, 2, 2], [2, 3, 2, 2], [3, 4, 4, 3]]
#guard Window.run (rankWin false) [[1], [.null], [.null]] ==
  [[1, 1, 1, 1], [.null, 2, 2, 2], [.null, 3, 2, 2]]
#guard Window.run (rankWin true) [[1], [.null], [.null]] ==
  [[.null, 1, 1, 1], [.null, 2, 1, 1], [1, 3, 3, 2]]

/-! ## 7. Invalid offsets (row column, sort offset, lag/lead fallback) -/

#guard ([Cell.null] : Row)[0]? == some .null
#guard ([Cell.null] : Row)[1]? == none
#guard Row.atCol [10] 5 == .null
#guard (Node.sort [] 10 (some 2) 0).exec emptyDB (fun _ => [[1], [2]]) == []
#guard Window.run {functions := [.lag 0 5 (.num (-1)), .lead 0 5 (.num (-2))]} [[10], [20]] ==
  [[10, .num (-1), .num (-2)], [20, .num (-1), .num (-2)]]

/-! ## 8. Duplicate updates (`tableModify .update`) -/

private def dupDB : DB := fun _ => [[1], [1], [2]]
private def updTo9 : Modification := .update (.const true) [.lit 9]

-- 1 copy of [1] in input updates exactly 1 copy in old
#guard (Node.tableModify "t" updTo9 0).exec dupDB (fun _ => [[1]]) == [[9], [1], [2]]
-- 2 copies of [1] in input update both copies in old
#guard (Node.tableModify "t" updTo9 0).exec dupDB (fun _ => [[1], [1]]) == [[9], [9], [2]]
-- Extra input copies beyond multiplicity in old do not invent extra rows
#guard (Node.tableModify "t" updTo9 0).exec dupDB (fun _ => [[2], [2]]) == [[1], [1], [9]]
-- Reordered input bag yields identical update output
#guard (Node.tableModify "t" updTo9 0).exec dupDB (fun _ => [[1], [2]]) ==
       (Node.tableModify "t" updTo9 0).exec dupDB (fun _ => [[2], [1]])

/-! ## 9. Overlapping window frames (`rows` and `range`) -/

private def slidingRowsWin : Window :=
  { order := [{col := 0}]
    functions := [.aggregate {fn := .sum (.col 0)} (.rows (some (-1)) (some 1))] }

private def slidingRangeWin : Window :=
  { order := [{col := 0}]
    functions := [.aggregate {fn := .sum (.col 0)} (.range (some (-1)) (some 1))] }

#guard Window.run slidingRowsWin [[1], [2], [3], [4]] ==
  [[1, 3], [2, 6], [3, 9], [4, 7]]
#guard Window.run slidingRangeWin [[1], [2], [2], [4]] ==
  [[1, 5], [2, 5], [2, 5], [4, 4]]

/-! ## 10. Termination of bounded recursion (`repeatUnion`) -/

private def cycleLinks : Table := [[1, 2], [2, 1]]
private def cycleStep (all : Bool) (lim : Nat) : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 2], all := all, limit := lim }

-- Set fixpoint terminates early on cycle
#guard (cycleStep false 10).run [[1]] cycleLinks == [[1], [2]]
-- Bag recursion (`all := true`) terminates at explicit bound `limit`
#guard (cycleStep true 3).run [[1]] cycleLinks == [[1], [2], [1], [2]]
-- Zero limit returns initialized seed immediately
#guard (cycleStep false 0).run [[1], [1]] cycleLinks == [[1]]
#guard (cycleStep true 0).run [[1], [1]] cycleLinks == [[1], [1]]

/-! ## 11. Classifier checks & shared-consumer order-sensitivity case -/

#guard (Node.filter (.const true) 0).preservesBag == true
#guard (Node.project [.col 0] 0).preservesBag == true
#guard (Node.join .inner (.const true) 0 1).preservesBag == true
#guard (Node.aggregate {calls := [{fn := .count}]} 0).preservesBag == true
#guard (Node.sort [{col := 0}] 0 none 0).preservesBag == true
#guard (Node.sort [] 0 (some 1) 0).preservesBag == false
#guard (Node.sort [] 0 (some 1) 0).orderSensitive == true
#guard (Node.sort [] 1 none 0).orderSensitive == true
#guard (Node.window {functions := [.rowNumber]} 0).orderSensitive == true
#guard (Node.matchRows [.const true] 0).orderSensitive == true
#guard (Node.asofJoin {condition := .const true, leftTime := 0, rightTime := 0} 0 1).orderSensitive == true
#guard (Node.correlate .inner (.const true) (some 1) 0 1).orderSensitive == true
#guard (Node.correlate .inner (.const true) none 0 1).preservesBag == true
#guard (Node.minus true 0 1).preservesBag == true
#guard (Node.minus true 0 1).preservesSet == false
#guard (Node.minus false 0 1).preservesSet == true

-- Shared producer feeding BOTH a bag-insensitive consumer (sum) and an order-sensitive consumer (LIMIT 1).
-- Replacing producer [[1], [2]] with bag-equivalent [[2], [1]] preserves the aggregate consumer
-- while breaking the LIMIT 1 consumer!
private def sharedGraph (producer : Node) : Graph :=
  [ .join .inner (.const true) 0 1
  , .aggregate {calls := [{fn := .sum (.col 0)}]} 1
  , .sort [] 0 (some 1) 0
  , producer ]

#guard eval emptyDB (sharedGraph (.values [.number] [[1], [2]])) == [[3, 1]]
#guard eval emptyDB (sharedGraph (.values [.number] [[2], [1]])) == [[3, 2]]
#guard eval emptyDB (sharedGraph (.values [.number] [[1], [2]])) !=
       eval emptyDB (sharedGraph (.values [.number] [[2], [1]]))

/-! ## 12. Compositional theorem checks (no sorry, pure Lean proofs) -/

example (p : Pred) (es : List Expr) (t : Table) :
    ExactEq ((t.map (SummonDB.project es)).filter (test p))
            ((t.filter (test (p.mapExpr (Expr.substCols es)))).map (SummonDB.project es)) :=
  FilterLaws.filter_project p es t

example (a b : Pred) (t : Table) :
    ExactEq ((t.filter (test a)).filter (test b))
            ((t.filter (test b)).filter (test a)) :=
  FilterLaws.filter_comm a b t

example (p : Row → Bool) (t : Table) :
    ExactEq (t.eraseDups.filter p) ((t.filter p).eraseDups) :=
  FilterLaws.filter_eraseDups p t

example (t₁ t₂ : Table) (h : SetEq t₁ t₂) :
    BagEq (setRows false t₁) (setRows false t₂) :=
  setRows_false_set_to_bag h

example (P : DB → Prop) (f g : DB → Table) (h : RelUnder P .exact f g) :
    RelUnder P .set f g :=
  RelUnder.weaken_obs (Observation.exact_refines .set) h

example (db : DB) (p : Pred) (a b : Nat → Table)
    (h : BagEq (a 0) (b 0)) :
    BagEq ((Node.filter p 0).exec db a) ((Node.filter p 0).exec db b) :=
  Node.exec_bag_congr db (.filter p 0) rfl a b (fun i hi => by
    simp [Node.refs] at hi
    subst hi
    exact h)

example (db : DB) (spec : Grouping) (a b : Nat → Table)
    (h : BagEq (a 0) (b 0)) :
    BagEq ((Node.aggregate spec 0).exec db a) ((Node.aggregate spec 0).exec db b) :=
  Node.exec_bag_congr db (.aggregate spec 0) rfl a b (fun i hi => by
    simp [Node.refs] at hi
    subst hi
    exact h)

example : ∃ t₁ t₂ : Table, BagEq t₁ t₂ ∧
    ¬ SetEq ((Node.sort [] 0 (some 1) 0).exec emptyDB (fun _ => t₁))
            ((Node.sort [] 0 (some 1) 0).exec emptyDB (fun _ => t₂)) :=
  sort_limit_not_bag_congr

example : ∃ keys t₁ t₂, OrderModuloTies keys t₁ t₂ ∧
    ¬ SetEq ((Node.sort keys 0 (some 1) 0).exec emptyDB (fun _ => t₁))
            ((Node.sort keys 0 (some 1) 0).exec emptyDB (fun _ => t₂)) :=
  sort_tied_limit_not_orderModuloTies_congr

example : ∃ t₁ t₂ : Table, BagEq t₁ t₂ ∧
    ¬ SetEq ((Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => t₁))
            ((Node.window {functions := [.rowNumber]} 0).exec emptyDB (fun _ => t₂)) :=
  window_rowNumber_not_bag_congr

example : ∃ t₁ t₂ : Table, BagEq t₁ t₂ ∧
    ¬ SetEq ((Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => t₁))
            ((Node.matchRows [.eq (.col 0) (.lit 1), .eq (.col 0) (.lit 2)] 0).exec emptyDB (fun _ => t₂)) :=
  matchRows_not_bag_congr

example : ∃ l₁ l₂ : Table, SetEq l₁ l₂ ∧
    ¬ SetEq ((Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then l₁ else [[1]]))
            ((Node.minus true 0 1).exec emptyDB (fun i => if i == 0 then l₂ else [[1]])) :=
  minus_all_not_set_congr

end SummonDB.Tests.Semantics.Acceptance
