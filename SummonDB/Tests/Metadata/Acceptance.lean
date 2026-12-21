import SummonDB.Tests.Metadata.Cache
import SummonDB.Tests.Metadata.Relational
import SummonDB.Metadata.Cardinality
import SummonDB.Metadata.Cardinality.Deductions
import SummonDB.Metadata.Cardinality.ReverseTransfer
import SummonDB.Metadata.Cardinality.MatchDeductions
import SummonDB.Optimizer.Evidence
import SummonDB.Optimizer.Result.Conditional
import SummonDB.Statistics.Cardinality
import SummonDB.DAG.Validation

namespace SummonDB.Tests.Metadata.Acceptance
open DAG

/-! ## Fixtures -/

private def schema1 : Schema := [.number]
private def nums (xs : Table) : Node := .values schema1 xs
private def tEmpty : Node := nums []
private def tOne : Node := nums [[1]]
private def tThree : Node := nums [[1], [2], [2]]
private def tFour : Node := nums [[1], [2], [2], [.null]]
private def eq01 : Pred := .eq (.col 0) (.col 1)
private def gt1 : Pred := .gt (.col 0) (.lit 1)

private def sampleDB : DB
  | "empty" => []
  | "one" => [[42]]
  | "items" => [[1], [2], [2], [.null]]
  | "small" => [[2], [3]]
  | _ => [[10], [20], [30]]

private def sampleBounds : TableBounds :=
  TableBounds.ofList [
    ("empty", CardBound.exact 0),
    ("one", CardBound.exact 1),
    ("items", CardBound.between 2 5),
    ("small", CardBound.exact 2)
  ]

private theorem sampleBounds_holds : sampleBounds.holds sampleDB := by
  intro name
  by_cases h1 : name = "empty"
  · subst h1; exact ⟨by decide, fun u hu => by simp [sampleBounds, TableBounds.ofList, CardBound.exact] at hu; subst hu; decide⟩
  · by_cases h2 : name = "one"
    · subst h2; exact ⟨by decide, fun u hu => by simp [sampleBounds, TableBounds.ofList, CardBound.exact] at hu; subst hu; decide⟩
    · by_cases h3 : name = "items"
      · subst h3; exact ⟨by decide, fun u hu => by simp [sampleBounds, TableBounds.ofList, CardBound.between] at hu; subst hu; decide⟩
      · by_cases h4 : name = "small"
        · subst h4; exact ⟨by decide, fun u hu => by simp [sampleBounds, TableBounds.ofList, CardBound.exact] at hu; subst hu; decide⟩
        · have hf : (sampleBounds name) = CardBound.unknown := by
            simp [sampleBounds, TableBounds.ofList, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
          rw [hf]
          exact CardBound.holds_unknown _

/-! ## Scans, Values, and Table Functions -/

#guard graphCardBound TableBounds.none [.scan "items"] == CardBound.unknown
#guard graphCardBound sampleBounds [.scan "empty"] == CardBound.exact 0
#guard graphCardBound sampleBounds [.scan "one"] == CardBound.exact 1
#guard graphCardBound sampleBounds [.scan "items"] == CardBound.between 2 5
#guard graphCardBound sampleBounds [.scan "unknown_tbl"] == CardBound.unknown
#guard graphCardBound TableBounds.none [tEmpty] == CardBound.exact 0
#guard graphCardBound TableBounds.none [tFour] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.tableFunctionScan (.series 1 5 2)] == CardBound.exact 3
#guard graphCardBound TableBounds.none [.tableFunctionScan (.series 5 1 2)] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.tableFunctionScan (.series 1 5 0)] == CardBound.exact 0

/-! ## Predicate Classification, Filter, Project, and Calc -/

#guard Pred.staticStatus (.const true) == .alwaysTrue
#guard Pred.staticStatus (.const false) == .alwaysFalse
#guard Pred.staticStatus .unknown == .alwaysUnknown
#guard Pred.staticStatus (.neg .unknown) == .alwaysUnknown
#guard Pred.staticStatus (.neg (.const false)) == .alwaysTrue
#guard Pred.staticStatus (.notDistinct (.col 0) (.col 0)) == .alwaysTrue
#guard Pred.staticStatus (.eq (.col 0) (.col 0)) == .maybe
#guard Pred.staticStatus (.eq (.col 0) (.lit .null)) == .alwaysUnknown
#guard Pred.staticStatus (.gt (.col 0) (.col 0)) == .alwaysUnsat
#guard Pred.staticStatus (.gt (.lit 5) (.lit 2)) == .alwaysTrue
#guard Pred.staticStatus (.gt (.lit 2) (.lit 5)) == .alwaysFalse
#guard Pred.staticStatus (.isNull (.lit .null)) == .alwaysTrue
#guard Pred.staticStatus (.isNull (.lit 1)) == .alwaysFalse
#guard Pred.staticStatus (.and gt1 (.const false)) == .alwaysFalse
#guard Pred.staticStatus (.or gt1 (.const true)) == .alwaysTrue

#guard graphCardBound TableBounds.none [.project [.col 0, .lit 1] 0, tFour] == CardBound.exact 4
#guard graphCardBound sampleBounds [.project [.col 0] 0, .scan "items"] == CardBound.between 2 5
#guard graphCardBound TableBounds.none [.filter gt1 0, tFour] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.filter (.const true) 0, tFour] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.filter (.notDistinct (.col 0) (.col 0)) 0, tFour] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.filter (.const false) 0, tFour] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.filter .unknown 0, tFour] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.filter (.eq (.col 0) (.lit .null)) 0, .scan "items"] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.filter (.gt (.col 0) (.col 0)) 0, .scan "items"] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.calc gt1 [.col 0] 0, tFour] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.calc (.const false) [.col 0] 0, .scan "items"] == CardBound.exact 0

/-! ## Sort, Offset, and Limit (Fetch) -/

-- LIMIT on an unconstrained scan still certifies a finite upper bound.
#guard graphCardBound TableBounds.none [.sort [] 0 (some 5) 0, .scan "items"] == CardBound.atMost 5
#guard graphCardBound TableBounds.none [.sort [] 0 (some 0) 0, .scan "items"] == CardBound.exact 0
-- LIMIT 1 on a guaranteed non-empty table certifies an exact singleton.
#guard graphCardBound sampleBounds [.sort [] 0 (some 1) 0, .scan "items"] == CardBound.exact 1
#guard (graphCardBound sampleBounds [.sort [] 0 (some 1) 0, .scan "items"]).isSingleton == true
-- OFFSET + LIMIT arithmetic.
#guard graphCardBound TableBounds.none [.sort [{ col := 0 }] 1 (some 2) 0, tFour] == CardBound.exact 2
#guard graphCardBound TableBounds.none [.sort [{ col := 0 }] 4 none 0, tFour] == CardBound.exact 0
#guard graphCardBound sampleBounds [.sort [{ col := 0 }] 1 (some 3) 0, .scan "items"] == CardBound.between 1 3
#guard graphCardBound sampleBounds [.sort [{ col := 0 }] 5 none 0, .scan "items"] == CardBound.exact 0

/-! ## Joins and Correlate (All 6 JoinKinds + Empty + Outer Null Extension + Self-Join) -/

-- Inner join
#guard graphCardBound TableBounds.none [.join .inner eq01 0 1, tFour, tThree] == CardBound.atMost 12
#guard graphCardBound TableBounds.none [.join .inner (.const true) 0 1, tFour, tThree] == CardBound.exact 12
#guard graphCardBound TableBounds.none [.join .inner (.const false) 0 1, .scan "items", .scan "small"] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.join .inner eq01 0 1, .scan "items", tEmpty] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.join .inner eq01 0 1, tEmpty, .scan "items"] == CardBound.exact 0
-- Self-join on shared producer
#guard graphCardBound TableBounds.none [.join .inner eq01 0 0, tFour] == CardBound.atMost 16
#guard graphCardBound TableBounds.none [.join (.left 1) eq01 0 0, tFour] == CardBound.between 4 16

-- Semi join
#guard graphCardBound TableBounds.none [.join .semi eq01 0 1, tFour, tThree] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.join .semi eq01 0 1, .scan "items", tEmpty] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.join .semi (.const true) 0 1, tFour, tOne] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.join .semi .unknown 0 1, .scan "items", tThree] == CardBound.exact 0

-- Anti join
#guard graphCardBound TableBounds.none [.join .anti eq01 0 1, tFour, tThree] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.join .anti eq01 0 1, tFour, tEmpty] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.join .anti (.const false) 0 1, tFour, .scan "items"] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.join .anti (.const true) 0 1, .scan "items", tOne] == CardBound.exact 0

-- Left outer join (null extension preserves left lower bound)
#guard graphCardBound TableBounds.none [.join (.left 1) eq01 0 1, tFour, tThree] == CardBound.between 4 12
#guard graphCardBound TableBounds.none [.join (.left 1) eq01 0 1, tFour, tEmpty] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.join (.left 1) eq01 0 1, tEmpty, .scan "items"] == CardBound.exact 0
#guard graphCardBound sampleBounds [.join (.left 1) eq01 0 1, .scan "items", .scan "unknown"] == CardBound.atLeast 2

-- Right outer join (null extension preserves right lower bound when fetch = none)
#guard graphCardBound TableBounds.none [.join (.right 1) eq01 0 1, tFour, tThree] == CardBound.between 3 12
#guard graphCardBound TableBounds.none [.join (.right 1) eq01 0 1, tEmpty, tThree] == CardBound.exact 3
#guard graphCardBound TableBounds.none [.join (.right 1) (.const false) 0 1, .scan "items", tThree] == CardBound.exact 3
#guard graphCardBound TableBounds.none [.join (.right 1) (.const true) 0 1, tFour, tThree] == CardBound.exact 12

-- Full outer join (null extension preserves max(l, r) lower bound and max(l+r, l*r) upper bound)
#guard graphCardBound TableBounds.none [.join (.full 1 1) eq01 0 1, tFour, tThree] == CardBound.between 4 12
#guard graphCardBound TableBounds.none [.join (.full 1 1) eq01 0 1, tOne, tOne] == CardBound.between 1 2
#guard graphCardBound TableBounds.none [.join (.full 1 1) (.const false) 0 1, tFour, tThree] == CardBound.exact 7
#guard graphCardBound TableBounds.none [.join (.full 1 1) eq01 0 1, tEmpty, tThree] == CardBound.exact 3
#guard graphCardBound TableBounds.none [.join (.full 1 1) eq01 0 1, tFour, tEmpty] == CardBound.exact 4

-- Correlate with fetch cap
#guard graphCardBound TableBounds.none [.correlate .inner eq01 (some 1) 0 1, tFour, .scan "items"] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.correlate .inner eq01 (some 0) 0 1, .scan "items", .scan "small"] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.correlate (.left 1) eq01 (some 1) 0 1, tFour, .scan "items"] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.correlate (.right 1) eq01 (some 1) 0 1, tOne, tThree] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.correlate (.full 1 1) eq01 (some 1) 0 1, tFour, tThree] == CardBound.between 4 7

/-! ## Set Operations (Duplicate-Preserving vs Distinct) -/

#guard graphCardBound TableBounds.none [.union true 0 1, tFour, tThree] == CardBound.exact 7
#guard graphCardBound TableBounds.none [.union false 0 1, tFour, tThree] == CardBound.between 1 7
#guard graphCardBound TableBounds.none [.union false 0 1, tEmpty, tEmpty] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.intersect true 0 1, .scan "items", tThree] == CardBound.atMost 3
#guard graphCardBound TableBounds.none [.intersect false 0 1, tFour, tThree] == CardBound.atMost 3
#guard graphCardBound TableBounds.none [.intersect true 0 1, .scan "items", tEmpty] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.minus true 0 1, tFour, tThree] == CardBound.between 1 4
#guard graphCardBound TableBounds.none [.minus false 0 1, tFour, tThree] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.minus false 0 1, tFour, tEmpty] == CardBound.between 1 4
#guard graphCardBound TableBounds.none [.minus true 0 1, tFour, .scan "items"] == CardBound.atMost 4

/-! ## Aggregates (Global, GROUP BY, GROUPING SETS) -/

private def globalCount : Grouping := { calls := [{ fn := .count }] }
private def groupBy0 : Grouping := { keys := [.col 0], calls := [{ fn := .count }] }
private def groupingSets : Grouping := { keys := [.col 0], sets := some [[0], []], calls := [{ fn := .count }] }
private def emptySets : Grouping := { keys := [.col 0], sets := some [], calls := [{ fn := .count }] }

-- Global aggregate always returns exactly 1 row, even on an empty table or unconstrained scan.
#guard graphCardBound TableBounds.none [.aggregate globalCount 0, tEmpty] == CardBound.exact 1
#guard graphCardBound TableBounds.none [.aggregate globalCount 0, .scan "items"] == CardBound.exact 1
-- GROUP BY preserves emptiness and guarantees 1..u on non-empty tables.
#guard graphCardBound TableBounds.none [.aggregate groupBy0 0, tEmpty] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.aggregate groupBy0 0, tFour] == CardBound.between 1 4
#guard graphCardBound TableBounds.none [.aggregate groupBy0 0, .scan "items"] == CardBound.unknown
-- GROUPING SETS ((0), ()) sums bounds across sets.
#guard graphCardBound TableBounds.none [.aggregate groupingSets 0, tEmpty] == CardBound.exact 1
#guard graphCardBound TableBounds.none [.aggregate groupingSets 0, tFour] == CardBound.between 2 5
#guard graphCardBound TableBounds.none [.aggregate groupingSets 0, .scan "items"] == CardBound.atLeast 1
#guard graphCardBound TableBounds.none [.aggregate emptySets 0, .scan "items"] == CardBound.exact 0

/-! ## Window, Exchange, Spool, Snapshot, AsOf, Uncollect, MatchRows, RepeatUnion, TableModify -/

private def winSpec : Window := { partitionBy := [0], order := [{ col := 0 }], functions := [.rowNumber] }
#guard graphCardBound TableBounds.none [.window winSpec 0, tFour] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.exchange .single 0, .sortExchange (.hash [0]) [{ col := 0 }] 0, .tableSpool 0, tFour] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.snapshot 0 1 5 0, tFour] == CardBound.atMost 4

private def asofLeft : AsOf := { condition := .const true, leftTime := 0, rightTime := 0, rightWidth := some 1 }
private def asofInner : AsOf := { condition := .const true, leftTime := 0, rightTime := 0, rightWidth := none }
#guard graphCardBound TableBounds.none [.asofJoin asofLeft 0 1, tFour, .scan "items"] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.asofJoin asofInner 0 1, tFour, .scan "items"] == CardBound.atMost 4
#guard graphCardBound TableBounds.none [.asofJoin asofInner 0 1, .scan "items", tEmpty] == CardBound.exact 0

-- Conservative fallbacks for uncollect (except empty input).
#guard graphCardBound TableBounds.none [.uncollect 0 true 0, tOne] == CardBound.unknown
#guard graphCardBound TableBounds.none [.uncollect 0 true 0, tEmpty] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.matchRows [.const true] 0, tFour] == {upper := some 4}
#guard graphCardBound TableBounds.none [.matchRows [] 0, tFour] == CardBound.exact 0

-- RepeatUnion (recursive closure)
private def iter2 : Iteration := { condition := eq01, project := [.col 0], all := false, limit := 2 }
private def iter0 : Iteration := { condition := eq01, project := [.col 0], all := true, limit := 0 }
#guard graphCardBound TableBounds.none [.repeatUnion iter2 0 1, tEmpty, .scan "items"] == CardBound.exact 0
#guard graphCardBound TableBounds.none [.repeatUnion iter0 0 1, tFour, .scan "items"] == CardBound.exact 4
#guard graphCardBound TableBounds.none [.repeatUnion iter2 0 1, tOne, tThree] == CardBound.between 1 13
#guard graphCardBound TableBounds.none [.repeatUnion iter2 0 1, tFour, .scan "items"] == CardBound.atLeast 1

-- TableModify under explicit TableBounds
#guard graphCardBound sampleBounds [.tableModify "items" .insert 0, tOne] == CardBound.between 3 6
#guard graphCardBound sampleBounds [.tableModify "items" .delete 0, tOne] == CardBound.between 1 5
#guard graphCardBound sampleBounds [.tableModify "items" (.update (.const true) [.lit 0]) 0, tThree] == CardBound.between 2 5

/-! ## Shared-Producer & Diamond DAG Tests -/

-- Diamond: shared scan feeds (1) LIMIT 2 branch and (2) unbounded filter branch.
-- Intersecting them recovers a certified upper bound of 2; unioning loses the upper bound.
private def sharedBase : Graph := [.scan "items"]
private def diamondIntersect : Graph :=
  [ .intersect true 0 1,
    .sort [] 0 (some 2) 1,
    .filter gt1 0,
    .scan "items" ]
private def diamondUnion : Graph :=
  [ .union true 0 1,
    .sort [] 0 (some 2) 1,
    .filter gt1 0,
    .scan "items" ]
-- Diamond where one branch becomes empty via contradiction while the sibling stays non-empty.
private def diamondOneEmptyInner : Graph :=
  [ .join .inner eq01 0 1,
    .filter (.const false) 1,
    .project [.col 0] 0,
    .scan "items" ]
private def diamondOneEmptyLeft : Graph :=
  [ .join (.left 1) eq01 1 0,
    .filter (.const false) 1,
    .project [.col 0] 0,
    .scan "items" ]

#guard valid diamondIntersect
#guard valid diamondUnion
#guard valid diamondOneEmptyInner
#guard valid diamondOneEmptyLeft

#guard graphCardBound TableBounds.none diamondIntersect == CardBound.atMost 2
#guard graphCardBound TableBounds.none diamondUnion == CardBound.unknown
#guard graphCardBound sampleBounds diamondUnion == CardBound.between 2 7
#guard graphCardBound TableBounds.none diamondOneEmptyInner == CardBound.exact 0
#guard graphCardBound sampleBounds diamondOneEmptyLeft == CardBound.between 2 5

-- Verify per-node bounds in `cardBounds` align with DAG offsets.
#guard cardBounds TableBounds.none diamondIntersect ==
  [CardBound.atMost 2, CardBound.atMost 2, CardBound.unknown, CardBound.unknown]

-- Check evaluated results satisfy derived bounds on concrete DB.
#guard (eval sampleDB diamondIntersect).length ≤ 2
#guard (eval sampleDB diamondOneEmptyInner).length == 0
#guard 2 ≤ (eval sampleDB diamondOneEmptyLeft).length && (eval sampleDB diamondOneEmptyLeft).length ≤ 5

/-! ## Proof-Producing Queries and Adversarial Counterexamples -/

/-- Proof-producing query: emptiness of an inner join with an empty branch holds for ALL databases. -/
theorem diamondOneEmptyInner_always_empty (db : DB) :
    eval db diamondOneEmptyInner = [] :=
  eval_eq_nil_of_isEmpty (TableBounds.holds_none db) (by decide)

/-- Proof-producing query: global aggregate on any scan is always an exact singleton. -/
theorem globalCount_always_singleton (db : DB) (name : String) :
    (eval db [.aggregate globalCount 0, .scan name]).length = 1 :=
  eval_length_eq_one_of_isSingleton (TableBounds.holds_none db) rfl

/-- Proof-producing query: LIMIT 1 on any scan produces at most one row. -/
theorem limitOne_atMostOne (db : DB) (name : String) :
    (eval db [.sort [] 0 (some 1) 0, .scan name]).length ≤ 1 :=
  eval_length_le_one_of_atMostOne (TableBounds.holds_none db) rfl

/-- Proof-producing query: LIMIT 1 on a table certified non-empty is an exact singleton. -/
theorem limitOne_sampleItems_singleton :
    (eval sampleDB [.sort [] 0 (some 1) 0, .scan "items"]).length = 1 :=
  eval_length_eq_one_of_isSingleton sampleBounds_holds (by decide)

/-- Proof-producing query: exact cardinality of duplicate-preserving union of literals. -/
theorem unionAll_literals_exact (db : DB) :
    (eval db [.union true 0 1, tFour, tThree]).length = 7 :=
  eval_length_eq_of_exact? (TableBounds.holds_none db) (by decide)

/-- Proof-producing query: `diamondOneEmptyLeft` is guaranteed non-empty under `sampleBounds`. -/
theorem diamondOneEmptyLeft_nonEmpty :
    eval sampleDB diamondOneEmptyLeft ≠ [] :=
  eval_ne_nil_of_isNonEmpty sampleBounds_holds (by decide)

/-- Adversarial test: SQL `col 0 = col 0` is NOT a tautology because `NULL = NULL` is `UNKNOWN`,
    so filtering by it drops NULL rows and cannot preserve lower bounds. -/
theorem eq_self_drops_null_rows :
    eval sampleDB [.filter (.eq (.col 0) (.col 0)) 0, nums [[.null]]] = [] ∧
    graphCardBound TableBounds.none [.filter (.eq (.col 0) (.col 0)) 0, nums [[.null]]] =
      CardBound.atMost 1 := by
  decide

/-- Adversarial test: `correlate (.right w) p (some 1)` can output fewer rows than the right input,
    justifying why `joinCardBound` conservatively uses lower bound `0` when `fetch` is `some _`. -/
theorem correlate_right_fetch_breaks_right_lower_bound :
    let l : Table := [[1]]
    let r : Table := [[2], [3]]
    (joinRows (.right 1) (.const true) l r (some 1)).length < r.length := by
  decide

/-- Adversarial test: `uncollect` can expand a single row into arbitrarily many rows,
    justifying the conservative `unknown` upper bound when array/map lengths are unknown. -/
theorem uncollect_expands_single_row :
    let g : Graph := [.uncollect 0 false 0, .values [.array .number] [[.array [.num 1, .num 2, .num 3]]]]
    (eval sampleDB g).length = 3 ∧ graphCardBound TableBounds.none g = CardBound.unknown := by
  decide

/-- Adversarial test: global aggregate on an empty input still emits 1 row (`COUNT(*) = 0`). -/
theorem global_aggregate_empty_emits_one_row :
    eval sampleDB [.aggregate globalCount 0, tEmpty] = [[0]] := by
  decide

/-- Negative theorem: estimated `Stats` (`Node.cardinality`) can arbitrarily underestimate true
    evaluation cardinality, so estimated statistics CANNOT establish a certified upper bound
    (nor emptiness / at-most-one / uniqueness guarantees). -/
theorem estimated_stats_cannot_certify_upper_bound :
    ∃ (db : DB) (s : Stats) (g : Graph),
      read (tabulate (Node.cardinality s) g) 0 < (eval db g).length := by
  refine ⟨sampleDB, { rows := fun _ => 1, selectivity := fun _ => 1000 },
          [.filter gt1 0, .scan "items"], ?_⟩
  decide

/-- Negative theorem: estimated `Stats` (`Node.cardinality`) can also overestimate true evaluation
    cardinality, so estimated statistics CANNOT establish a certified lower bound or non-emptiness. -/
theorem estimated_stats_cannot_certify_lower_bound :
    ∃ (db : DB) (s : Stats) (g : Graph),
      (eval db g).length < read (tabulate (Node.cardinality s) g) 0 := by
  refine ⟨sampleDB, { rows := fun _ => 100, selectivity := fun _ => 5000 },
          [.filter gt1 0, .scan "empty"], ?_⟩
  decide

/-! ## Intermediate Proofs, Reverse Propagation & Counterexamples -/

-- Counts-plus-containment: `bagEq_of_count_le_and_length_eq`.
example : BagEq ([[.num 1], [.num 2], [.num 1]] : Table) [[.num 2], [.num 1], [.num 1]] :=
  bagEq_of_count_le_and_length_eq (by
    intro r
    by_cases h1 : r = [.num 1]
    · subst h1; decide
    · by_cases h2 : r = [.num 2]
      · subst h2; decide
      · have h0 : ([[.num 1], [.num 2], [.num 1]] : Table).count r = 0 :=
          List.count_eq_zero.mpr (by simp [h1, h2])
        omega) rfl

-- Filter identity from equal row counts: `filter_eq_self_of_length_eq`.
example :
    (([[.num 2], [.num 3]] : Table).filter (test gt1)) = [[.num 2], [.num 3]] :=
  filter_eq_self_of_length_eq (by decide)

-- Bounded forward + reverse worklist propagation:
-- filter `[100, ∞)` on output intersected with `[0, 100]` on input yields `exact 100` on input.
private def propFilterGraph : Graph := [.filter gt1 0, .scan "items"]

#guard propagateBoundsWorklist 4 propFilterGraph
    [(0, CardBound.atLeast 100), (1, CardBound.atMost 100)] ==
  some [CardBound.exact 100, CardBound.exact 100]

-- Contradiction in worklist propagation returns `none` (never certifies emptiness).
#guard propagateBoundsWorklist 4 propFilterGraph
    [(0, CardBound.atLeast 10), (1, CardBound.atMost 5)] == none

example (db : DB) :
    ¬ (∀ p b, (p, b) ∈ [(0, CardBound.atLeast 10), (1, CardBound.atMost 5)] →
      b.holds (read (tables db propFilterGraph) p)) :=
  not_init_holds_of_propagateBoundsWorklist_none 4 propFilterGraph _ (by decide) db

-- Contradictory certified meet returns `none`.
#guard CardBound.meetChecked (CardBound.atLeast 10) (CardBound.atMost 5) == none

-- Match-count structural consequences & counterexample.
example :
    UniqueKeyMatch eq01 ([[.num 1], [.num 2]] : Table) [[.num 2], [.num 3]] :=
  uniqueKeyMatch_of_inner_eq_semi (by decide)

example :
    ExactOneMatch eq01 ([[.num 1], [.num 2]] : Table) [[.num 1], [.num 2], [.num 3]] :=
  exactOneMatch_of_semi_eq_left_and_inner_eq_semi ⟨by decide, by decide⟩

example :
    ∃ (q : Pred) (L R : Table),
      L.length = 2 ∧
      (joinRows .inner q L R none).length = L.length ∧
      L.map (matchCount q R) = [0, 2] ∧
      ¬ (∀ l ∈ L, matchCount q R l ≤ 1) :=
  inner_eq_left_not_unique

-- Functional dependency from NULL-aware grouped distinct counts & counterexample.
example :
    (FunctionalDep.mk [0] 1).holds
      ([ [.num 1, .num 10], [.num 1, .num 10], [.num 2, .num 20] ] : Table) :=
  functionalDep_holds_of_groupedDistinct_eq [0] 1 _ (by decide)

example :
    ∀ r₁ ∈ ([ [.num 1, .num 10], [.num 2, .num 20] ] : Table),
    ∀ r₂ ∈ ([ [.num 1, .num 10], [.num 2, .num 20] ] : Table),
      [0].map (Row.atCol r₁) = [0].map (Row.atCol r₂) →
      [1].map (Row.atCol r₁) = [1].map (Row.atCol r₂) :=
  functionalDep_of_groupedDistinct_eq [0] [1] _ (by decide)

example :
    let t : Table := [[.num 1, .null], [.num 1, .num 7]]
    Statistics.compositeNDV t [0, 1] = 1 ∧
    Statistics.nonNullNDV t 0 = 1 ∧
    groupedDistinct [0, 1] t = 2 ∧
    groupedDistinct [0] t = 1 ∧
    ¬ (FunctionalDep.mk [0] 1).holds t :=
  nonNullCompositeNdv_not_fd

-- Q11 group-size bounds: `N = 31680, G = 29818 → max ≤ 1863, singletons ≥ 27956`.
example {gs : List Nat}
    (hpos : ∀ g ∈ gs, g ≥ 1) (hlen : gs.length = 29818) (hsum : gs.sum = 31680) :
    (∀ g ∈ gs, g ≤ 1863) ∧ 27956 ≤ gs.countP (· == 1) := by
  have h := groupSize_bounds hpos hlen hsum
  exact ⟨fun g hg => by have := h.1 g hg; omega, by have := h.2; omega⟩

-- Dense integral key certificate: `|S| = hi - lo + 1` covers all of `[lo, hi]`.
example : ∀ x : Int, 1 ≤ x ∧ x ≤ 4 → x ∈ ([4, 2, 1, 3] : List Int) :=
  denseIntegralKey_of_count_eq_span (by decide) (by decide) rfl

-- Unique-key join cardinality upper bounds: `|L ⋈ R| ≤ |L|` and `|L ⋈ R| ≤ |R|`.
example {L R : Table} (hkR : StrictKey R [0]) (hw : ∀ l ∈ L, l.length = 1) :
    (joinRows .inner eq01 L R none).length ≤ L.length :=
  innerJoin_length_le_left_of_strictKey (kL := 0) (kR := 0) hkR fun l hl r _ ht =>
    equijoin_conjunct_implies_keyEq (wL := 1) (hw l hl) (by omega)
      (Or.inl (by simp [eq01, splitConjuncts])) ht

example {L R : Table} (hkL : StrictKey L [0]) (hw : ∀ l ∈ L, l.length = 1) :
    (joinRows .inner eq01 L R none).length ≤ R.length :=
  innerJoin_length_le_right_of_strictKey (kL := 0) (kR := 0) hkL fun l hl r _ ht =>
    equijoin_conjunct_implies_keyEq (wL := 1) (hw l hl) (by omega)
      (Or.inl (by simp [eq01, splitConjuncts])) ht

example {q : Pred} {L R : Table} (huniq : UniqueKeyMatch q L R) :
    (joinRows .inner q L R none).length ≤ L.length :=
  innerJoin_length_le_left_of_uniqueKeyMatch huniq

end SummonDB.Tests.Metadata.Acceptance
