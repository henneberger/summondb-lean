import SummonDB.Rules.Join.Reduce
import SummonDB.Rules.Join.PushDown
import SummonDB.Rules.Join.OuterToInner
import SummonDB.Rules.Join.Elimination
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Rules.Join.Transitive
import SummonDB.Rules.JoinOrder.Algebra
import SummonDB.Rules.JoinOrder.Enumeration
import SummonDB.Physical.Join.Keys

namespace SummonDB.Tests.Rules.Join.Wave09
open DAG Physical

/-!
# Wave 09 Acceptance, Adversarial, and Multi-Root Tests

Independent of `SummonDB.Statistics.*` and `SummonDB.Metadata.Properties.Fused` so join
rules, join ordering, and physical eligibility tests verify even while sibling queues edit.
-/

def pairSchema : Schema := [.number, .number]
def singleSchema : Schema := [.number]

def lhsRows : Table :=
  [[1, 10], [1, 10], [2, .null], [.null, 3], [.null, .null], [4, 40]]

def rhsRows : Table :=
  [[1, 100], [1, 200], [2, 300], [.null, 400], [5, 500]]

def thirdRows : Table :=
  [[1, 7], [2, 8], [5, 9], [.null, 10]]

def oneRow : Table := [[1, 99]]
def emptyRows : Table := []

def lhsNode : Node := .values pairSchema lhsRows
def rhsNode : Node := .values pairSchema rhsRows
def thirdNode : Node := .values pairSchema thirdRows
def oneNode : Node := .values pairSchema oneRow
def emptyNode : Node := .values pairSchema emptyRows

def db : DB
  | "lhs" => lhsRows
  | "rhs" => rhsRows
  | "third" => thirdRows
  | "one" => oneRow
  | "empty" => []
  | _ => []

def sources : Schemas
  | "lhs" | "rhs" | "third" | "one" | "empty" => some pairSchema
  | _ => none

def eq02 : Pred := .eq (.col 0) (.col 2)

/-! ## 1. Guarded Outer-Join Reduction (`join.outer-to-inner`, `join.full-to-left`) -/

-- Positive: LEFT JOIN under right-column NULL-rejecting filter (`col 2 > 150`) → INNER JOIN
def leftNullRejectGraph : Graph :=
  [.filter (.gt (.col 2) (.lit 150)) 0, .join (.left 2) eq02 0 1, lhsNode, rhsNode]

#guard (step outerToInnerPass leftNullRejectGraph).any fun
  | .join .inner .. => true | _ => false
#guard eval db (step outerToInnerPass leftNullRejectGraph) == eval db leftNullRejectGraph
#guard validate sources (step outerToInnerPass leftNullRejectGraph) ==
  validate sources leftNullRejectGraph

-- Positive: LEFT JOIN under `NOT (col 3 IS NULL)` → INNER JOIN (preserves exact order & duplicates)
def leftIsNotNullGraph : Graph :=
  [.filter (.neg (.isNull (.col 3))) 0, .join (.left 2) eq02 0 1, lhsNode, rhsNode]

#guard (step outerToInnerPass leftIsNotNullGraph).any fun
  | .join .inner .. => true | _ => false
#guard eval db (step outerToInnerPass leftIsNotNullGraph) == eval db leftIsNotNullGraph

-- Positive: RIGHT JOIN under left-column NULL-rejecting filter (`col 0 = 1`) → INNER JOIN (unconditional, even over scan!)
def rightScanRejectGraph : Graph :=
  [.filter (.eq (.col 0) (.lit 1)) 0, .join (.right 2) eq02 0 1, .scan "lhs", .scan "rhs"]

#guard (step outerToInnerPass rightScanRejectGraph).any fun
  | .join .inner .. => true | _ => false
#guard eval db (step outerToInnerPass rightScanRejectGraph) == eval db rightScanRejectGraph

-- Positive: FULL OUTER JOIN → LEFT JOIN (rejects left-padded `[0, 2)`)
def fullToLeftGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 0)) 0, .join (.full 2 2) eq02 0 1, lhsNode, rhsNode]

#guard (step outerToInnerPass fullToLeftGraph).any fun
  | .join (.left 2) .. => true | _ => false
#guard eval db (step outerToInnerPass fullToLeftGraph) == eval db fullToLeftGraph

-- Positive: FULL OUTER JOIN → RIGHT JOIN (rejects right-padded `[2, 4)`)
def fullToRightGraph : Graph :=
  [.filter (.gt (.col 2) (.lit 0)) 0, .join (.full 2 2) eq02 0 1, lhsNode, rhsNode]

#guard (step outerToInnerPass fullToRightGraph).any fun
  | .join (.right 2) .. => true | _ => false
#guard eval db (step outerToInnerPass fullToRightGraph) == eval db fullToRightGraph

-- Positive: FULL OUTER JOIN → INNER JOIN (rejects both sides)
def fullToInnerGraph : Graph :=
  [.filter (.and (.gt (.col 0) (.lit 0)) (.gt (.col 2) (.lit 0))) 0,
   .join (.full 2 2) eq02 0 1, lhsNode, rhsNode]

#guard (step outerToInnerPass fullToInnerGraph).any fun
  | .join .inner .. => true | _ => false
#guard eval db (step outerToInnerPass fullToInnerGraph) == eval db fullToInnerGraph

-- Negative: predicate ACCEPTING NULL (`col 2 IS NULL`) must NOT reduce LEFT JOIN!
def leftIsNullAcceptGraph : Graph :=
  [.filter (.isNull (.col 2)) 0, .join (.left 2) eq02 0 1, lhsNode, rhsNode]

#guard step outerToInnerPass leftIsNullAcceptGraph == leftIsNullAcceptGraph
-- Counterexample: LEFT JOIN keeps NULL-padded unmatched rows (`[4, 40, null, null]`), INNER does not
#guard (eval db leftIsNullAcceptGraph).length >
  (eval db [.filter (.isNull (.col 2)) 0, .join .inner eq02 0 1, lhsNode, rhsNode]).length

-- Negative: `notDistinct` accepts NULL = NULL, must NOT reduce LEFT JOIN!
def leftNotDistinctGraph : Graph :=
  [.filter (.notDistinct (.col 2) (.lit .null)) 0, .join (.left 2) eq02 0 1, lhsNode, rhsNode]

#guard step outerToInnerPass leftNotDistinctGraph == leftNotDistinctGraph

-- Negative: `OR` where only one branch rejects NULL (`col 2 > 0 OR col 0 = 4`) must NOT reduce!
def leftOrPartialRejectGraph : Graph :=
  [.filter (.or (.gt (.col 2) (.lit 0)) (.eq (.col 0) (.lit 4))) 0,
   .join (.left 2) eq02 0 1, lhsNode, rhsNode]

#guard step outerToInnerPass leftOrPartialRejectGraph == leftOrPartialRejectGraph

-- Negative: LEFT JOIN over raw `.scan` (unknown runtime width in arbitrary DB) must stay unreduced!
def leftScanUnknownWidth : Graph :=
  [.filter (.gt (.col 2) (.lit 0)) 0, .join (.left 2) eq02 0 1, .scan "lhs", .scan "rhs"]

#guard step outerToInnerPass leftScanUnknownWidth == leftScanUnknownWidth

-- Preserving surviving row order under a later LIMIT
def leftLimitGraph : Graph :=
  [.sort [] 0 (some 3) 0, .filter (.gt (.col 2) (.lit 100)) 0,
   .join (.left 2) eq02 0 1, lhsNode, rhsNode]

#guard eval db (step outerToInnerPass leftLimitGraph) == eval db leftLimitGraph

/-! ## 2. Empty Propagation, Cross-to-Inner, Single-Row Values, Semijoin Idempotence -/

-- Empty propagation across inner, semi, anti, left, right, full
def innerEmptyR : Graph := [.join .inner eq02 0 1, lhsNode, emptyNode]
def antiEmptyR : Graph := [.join .anti eq02 0 1, lhsNode, emptyNode]
def leftEmptyR : Graph := [.join (.left 2) eq02 0 1, lhsNode, emptyNode]
def rightEmptyL : Graph := [.join (.right 2) eq02 0 1, emptyNode, rhsNode]
def fullEmptyL : Graph := [.join (.full 2 2) eq02 0 1, emptyNode, rhsNode]

#guard eval db (step (emptyJoinPass sources) innerEmptyR) == []
#guard validate sources (step (emptyJoinPass sources) innerEmptyR) ==
  validate sources innerEmptyR
#guard step emptyAntiBypassPass antiEmptyR == [lhsNode, .values [] []]
#guard eval db (step emptyAntiBypassPass antiEmptyR) == eval db antiEmptyR
#guard eval db (step (emptyJoinPass sources) leftEmptyR) == eval db leftEmptyR
#guard (step (emptyJoinPass sources) leftEmptyR).all fun | .join .. => false | _ => true
#guard eval db (step (emptyJoinPass sources) rightEmptyL) == eval db rightEmptyL
#guard (step (emptyJoinPass sources) rightEmptyL).all fun | .join .. => false | _ => true
#guard eval db (step (emptyJoinPass sources) fullEmptyL) == eval db fullEmptyL

-- Cross-to-inner: filter over `.join .inner (.const true)` → `.join .inner p`
def crossGraph : Graph :=
  [.filter eq02 0, .join .inner (.const true) 0 1, lhsNode, rhsNode]

#guard (step crossToInnerPass crossGraph).any fun
  | .join .inner p _ _ => p == eq02 | _ => false
#guard (step crossToInnerPass crossGraph).all fun | .filter .. => false | _ => true
#guard eval db (step crossToInnerPass crossGraph) == eval db crossGraph
#guard validate sources (step crossToInnerPass crossGraph) == validate sources crossGraph

-- Single-row constant values inlining (both right and left)
def singleRowRightGraph : Graph := [.join .inner eq02 0 1, lhsNode, oneNode]
def singleRowLeftGraph : Graph := [.join .inner eq02 0 1, oneNode, rhsNode]

#guard (step singleRowValuesPass singleRowRightGraph).all fun | .join .. => false | _ => true
#guard eval db (step singleRowValuesPass singleRowRightGraph) == eval db singleRowRightGraph
#guard validate sources (step singleRowValuesPass singleRowRightGraph) ==
  validate sources singleRowRightGraph
#guard (step singleRowValuesPass singleRowLeftGraph).all fun | .join .. => false | _ => true
#guard eval db (step singleRowValuesPass singleRowLeftGraph) == eval db singleRowLeftGraph

-- Semijoin & antijoin idempotence
def dupSemiGraph : Graph :=
  [.join .semi eq02 0 2, .join .semi eq02 0 1, lhsNode, rhsNode]
def dupAntiGraph : Graph :=
  [.join .anti eq02 0 2, .join .anti eq02 0 1, lhsNode, rhsNode]

#guard step semijoinIdemPass dupSemiGraph == [.join .semi eq02 0 1, lhsNode, rhsNode]
#guard eval db (step semijoinIdemPass dupSemiGraph) == eval db dupSemiGraph
#guard step semijoinIdemPass dupAntiGraph == [.join .anti eq02 0 1, lhsNode, rhsNode]
#guard eval db (step semijoinIdemPass dupAntiGraph) == eval db dupAntiGraph

/-! ## 3. Unique-Side Elimination & Transitive Filter Placement -/

-- Positive: LEFT JOIN with upper ≤ 1 right side under left-only project → project over lhs
def uniqueLeftElimGraph : Graph :=
  [.project [.col 0, .col 1] 0, .join (.left 2) eq02 0 1, lhsNode, oneNode]

#guard (step uniqueJoinElimPass uniqueLeftElimGraph).all fun | .join .. => false | _ => true
#guard eval db (step uniqueJoinElimPass uniqueLeftElimGraph) == eval db uniqueLeftElimGraph
#guard validate sources (step uniqueJoinElimPass uniqueLeftElimGraph) ==
  validate sources uniqueLeftElimGraph

-- Positive: INNER JOIN (.const true) with exact-1 right side under left-only project → project over lhs
def fkExactOneElimGraph : Graph :=
  [.project [.col 0] 0, .join .inner (.const true) 0 1, lhsNode, oneNode]

#guard (step uniqueJoinElimPass fkExactOneElimGraph).all fun | .join .. => false | _ => true
#guard eval db (step uniqueJoinElimPass fkExactOneElimGraph) == eval db fkExactOneElimGraph
#guard validate sources (step uniqueJoinElimPass fkExactOneElimGraph) ==
  validate sources fkExactOneElimGraph

-- Positive: INNER JOIN with upper ≤ 1 right side under left-only project → SEMI JOIN
def uniqueInnerToSemiGraph : Graph :=
  [.project [.col 0] 0, .join .inner eq02 0 1, lhsNode, oneNode]

#guard (step uniqueJoinElimPass uniqueInnerToSemiGraph).any fun
  | .join .semi .. => true | _ => false
#guard eval db (step uniqueJoinElimPass uniqueInnerToSemiGraph) == eval db uniqueInnerToSemiGraph

-- Negative: right side has > 1 rows (many-to-many duplicates!) → MUST NOT eliminate
def manyToManyLeftGraph : Graph :=
  [.project [.col 0] 0, .join (.left 2) eq02 0 1, lhsNode, rhsNode]

#guard step uniqueJoinElimPass manyToManyLeftGraph == manyToManyLeftGraph

-- Negative: projection reads right-side column 2 → MUST NOT eliminate even when right has 1 row
def readsRightColGraph : Graph :=
  [.project [.col 0, .col 2] 0, .join (.left 2) eq02 0 1, lhsNode, oneNode]

#guard step uniqueJoinElimPass readsRightColGraph == readsRightColGraph

-- Transitive filter placement: `col 0 = col 2 ∧ col 0 = 1` pushes `col 0 = 1` onto right input
def transitiveGraph : Graph :=
  [.join .inner (.and eq02 (.eq (.col 0) (.lit 1))) 0 1, lhsNode, rhsNode]

#guard (step transitiveFilterPass transitiveGraph).any fun
  | .filter (.eq (.col 0) (.lit 1)) _ => true | _ => false
#guard eval db (step transitiveFilterPass transitiveGraph) == eval db transitiveGraph
#guard validate sources (step transitiveFilterPass transitiveGraph) ==
  validate sources transitiveGraph

/-! ## 4. Exact Join Reordering, Consumer-Gated Commutativity, Diamonds & Multi-Root -/

-- Exact inner associativity (`order.bushy`) with later LIMIT
def chainInnerGraph : Graph :=
  [.sort [] 0 (some 4) 0,
   .join .inner (.eq (.col 2) (.col 4)) 0 3,
   .join .inner eq02 0 1,
   lhsNode, rhsNode, thirdNode]

#guard step innerAssocPass chainInnerGraph != chainInnerGraph
#guard eval db (step innerAssocPass chainInnerGraph) == eval db chainInnerGraph
#guard validate sources (step innerAssocPass chainInnerGraph) == validate sources chainInnerGraph

-- Exact semi/anti reordering (`order.outer-reorder`)
def semiChainGraph : Graph :=
  [.join .semi eq02 0 3, .join .semi eq02 0 1, lhsNode, rhsNode, thirdNode]

#guard step semiAntiReorderPass semiChainGraph != semiChainGraph
#guard eval db (step semiAntiReorderPass semiChainGraph) == eval db semiChainGraph

-- Consumer-gated inner commutativity on right input of SEMI join (EXACT!)
def semiRightInnerGraph : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .join .inner eq02 1 2,
   lhsNode, rhsNode, thirdNode]

#guard step semiRightCommPass semiRightInnerGraph != semiRightInnerGraph
#guard eval db (step semiRightCommPass semiRightInnerGraph) == eval db semiRightInnerGraph
#guard validate sources (step semiRightCommPass semiRightInnerGraph) ==
  validate sources semiRightInnerGraph

-- Multi-root + shared diamond (shared build side `rhsNode`) + repeated roots `[0, 1, 0]`
def sharedDiamondMulti : MultiRoot :=
  ⟨[.filter (.gt (.col 2) (.lit 100)) 0,
    .join (.left 2) eq02 0 1,
    lhsNode, rhsNode], [0, 1, 0]⟩

#guard (MultiRoot.step outerToInnerPass sharedDiamondMulti).eval db == sharedDiamondMulti.eval db
#guard (MultiRoot.step outerToInnerPass sharedDiamondMulti).validate sources ==
  sharedDiamondMulti.validate sources

-- Self-join with distinct occurrences (`i = 0, j = 0`)
def selfJoinOuterGraph : Graph :=
  [.filter (.gt (.col 2) (.lit 1)) 0, .join (.left 2) eq02 0 0, lhsNode]

#guard (step outerToInnerPass selfJoinOuterGraph).any fun
  | .join .inner .. => true | _ => false
#guard eval db (step outerToInnerPass selfJoinOuterGraph) == eval db selfJoinOuterGraph

/-! ## 5. Join-Order Enumeration on Chains, Diamonds, and Star Schemas -/

def starGraph : JoinGraph :=
  { leaves := [⟨0, 10000⟩, ⟨1, 50⟩, ⟨2, 500⟩, ⟨3, 10⟩]
    edges := [⟨0, 1, 1, 20⟩, ⟨0, 2, 1, 5⟩, ⟨0, 3, 1, 100⟩] }

def diamondGraph : JoinGraph :=
  { leaves := [⟨0, 100⟩, ⟨1, 20⟩, ⟨2, 50⟩, ⟨3, 10⟩]
    edges := [⟨0, 1, 1, 10⟩, ⟨0, 2, 1, 10⟩, ⟨1, 3, 1, 10⟩, ⟨2, 3, 1, 10⟩, ⟨1, 0, 1, 10⟩, ⟨0, 0, 1, 1⟩] }

#guard detectStarCenter starGraph == some 0
#guard (starSchemaOrder starGraph).isSome
#guard (dpOrder starGraph).isSome
#guard (greedyOrder starGraph).isSome
#guard (simplifyJoinGraph diamondGraph).edges.length == 4
#guard companionSets [0, 1, 2, 3] [.inner, .left 2, .inner] == [[0, 1], [2, 3]]
-- Valid hinted tree accepted; duplicate-leaf or missing-leaf hint rejected
#guard (validateJoinTree starGraph (.join (.join (.leaf 0) (.leaf 3)) (.join (.leaf 1) (.leaf 2)))).isSome
#guard (validateJoinTree starGraph (.join (.leaf 0) (.leaf 0))).isNone
#guard (validateJoinTree starGraph (.join (.leaf 0) (.leaf 1))).isNone

/-! ## 6. Physical Eligibility Examples for Owner 12 -/

-- Example 1: Cross-to-inner unlocks EquiJoinSpec eligibility for hash/index join
#guard !(extractEquiSpec 2 (.const true)).eligible
#guard (extractEquiSpec 2 eq02).eligible

-- Example 2: Outer-to-inner + filter pushdown exposes inner equi-key predicate
#guard (extractEquiSpec 2 (.and (.gt (.col 2) (.lit 150)) eq02)).eligible

-- Example 3: Transitive filter preserves equi-key eligibility on the inner join
#guard (extractEquiSpec 2 (.and eq02 (.eq (.col 0) (.lit 1)))).eligible

/-! ## 7. Axiom Audit for All New Wave 09 Proof Declarations -/

run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name := [
    ``SummonDB.DAG.exprIsNullInRange_sound,
    ``SummonDB.DAG.predRejectsNullInRange_sound,
    ``SummonDB.DAG.filter_joinRows_left_eq_inner,
    ``SummonDB.DAG.filter_joinRows_right_eq_inner,
    ``SummonDB.DAG.filter_joinRows_full_eq_left,
    ``SummonDB.DAG.filter_joinRows_full_eq_right,
    ``SummonDB.DAG.filter_joinRows_full_eq_inner,
    ``SummonDB.DAG.outerToInnerPass_sound,
    ``SummonDB.DAG.emptyJoinNode_exec,
    ``SummonDB.DAG.project_leftJoin_elim,
    ``SummonDB.DAG.project_innerJoin_elim_fk,
    ``SummonDB.DAG.joinRows_inner_unique_fetch_one,
    ``SummonDB.DAG.project_innerJoin_eq_semi_of_unique,
    ``SummonDB.DAG.project_innerJoin_setEq_semi,
    ``SummonDB.DAG.selfJoin_notDistinct_elim,
    ``SummonDB.DAG.joinRows_left_nodup,
    ``SummonDB.DAG.joinRows_inner_skew_salt,
    ``SummonDB.DAG.joinRows_inner_add_right_filter,
    ``SummonDB.DAG.joinRows_inner_add_left_filter,
    ``SummonDB.DAG.deriveRightTransitiveFilter_sound,
    ``SummonDB.DAG.joinRows_inner_assoc_exact,
    ``SummonDB.DAG.joinRows_inner_assoc_push_bc,
    ``SummonDB.DAG.joinRows_semi_comm,
    ``SummonDB.DAG.joinRows_anti_comm,
    ``SummonDB.DAG.joinRows_semi_anti_comm,
    ``SummonDB.DAG.joinRows_inner_comm_bag,
    ``SummonDB.DAG.joinRows_inner_comm_not_exact,
    ``SummonDB.DAG.joinRows_semi_right_bag_exact,
    ``SummonDB.DAG.joinRows_anti_right_bag_exact,
    ``SummonDB.DAG.enumerateTrees_leaves_perm
  ]
  for n in targets do
    let (_, s) := (Lean.CollectAxioms.collect n).run (← Lean.getEnv) {}
    for ax in s.axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} used by {n}"

end SummonDB.Tests.Rules.Join.Wave09
