import SummonDB.Rules.Join.Self
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def pairSchema : Schema := [.number, .number]

private def uniqueNonNullNode : Node :=
  .values pairSchema [[1, 10], [2, 20], [3, 30]]

/-- Positive witness for `join.elim-self`: inner equality self-join over a shared certified
unique non-null input, rewritten to concatenated-row projection. -/
def SelfWitness : Witness where
  id := "join.elim-self"
  graph := [.join .inner (.eq (.col 0) (.col 2)) 0 0, uniqueNonNullNode]

private def hasChangedOffer (sources : Schemas) (db : DB) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := SelfTopicRule.offer p.val
  let rows := m.eval db
  return offers.any fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == rows &&
    a.output.dag.validate sources == m.validate sources &&
    a.output.dag.graph.any fun | .project .. => true | _ => false

private def allOffersUnchanged (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (SelfTopicRule.offer p.val).all fun a => a.output.dag == m

/-! ## Descriptor Checks -/

#guard SelfTopicRule.id == "join.elim-self"
#guard SelfTopicRule.phases == [.explore]
#guard SelfTopicRule.priority == 45

/-! ## Positive Controls (Direct `SelfTopicRule.offer`) -/

-- Primary witness: inner equality self-join on unique non-null key
#guard hasChangedOffer SelfWitness.sources SelfWitness.db ⟨SelfWitness.graph, SelfWitness.roots⟩

-- Left / right / full outer equality self-joins on unique non-null key
private def leftSelfGraph : Graph :=
  [.join (.left 2) (.eq (.col 0) (.col 2)) 0 0, uniqueNonNullNode]

private def rightSelfGraph : Graph :=
  [.join (.right 2) (.eq (.col 0) (.col 2)) 0 0, uniqueNonNullNode]

private def fullSelfGraph : Graph :=
  [.join (.full 2 2) (.eq (.col 0) (.col 2)) 0 0, uniqueNonNullNode]

#guard hasChangedOffer SelfWitness.sources SelfWitness.db (.single leftSelfGraph)
#guard hasChangedOffer SelfWitness.sources SelfWitness.db (.single rightSelfGraph)
#guard hasChangedOffer SelfWitness.sources SelfWitness.db (.single fullSelfGraph)

-- Composite unique non-null key `[0, 1]` (neither column is individually unique)
private def compositeKeyNode : Node :=
  .values pairSchema [[1, 10], [1, 20], [2, 10]]

private def compositeSelfGraph : Graph :=
  [.join .inner (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 3))) 0 0, compositeKeyNode]

#guard hasChangedOffer SelfWitness.sources SelfWitness.db (.single compositeSelfGraph)

-- Derived unique non-null key through scan → filter → aggregate
private def aggSelfGraph : Graph :=
  [.join .inner (.eq (.col 0) (.col 2)) 0 0,
   .aggregate {keys := [.col 0], calls := [{fn := .count}]} 0,
   .filter (.gt (.col 0) (.lit 0)) 0,
   .scan "t"]

#guard hasChangedOffer SelfWitness.sources Tests.db (.single aggSelfGraph)

-- Null-safe `IS NOT DISTINCT FROM` self-join on a unique key containing NULL
private def uniqueNullableNode : Node :=
  .values pairSchema [[1, 10], [.null, 20]]

private def notDistinctSelfGraph : Graph :=
  [.join .inner (.notDistinct (.col 0) (.col 2)) 0 0, uniqueNullableNode]

#guard hasChangedOffer SelfWitness.sources SelfWitness.db (.single notDistinctSelfGraph)

-- Multi-root DAG sharing the self-join input
#guard hasChangedOffer SelfWitness.sources SelfWitness.db ⟨SelfWitness.graph, [0, 1]⟩

/-! ## Negative Controls (Preserve Duplicates, NULLs, Non-Shared Inputs, Extra Predicates) -/

-- 1. Duplicate identical rows: self-join multiplies duplicates (2² = 4 rows vs 2 rows)
private def dupRowsSelfGraph : Graph :=
  [.join .inner (.eq (.col 0) (.col 2)) 0 0, .values pairSchema [[1, 10], [1, 10]]]

private def dupRowsProjGraph : Graph :=
  [.project (identityExprs 2 ++ identityExprs 2) 0, .values pairSchema [[1, 10], [1, 10]]]

#guard allOffersUnchanged SelfWitness.sources (.single dupRowsSelfGraph)
#guard eval Tests.db dupRowsSelfGraph != eval Tests.db dupRowsProjGraph

-- 2. Distinct rows with duplicate join key: self-join produces 4 rows vs 2 rows
private def dupKeySelfGraph : Graph :=
  [.join .inner (.eq (.col 0) (.col 2)) 0 0, .values pairSchema [[1, 10], [1, 20]]]

private def dupKeyProjGraph : Graph :=
  [.project (identityExprs 2 ++ identityExprs 2) 0, .values pairSchema [[1, 10], [1, 20]]]

#guard allOffersUnchanged SelfWitness.sources (.single dupKeySelfGraph)
#guard eval Tests.db dupKeySelfGraph != eval Tests.db dupKeyProjGraph

-- 3. Unique but nullable key with SQL `=`: NULL row is dropped by inner join (1 row vs 2 rows)
private def nullableEqSelfGraph : Graph :=
  [.join .inner (.eq (.col 0) (.col 2)) 0 0, uniqueNullableNode]

private def nullableEqProjGraph : Graph :=
  [.project (identityExprs 2 ++ identityExprs 2) 0, uniqueNullableNode]

#guard allOffersUnchanged SelfWitness.sources (.single nullableEqSelfGraph)
#guard eval Tests.db nullableEqSelfGraph != eval Tests.db nullableEqProjGraph

-- 4. Uncertified scan with duplicate rows in `Tests.db` (`[[1], [4], [4], [5]]`): 6 rows vs 4 rows
private def scanSelfGraph : Graph :=
  [.join .inner (.eq (.col 0) (.col 1)) 0 0, .scan "t"]

private def scanProjGraph : Graph :=
  [.project (identityExprs 1 ++ identityExprs 1) 0, .scan "t"]

#guard allOffersUnchanged SelfWitness.sources (.single scanSelfGraph)
#guard eval Tests.db scanSelfGraph != eval Tests.db scanProjGraph

-- 5. Non-shared inputs (`i ≠ j`) even when both sides are unique and non-null
private def nonSharedGraph : Graph :=
  [.join .inner (.eq (.col 0) (.col 2)) 0 1,
   .values pairSchema [[1, 10], [2, 20]],
   .values pairSchema [[1, 99], [2, 88]]]

#guard allOffersUnchanged SelfWitness.sources (.single nonSharedGraph)

-- 6. Extra non-self-equality conjunct in join predicate
private def extraPredSelfGraph : Graph :=
  [.join .inner (.and (.eq (.col 0) (.col 2)) (.gt (.col 1) (.lit 15))) 0 0, uniqueNonNullNode]

private def extraPredProjGraph : Graph :=
  [.project (identityExprs 2 ++ identityExprs 2) 0, uniqueNonNullNode]

#guard allOffersUnchanged SelfWitness.sources (.single extraPredSelfGraph)
#guard eval Tests.db extraPredSelfGraph != eval Tests.db extraPredProjGraph

-- 7. Equality on a non-key column (col 0 is unique, col 1 is not)
private def nonKeyColSelfGraph : Graph :=
  [.join .inner (.eq (.col 1) (.col 3)) 0 0, .values pairSchema [[1, 10], [2, 10]]]

private def nonKeyColProjGraph : Graph :=
  [.project (identityExprs 2 ++ identityExprs 2) 0, .values pairSchema [[1, 10], [2, 10]]]

#guard allOffersUnchanged SelfWitness.sources (.single nonKeyColSelfGraph)
#guard eval Tests.db nonKeyColSelfGraph != eval Tests.db nonKeyColProjGraph

end SummonDB.Tests.Integration
