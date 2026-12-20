import SummonDB.Rules.Projection.Prune
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def pruneSources : Schemas
  | "a" => some [.number, .number]
  | "b" => some [.number, .number]
  | _ => some [.number, .number]

private def pruneDb : DB
  | "a" => [[1, 10], [2, 20]]
  | "b" => [[3, 30], [4, 40]]
  | _ => []

/-- Integration witness for `proj.prune`: narrow projection pushed through `UNION ALL`
while root 1 retains a shared consumer of the unpruned `UNION ALL`. -/
def PruneWitness : Witness :=
  { id := "proj.prune"
    graph :=
      [ .project [.col 0] 0,
        .union true 0 1,
        .scan "a",
        .scan "b" ]
    sources := pruneSources
    db := pruneDb
    roots := [0, 1] }

#guard PruneTopicRule.id == "proj.prune"
#guard PruneTopicRule.phases == [.explore]
#guard PruneTopicRule.priority == 45

private def hasChangedOffer (sources : Schemas) (db : DB) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := PruneTopicRule.offer p.val
  let rows := m.eval db
  return !offers.isEmpty && offers.all fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == rows &&
    a.output.dag.validate sources == m.validate sources

private def hasNoOffer (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (PruneTopicRule.offer p.val).isEmpty

-- Positive: shared-consumer witness (`roots := [0, 1]`)
#guard hasChangedOffer PruneWitness.sources PruneWitness.db
  ⟨PruneWitness.graph, PruneWitness.roots⟩

-- Positive: verify both roots' concrete outputs and that pushed projections appear in offered DAG
#guard Id.run do
  let m : MultiRoot := ⟨PruneWitness.graph, PruneWitness.roots⟩
  let some p := CertifiedPlan.check PruneWitness.sources m | return false
  let [alt] := PruneTopicRule.offer p.val | return false
  let pushed := alt.output.dag
  let projCount := pushed.graph.countP fun | .project [.col 0] _ => true | _ => false
  return projCount == 2 &&
    pushed.eval PruneWitness.db == [[[1], [2], [3], [4]], [[1, 10], [2, 20], [3, 30], [4, 40]]]

-- Positive: single-root narrow project over UNION ALL
#guard hasChangedOffer pruneSources pruneDb
  (.single [.project [.col 0] 0, .union true 0 1, .scan "a", .scan "b"])

-- Positive: narrow calc over UNION ALL
#guard hasChangedOffer pruneSources pruneDb
  (.single [.calc (.gt (.col 0) (.lit 1)) [.col 0] 0, .union true 0 1, .scan "a", .scan "b"])

-- Negative control 1: UNION DISTINCT must not be rewritten (pushing narrow project is unsound)
private def unionDistinctGraph : Graph :=
  [ .project [.col 0] 0,
    .union false 0 1,
    .values [.number, .number] [[1, 10], [1, 20]],
    .values [.number, .number] [[1, 10], [2, 30]] ]

private def unionDistinctPushedWrong : Graph :=
  [ .union false 0 1,
    .project [.col 0] 1,
    .project [.col 0] 1,
    .values [.number, .number] [[1, 10], [1, 20]],
    .values [.number, .number] [[1, 10], [2, 30]] ]

#guard hasNoOffer pruneSources (.single unionDistinctGraph)
#guard eval pruneDb unionDistinctGraph != eval pruneDb unionDistinctPushedWrong

-- Negative control 2: same-width (non-narrow) project over UNION ALL
#guard hasNoOffer pruneSources
  (.single [.project [.col 0, .col 1] 0, .union true 0 1, .scan "a", .scan "b"])

-- Negative control 3: widening project over UNION ALL
#guard hasNoOffer pruneSources
  (.single [.project [.col 0, .col 1, .add (.col 0) (.col 1)] 0,
    .union true 0 1, .scan "a", .scan "b"])

-- Negative control 4: project over project (no overlap with Rules/Projection/Compose)
#guard hasNoOffer pruneSources
  (.single [.project [.col 0] 0, .project [.col 0, .col 1] 0, .scan "a"])

-- Negative control 5: INTERSECT ALL and MINUS ALL must not be rewritten (unsound under narrowing)
private def intersectGraph : Graph :=
  [ .project [.col 0] 0,
    .intersect true 0 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number] [[1, 20]] ]

private def intersectPushedWrong : Graph :=
  [ .intersect true 0 1,
    .project [.col 0] 1,
    .project [.col 0] 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number] [[1, 20]] ]

private def minusGraph : Graph :=
  [ .project [.col 0] 0,
    .minus true 0 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number] [[1, 20]] ]

private def minusPushedWrong : Graph :=
  [ .minus true 0 1,
    .project [.col 0] 1,
    .project [.col 0] 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number] [[1, 20]] ]

#guard hasNoOffer pruneSources (.single intersectGraph)
#guard eval pruneDb intersectGraph != eval pruneDb intersectPushedWrong
#guard hasNoOffer pruneSources (.single minusGraph)
#guard eval pruneDb minusGraph != eval pruneDb minusPushedWrong

end SummonDB.Tests.Integration
