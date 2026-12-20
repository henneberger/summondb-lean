import SummonDB.Rules.Stream.JoinWidth
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def joinWidthSources : Schemas
  | "l" => some [.number, .number]
  | "r" => some [.number, .number, .number]
  | _ => some [.number]

private def joinWidthDb : DB
  | "l" => [[1, 10], [1, 10], [2, 20], [3, 30]]
  | "r" => [[1, 100, 1000], [1, 200, 2000], [3, 300, 3000]]
  | _ => []

/-- Integration witness for `stream.join-state-prune`: prunes trailing unused columns from
the right input of a semi-join using width metadata while root 1 retains a shared consumer
of the unpruned right input and duplicate left rows preserve bag multiplicity. -/
def JoinWidthWitness : Witness :=
  { id := "stream.join-state-prune"
    graph :=
      [ .join .semi (.eq (.col 0) (.col 2)) 0 1,
        .values [.number, .number] [[1, 10], [1, 10], [2, 20], [3, 30]],
        .values [.number, .number, .number] [[1, 100, 1000], [1, 200, 2000], [3, 300, 3000]] ]
    sources := joinWidthSources
    db := joinWidthDb
    roots := [0, 2] }

#guard JoinWidthTopicRule.id == "stream.join-state-prune"
#guard JoinWidthTopicRule.family == "stream"
#guard JoinWidthTopicRule.phases == [.explore]
#guard JoinWidthTopicRule.priority == 45

private def hasChangedOffer (sources : Schemas) (db : DB) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := JoinWidthTopicRule.offer p.val
  let rows := m.eval db
  return !offers.isEmpty && offers.all fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == rows &&
    a.output.dag.validate sources == m.validate sources

private def hasNoOffer (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (JoinWidthTopicRule.offer p.val).isEmpty

-- Positive 1: shared-consumer semi-join witness with duplicate rows (bag semantics)
#guard hasChangedOffer JoinWidthWitness.sources JoinWidthWitness.db
  ⟨JoinWidthWitness.graph, JoinWidthWitness.roots⟩

-- Positive 2: verify concrete outputs, inserted prefix projection `[.col 0]`, and idempotence
#guard Id.run do
  let m : MultiRoot := ⟨JoinWidthWitness.graph, JoinWidthWitness.roots⟩
  let some p := CertifiedPlan.check JoinWidthWitness.sources m | return false
  let [alt] := JoinWidthTopicRule.offer p.val | return false
  let pruned := alt.output.dag
  let hasPrefixProj := pruned.graph.any fun | .project [.col 0] _ => true | _ => false
  let noSecondOffer := (JoinWidthTopicRule.offer alt.output).isEmpty
  return hasPrefixProj && noSecondOffer &&
    pruned.eval JoinWidthWitness.db ==
      [[[1, 10], [1, 10], [3, 30]],
       [[1, 100, 1000], [1, 200, 2000], [3, 300, 3000]]]

-- Positive 3: anti-join with duplicate unmatched rows (bag semantics preserved)
#guard Id.run do
  let m : MultiRoot := .single
    [ .join .anti (.eq (.col 0) (.col 2)) 0 1,
      .values [.number, .number] [[1, 10], [2, 20], [2, 20], [3, 30]],
      .values [.number, .number, .number] [[1, 100, 1000], [3, 300, 3000]] ]
  let some p := CertifiedPlan.check joinWidthSources m | return false
  let [alt] := JoinWidthTopicRule.offer p.val | return false
  let hasPrefixProj := alt.output.dag.graph.any fun | .project [.col 0] _ => true | _ => false
  return hasPrefixProj &&
    alt.output.dag != m &&
    alt.output.dag.eval joinWidthDb == [[[2, 20], [2, 20]]] &&
    alt.output.dag.validate joinWidthSources == m.validate joinWidthSources

-- Positive 4: semi-join referencing right column 1 keeps prefix `[.col 0, .col 1]`, drops col 2
#guard Id.run do
  let m : MultiRoot := .single
    [ .join .semi (.eq (.col 1) (.col 3)) 0 1,
      .values [.number, .number] [[1, 100], [2, 200]],
      .values [.number, .number, .number] [[9, 100, 1000], [8, 999, 2000]] ]
  let some p := CertifiedPlan.check joinWidthSources m | return false
  let [alt] := JoinWidthTopicRule.offer p.val | return false
  let hasPrefixProj :=
    alt.output.dag.graph.any fun | .project [.col 0, .col 1] _ => true | _ => false
  return hasPrefixProj &&
    alt.output.dag.eval joinWidthDb == [[[1, 100]]] &&
    alt.output.dag.validate joinWidthSources == m.validate joinWidthSources

-- Positive 5: left-only predicate narrows right input to 0 columns (`[]`) while preserving existence
#guard Id.run do
  let m : MultiRoot := .single
    [ .join .semi (.gt (.col 0) (.lit 1)) 0 1,
      .values [.number, .number] [[1, 10], [2, 20]],
      .values [.number, .number, .number] [[9, 100, 1000]] ]
  let some p := CertifiedPlan.check joinWidthSources m | return false
  let [alt] := JoinWidthTopicRule.offer p.val | return false
  let hasEmptyProj := alt.output.dag.graph.any fun | .project [] _ => true | _ => false
  return hasEmptyProj &&
    alt.output.dag.eval joinWidthDb == [[[2, 20]]] &&
    alt.output.dag.validate joinWidthSources == m.validate joinWidthSources

-- Positive 6: width metadata propagated through `.project` over `.scan`
#guard hasChangedOffer joinWidthSources joinWidthDb (.single
  [ .join .semi (.eq (.col 0) (.col 2)) 0 2,
    .project [.col 0, .col 1] 0,
    .scan "l",
    .project [.col 0, .col 1, .col 2] 0,
    .scan "r" ])

-- Negative control 1: last right column referenced (no actual narrowing possible)
#guard hasNoOffer joinWidthSources (.single
  [ .join .semi (.eq (.col 0) (.col 4)) 0 1,
    .values [.number, .number] [[1, 10], [2, 20]],
    .values [.number, .number, .number] [[9, 100, 1], [8, 200, 3]] ])

-- Negative control 2: inner join must not be rewritten (pruning right changes output width)
private def innerJoinGraph : Graph :=
  [ .join .inner (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number, .number] [[1, 100, 1000]] ]

private def innerJoinPrunedWrong : Graph :=
  [ .join .inner (.eq (.col 0) (.col 2)) 1 0,
    .project [.col 0] 1,
    .values [.number, .number] [[1, 10]],
    .values [.number, .number, .number] [[1, 100, 1000]] ]

#guard hasNoOffer joinWidthSources (.single innerJoinGraph)
#guard eval joinWidthDb innerJoinGraph != eval joinWidthDb innerJoinPrunedWrong

-- Negative control 3: left outer join must not be rewritten
#guard hasNoOffer joinWidthSources (.single
  [ .join (.left 3) (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [[1, 10], [2, 20]],
    .values [.number, .number, .number] [[1, 100, 1000]] ])

-- Negative control 4: raw `.scan` inputs lack width metadata in `rowWidthProperty`
#guard hasNoOffer joinWidthSources (.single
  [ .join .semi (.eq (.col 0) (.col 2)) 0 1,
    .scan "l",
    .scan "r" ])

-- Negative control 5: zero-width right input cannot be narrowed further
#guard hasNoOffer joinWidthSources (.single
  [ .join .anti (.const true) 0 1,
    .values [.number, .number] [[1, 10]],
    .values [] [[]] ])

-- Compile-time axiom hygiene check
run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.DAG.joinRows_semi_pruneRight
    , `SummonDB.DAG.joinRows_anti_pruneRight
    , `SummonDB.DAG.joinWidthPruneExpansion
    , `SummonDB.DAG.JoinWidthTopicRule ]
  for nm in targets do
    let axioms ← Lean.collectAxioms nm
    for ax in axioms do
      if !allowed.contains ax then
        throwError s!"Unexpected axiom {ax} in {nm}"

end SummonDB.Tests.Integration
