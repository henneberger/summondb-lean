import SummonDB.Rules.Physical.Shuffle
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

/-- Integration witness for `phys.shuffle-union-pushdown`. -/
def ShuffleWitness : Witness :=
  { id := "phys.shuffle-union-pushdown"
    roots := [0, 1, 0]
    graph :=
      [ .exchange (.hash [0]) 0
      , .union true 0 1
      , .exchange (.hash [0]) 1
      , .scan "items"
      , .scan "other" ] }

#guard ShuffleTopicRule.id == "phys.shuffle-union-pushdown"
#guard ShuffleTopicRule.family == "physical"
#guard ShuffleTopicRule.phases == [.explore]
#guard ShuffleTopicRule.priority == 45

private def offersChanged (m : MultiRoot)
    (sources : Schemas := ShuffleWitness.sources)
    (db : DB := ShuffleWitness.db) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := ShuffleTopicRule.offer p.val
  return offers.any fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == m.eval db &&
    a.output.dag.validate sources == m.validate sources

private def refuses (m : MultiRoot)
    (sources : Schemas := ShuffleWitness.sources) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (ShuffleTopicRule.offer p.val).isEmpty

-- Positive control 1: primary witness (left branch already hash-exchanged, right branch scan)
#guard offersChanged ⟨ShuffleWitness.graph, ShuffleWitness.roots⟩

-- Positive control 2: right branch already compatible, left branch scan
#guard offersChanged (.single
  [ .exchange (.hash [0]) 0
  , .union true 0 1
  , .scan "items"
  , .exchange (.hash [0]) 0
  , .scan "other" ])

-- Positive control 3: both branches already compatible (guarded elimination of outer exchange)
#guard Id.run do
  let m : MultiRoot := ⟨
    [ .exchange .broadcast 0
    , .union true 0 1
    , .exchange .broadcast 1
    , .exchange .broadcast 0
    , .scan "items" ], [0, 1, 0]⟩
  let some p := CertifiedPlan.check ShuffleWitness.sources m | return false
  return (ShuffleTopicRule.offer p.val).any fun a =>
    a.output.dag != m &&
    a.output.dag.graph.length < m.graph.length &&
    a.output.dag.eval ShuffleWitness.db == m.eval ShuffleWitness.db &&
    a.output.dag.validate ShuffleWitness.sources == m.validate ShuffleWitness.sources

-- Positive control 4: compatible `sortExchange` branch
#guard offersChanged (.single
  [ .exchange (.hash [0]) 0
  , .union true 0 1
  , .sortExchange (.hash [0]) [{col := 0}] 1
  , .scan "items"
  , .scan "other" ])

-- Negative control 1: neither branch compatibly exchanged (avoids pointless expansion & pullup cycle)
#guard refuses (.single
  [ .exchange (.hash [0]) 0
  , .union true 0 1
  , .scan "items"
  , .scan "other" ])

-- Negative control 2: branch has an incompatible distribution (`broadcast` vs `hash [0]`)
#guard refuses (.single
  [ .exchange (.hash [0]) 0
  , .union true 0 1
  , .exchange .broadcast 1
  , .scan "items"
  , .scan "other" ])

-- Negative control 3: `UNION DISTINCT` (`union false`) must not push exchange through
#guard refuses (.single
  [ .exchange (.hash [0]) 0
  , .union false 0 1
  , .exchange (.hash [0]) 1
  , .scan "items"
  , .scan "other" ])

-- Negative control 4: non-union child under exchange
#guard refuses (.single
  [ .exchange (.hash [0]) 0
  , .filter (.gt (.col 0) (.lit 1)) 0
  , .scan "items" ])

-- Compile-time axiom hygiene check
run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.DAG.shuffleUnionPushdownRule
    , `SummonDB.DAG.shuffleUnionPushdownRule_no_expand_without_compat
    , `SummonDB.DAG.shuffleUnionPushdownRule_no_union_distinct
    , `SummonDB.DAG.ShuffleTopicRule ]
  for nm in targets do
    let axioms ← Lean.collectAxioms nm
    for ax in axioms do
      if !allowed.contains ax then
        throwError s!"Unexpected axiom {ax} in {nm}"

end SummonDB.Tests.Integration
