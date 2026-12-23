import SummonDB.Rules.Graph.CountLimit
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def globalCount : Grouping :=
  { calls := [{ fn := .count }] }

/-- Integration witness for `graph.limit-before-count`:
    constant projection over `WHERE COUNT(*) > 2` over global unfiltered `COUNT(*)`. -/
def CountLimitWitness : Witness :=
  { id := "graph.limit-before-count"
    graph :=
      [ .project [.lit 1] 0
      , .filter (.gt (.col 0) (.lit 2)) 0
      , .aggregate globalCount 0
      , .scan "items" ] }

/-! ## Soundness Theorem -/

theorem countLimitTopicRule_offer_sound {s : Schemas} (p : CertifiedPlan s)
    {a : Alternative p} (ha : a ∈ CountLimitTopicRule.offer p) :
    Refines (fun db => db.Conforms s) .bag a.output.dag p.dag ∧ a.output.dag.validate s = some p.schemas :=
  ⟨Rule.offer_preserves ha, a.validate_eq⟩

/-! ## Rule Metadata Checks -/

#guard CountLimitTopicRule.id == "graph.limit-before-count"
#guard CountLimitTopicRule.family == "graph"
#guard CountLimitTopicRule.phases == [.explore]
#guard CountLimitTopicRule.priority == 45
#guard CountLimitWitness.id == CountLimitTopicRule.id

/-! ## Helpers -/

private def refusesCountLimit (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (CountLimitTopicRule.offer p.val).isEmpty

private def dbEmpty : DB := fun _ => []
private def dbTwo : DB := fun _ => [[1], [2]]
private def dbThree : DB := fun _ => [[1], [2], [3]]
private def dbFour : DB := Tests.db
private def testDbs : List DB := [dbEmpty, dbTwo, dbThree, dbFour]

/-! ## Positive Controls -/

-- Positive 1: Primary witness (`project [.lit 1]` over `filter (col 0 > 2)` over `COUNT(*)`)
-- verifies exact rewritten DAG shape, exact results across boundary sizes (0, 2, 3, 4),
-- schema preservation, and idempotence (guard against repeated insertion).
#guard Id.run do
  let m : MultiRoot := ⟨CountLimitWitness.graph, CountLimitWitness.roots⟩
  let some p := CertifiedPlan.check CountLimitWitness.sources m | return false
  let [alt] := CountLimitTopicRule.offer p.val | return false
  let expected : Graph :=
    [ .project [.lit 1] 0
    , .filter (.gt (.col 0) (.lit 2)) 0
    , .aggregate globalCount 0
    , .sort [] 0 (some 3) 2
    , .values [] []
    , .values [] []
    , .scan "items" ]
  return alt.output.dag.graph == expected &&
    alt.output.dag.roots == [0] &&
    alt.output.dag.validate CountLimitWitness.sources == m.validate CountLimitWitness.sources &&
    testDbs.all (fun db => alt.output.dag.eval db == m.eval db) &&
    m.eval dbTwo == [[]] &&
    m.eval dbThree == [[[1]]] &&
    m.eval dbFour == [[[1]]] &&
    (CountLimitTopicRule.offer alt.output).isEmpty

-- Positive 2: `COUNT(*) > 0` inserts `LIMIT 1` (existence check)
#guard Id.run do
  let m : MultiRoot := .single
    [ .project [.lit 42] 0
    , .filter (.gt (.col 0) (.lit 0)) 0
    , .aggregate globalCount 0
    , .scan "items" ]
  let some p := CertifiedPlan.check CountLimitWitness.sources m | return false
  let [alt] := CountLimitTopicRule.offer p.val | return false
  let expected : Graph :=
    [ .project [.lit 42] 0
    , .filter (.gt (.col 0) (.lit 0)) 0
    , .aggregate globalCount 0
    , .sort [] 0 (some 1) 2
    , .values [] []
    , .values [] []
    , .scan "items" ]
  return alt.output.dag.graph == expected &&
    testDbs.all (fun db => alt.output.dag.eval db == m.eval db) &&
    m.eval dbEmpty == [[]] &&
    m.eval dbTwo == [[[42]]] &&
    (CountLimitTopicRule.offer alt.output).isEmpty

-- Positive 3: Fused `.calc` with constant arithmetic expression over `COUNT(*)`
#guard Id.run do
  let m : MultiRoot := .single
    [ .calc (.gt (.col 0) (.lit 2)) [.add (.lit 10) (.lit 5)] 0
    , .aggregate globalCount 0
    , .scan "items" ]
  let some p := CertifiedPlan.check CountLimitWitness.sources m | return false
  let [alt] := CountLimitTopicRule.offer p.val | return false
  let expected : Graph :=
    [ .calc (.gt (.col 0) (.lit 2)) [.add (.lit 10) (.lit 5)] 0
    , .aggregate globalCount 0
    , .sort [] 0 (some 3) 1
    , .values [] []
    , .scan "items" ]
  return alt.output.dag.graph == expected &&
    testDbs.all (fun db => alt.output.dag.eval db == m.eval db) &&
    m.eval dbFour == [[[15]]] &&
    (CountLimitTopicRule.offer alt.output).isEmpty

-- Positive 4: Multi-root shared consumer where root 1 demands the exact count
-- Root 0 gets `LIMIT 3` before its count while root 1 keeps the un-limited count (`[[4]]`).
#guard Id.run do
  let m : MultiRoot :=
    ⟨[ .project [.lit 1] 0
     , .filter (.gt (.col 0) (.lit 2)) 0
     , .aggregate globalCount 0
     , .scan "items" ], [0, 2]⟩
  let some p := CertifiedPlan.check CountLimitWitness.sources m | return false
  let [alt] := CountLimitTopicRule.offer p.val | return false
  return alt.output.dag != m &&
    alt.output.dag.validate CountLimitWitness.sources == m.validate CountLimitWitness.sources &&
    testDbs.all (fun db => alt.output.dag.eval db == m.eval db) &&
    alt.output.dag.eval dbFour == [[[1]], [[4]]] &&
    (CountLimitTopicRule.offer alt.output).isEmpty

-- Positive 5: Existing looser limit (`LIMIT 10` > `2 + 1`) is tightened to `LIMIT 3` and then stops
#guard Id.run do
  let m : MultiRoot := .single
    [ .project [.lit 1] 0
    , .filter (.gt (.col 0) (.lit 2)) 0
    , .aggregate globalCount 0
    , .sort [] 0 (some 10) 0
    , .scan "items" ]
  let some p := CertifiedPlan.check CountLimitWitness.sources m | return false
  let [alt] := CountLimitTopicRule.offer p.val | return false
  return alt.output.dag != m &&
    testDbs.all (fun db => alt.output.dag.eval db == m.eval db) &&
    (CountLimitTopicRule.offer alt.output).isEmpty

/-! ## Negative Controls -/

-- Negative 1: Result count demanded (`project [.col 0]`) must be refused (inserting LIMIT 3 is unsound)
private def demandCountGraph : Graph :=
  [ .project [.col 0] 0
  , .filter (.gt (.col 0) (.lit 2)) 0
  , .aggregate globalCount 0
  , .scan "items" ]

private def demandCountWrong : Graph :=
  [ .project [.col 0] 0
  , .filter (.gt (.col 0) (.lit 2)) 0
  , .aggregate globalCount 0
  , .sort [] 0 (some 3) 0
  , .scan "items" ]

#guard refusesCountLimit CountLimitWitness.sources (.single demandCountGraph)
#guard eval dbFour demandCountGraph != eval dbFour demandCountWrong

-- Negative 2: Guard against repeated insertion when already limited to `k + 1`
#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 2)) 0
  , .aggregate globalCount 0
  , .sort [] 0 (some 3) 0
  , .scan "items" ])

-- Negative 3: Guard against insertion when already limited to `m ≤ k + 1` (`LIMIT 2`)
#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 2)) 0
  , .aggregate globalCount 0
  , .sort [] 0 (some 2) 0
  , .scan "items" ])

-- Negative 4: Filtered aggregate (`COUNT(*) FILTER (WHERE col 0 > 3)`) must be refused
private def filteredCountSpec : Grouping :=
  { calls := [{ fn := .count, filter := .gt (.col 0) (.lit 3) }] }

private def filteredCountGraph : Graph :=
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 1)) 0
  , .aggregate filteredCountSpec 0
  , .scan "items" ]

private def filteredCountWrong : Graph :=
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 1)) 0
  , .aggregate filteredCountSpec 0
  , .sort [] 0 (some 2) 0
  , .scan "items" ]

#guard refusesCountLimit CountLimitWitness.sources (.single filteredCountGraph)
#guard eval dbFour filteredCountGraph != eval dbFour filteredCountWrong

-- Negative 5: Grouped aggregate (`GROUP BY col 0`) must be refused
#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 2)) 0
  , .aggregate { keys := [.col 0], calls := [{ fn := .count }] } 0
  , .scan "items" ])

-- Negative 6: Multiple aggregate calls (`COUNT(*), SUM(col 0)`) must be refused
#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 2)) 0
  , .aggregate { calls := [{ fn := .count }, { fn := .sum (.col 0) }] } 0
  , .scan "items" ])

-- Negative 7: `COUNT(col 0)` (skips NULLs) must be refused
private def countExprGraph : Graph :=
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 1)) 0
  , .aggregate { calls := [{ fn := .countExpr (.col 0) }] } 0
  , .values [.number] [[.null], [1], [2]] ]

private def countExprWrong : Graph :=
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 1)) 0
  , .aggregate { calls := [{ fn := .countExpr (.col 0) }] } 0
  , .sort [] 0 (some 2) 0
  , .values [.number] [[.null], [1], [2]] ]

#guard refusesCountLimit CountLimitWitness.sources (.single countExprGraph)
#guard eval dbFour countExprGraph != eval dbFour countExprWrong

-- Negative 8: Equality predicate (`COUNT(*) = 2`) must be refused
#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.eq (.col 0) (.lit 2)) 0
  , .aggregate globalCount 0
  , .scan "items" ])

-- Negative 9: Negative literal (`COUNT(*) > -1`) and fractional literal (`COUNT(*) > 3/2`) refused
#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit (Cell.num (-1)))) 0
  , .aggregate globalCount 0
  , .scan "items" ])

#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit (Cell.num (3 / 2)))) 0
  , .aggregate globalCount 0
  , .scan "items" ])

-- Negative 10: Explicit grouping sets (`sets := some [[]]`) must be refused
#guard refusesCountLimit CountLimitWitness.sources (.single
  [ .project [.lit 1] 0
  , .filter (.gt (.col 0) (.lit 2)) 0
  , .aggregate { sets := some [[]], calls := [{ fn := .count }] } 0
  , .scan "items" ])

/-! ## Axiom Hygiene Check -/

run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.DAG.limitBeforeCount_sound
    , `SummonDB.DAG.countLimitExpansion
    , `SummonDB.DAG.countLimitExpansion_no_repeat_project
    , `SummonDB.DAG.countLimitExpansion_no_repeat_calc
    , `SummonDB.DAG.CountLimitTopicRule
    , `SummonDB.Tests.Integration.countLimitTopicRule_offer_sound ]
  for nm in targets do
    let axioms ← Lean.collectAxioms nm
    for ax in axioms do
      if !allowed.contains ax then
        throwError s!"Unexpected axiom {ax} in {nm}"

end SummonDB.Tests.Integration
