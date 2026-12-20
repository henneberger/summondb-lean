import SummonDB.Rules.Materialization.UnionReuse
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def wideSources : Schemas
  | "wide" => some [.number, .number, .number, .number, .number, .number]
  | "wide2" => some [.number, .number, .number, .number, .number, .number]
  | "narrow3" => some [.number, .number, .number]
  | _ => some [.number, .number]

private def wideDb : DB
  | "wide" =>
      [ [10, 1, 100, 30, 40, 500],
        [20, 2, 200, 35, 45, 600] ]
  | "wide2" =>
      [ [70, 7, 700, 73, 74, 750] ]
  | "narrow3" =>
      [ [1, 10, 100],
        [2, 20, 200] ]
  | _ => []

/-- Integration witness for `mat.scan-reuse-union`:
two different narrow projections (`[.col 1, .col 3]` and `[.col 1, .col 4]`) over the
same 6-column wide scan feeding `UNION ALL`. Because the scan is already a single node
and the two projections differ, identical-scan sharing (`materialize.share` /
`materialize.equiv-share`) cannot share them; `mat.scan-reuse-union` introduces a shared
materialized (`tableSpool`) 3-column projection `[.col 1, .col 3, .col 4]` and remaps
both branches (`[.col 0, .col 1]` and `[.col 0, .col 2]`). -/
def UnionReuseWitness : Witness :=
  { id := "mat.scan-reuse-union"
    graph :=
      [ .union true 0 1,
        .project [.col 1, .col 3] 1,
        .project [.col 1, .col 4] 0,
        .scan "wide" ]
    sources := wideSources
    db := wideDb
    roots := [0] }

-- Descriptor metadata checks
#guard UnionReuseTopicRule.id == "mat.scan-reuse-union"
#guard UnionReuseTopicRule.family == "materialization"
#guard UnionReuseTopicRule.phases == [.explore]
#guard UnionReuseTopicRule.priority == 45
#guard UnionReuseWitness.id == UnionReuseTopicRule.id

private def hasChangedOffer (sources : Schemas) (db : DB) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := UnionReuseTopicRule.offer p.val
  let rows := m.eval db
  return !offers.isEmpty && offers.all fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == rows &&
    a.output.dag.validate sources == m.validate sources

private def hasNoOffer (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (UnionReuseTopicRule.offer p.val).isEmpty

-- Positive control 1: primary witness produces exact remapped materialized narrow projection,
-- preserves exact rows and schemas, and is idempotent on its own output.
#guard Id.run do
  let m : MultiRoot := ⟨UnionReuseWitness.graph, UnionReuseWitness.roots⟩
  let some p := CertifiedPlan.check UnionReuseWitness.sources m | return false
  let [alt] := UnionReuseTopicRule.offer p.val | return false
  let expected : Graph :=
    [ .union true 0 1,
      .project [.col 0, .col 1] 1,
      .project [.col 0, .col 2] 0,
      .tableSpool 0,
      .project [.col 1, .col 3, .col 4] 2,
      .values [] [],
      .values [] [],
      .scan "wide" ]
  return alt.output.dag.graph == expected &&
    alt.output.dag.eval UnionReuseWitness.db ==
      [[[1, 30], [2, 35], [1, 40], [2, 45]]] &&
    alt.output.dag.eval UnionReuseWitness.db == m.eval UnionReuseWitness.db &&
    alt.output.dag.validate UnionReuseWitness.sources == m.validate UnionReuseWitness.sources &&
    hasNoOffer UnionReuseWitness.sources alt.output.dag

-- Verify existing identical-scan sharing (`materialize.share` and `materialize.equiv-share`)
-- is insufficient on `UnionReuseWitness` (both offer nothing).
#guard Id.run do
  let m : MultiRoot := ⟨UnionReuseWitness.graph, UnionReuseWitness.roots⟩
  let some p := CertifiedPlan.check UnionReuseWitness.sources m | return false
  let shareRules := standardRegistry.rules.filter fun r =>
    r.id == "materialize.share" || r.id == "materialize.equiv-share"
  return shareRules.length == 2 && shareRules.all fun r => (r.offer p.val).isEmpty

-- Positive control 2: unshared duplicate `.scan "wide"` nodes feeding two different projections;
-- `UnionReuseTopicRule` collapses both into a single narrow spooled scan.
#guard Id.run do
  let m : MultiRoot := .single
    [ .union true 0 1,
      .project [.col 1, .col 3] 1,
      .project [.col 1, .col 4] 1,
      .scan "wide",
      .scan "wide" ]
  let some p := CertifiedPlan.check wideSources m | return false
  let [alt] := UnionReuseTopicRule.offer p.val | return false
  let scanCount := alt.output.dag.graph.countP fun | .scan "wide" => true | _ => false
  let spoolCount := alt.output.dag.graph.countP fun | .tableSpool _ => true | _ => false
  return scanCount == 1 && spoolCount == 1 &&
    alt.output.dag.eval wideDb == m.eval wideDb &&
    alt.output.dag.validate wideSources == m.validate wideSources

-- Positive control 3: computed expressions over non-contiguous wide columns are remapped soundly.
#guard Id.run do
  let m : MultiRoot := .single
    [ .union true 0 1,
      .project [.add (.col 2) (.col 4)] 1,
      .project [.mul (.col 1) (.lit 2)] 0,
      .scan "wide" ]
  let some p := CertifiedPlan.check wideSources m | return false
  let [alt] := UnionReuseTopicRule.offer p.val | return false
  let expected : Graph :=
    [ .union true 0 1,
      .project [.add (.col 0) (.col 1)] 1,
      .project [.mul (.col 2) (.lit 2)] 0,
      .tableSpool 0,
      .project [.col 2, .col 4, .col 1] 2,
      .values [] [],
      .values [] [],
      .scan "wide" ]
  return alt.output.dag.graph == expected &&
    alt.output.dag.eval wideDb == [[[140], [245], [2], [4]]] &&
    alt.output.dag.eval wideDb == m.eval wideDb &&
    alt.output.dag.validate wideSources == m.validate wideSources

-- Positive control 4: multi-root DAG preserving a second consumer of the original scan.
#guard hasChangedOffer wideSources wideDb
  ⟨[ .union true 0 1,
     .project [.col 1, .col 3] 1,
     .project [.col 1, .col 4] 0,
     .scan "wide" ], [0, 3]⟩

-- Negative control 1: `UNION DISTINCT` must not be rewritten by `mat.scan-reuse-union`.
#guard hasNoOffer wideSources
  (.single
    [ .union false 0 1,
      .project [.col 1, .col 3] 1,
      .project [.col 1, .col 4] 0,
      .scan "wide" ])

-- Negative control 2: identical projections (`es₁ == es₂`) are left to `materialize.share`.
#guard hasNoOffer wideSources
  (.single
    [ .union true 0 1,
      .project [.col 1, .col 3] 1,
      .project [.col 1, .col 3] 0,
      .scan "wide" ])

-- Negative control 3: union of column demands is not strictly narrower than the scan width (3 == 3).
#guard hasNoOffer wideSources
  (.single
    [ .union true 0 1,
      .project [.col 0, .col 1] 1,
      .project [.col 0, .col 2] 0,
      .scan "narrow3" ])

-- Negative control 4: projections over different base tables must not be merged.
#guard hasNoOffer wideSources
  (.single
    [ .union true 0 1,
      .project [.col 1, .col 3] 1,
      .project [.col 1, .col 4] 1,
      .scan "wide",
      .scan "wide2" ])

-- Negative control 5: non-project branch (`filter`) over the same wide scan.
#guard hasNoOffer wideSources
  (.single
    [ .union true 0 1,
      .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 5] 1,
      .filter (.gt (.col 1) (.lit 0)) 0,
      .scan "wide" ])

-- Negative control 6: `INTERSECT ALL` and `MINUS ALL` are not rewritten.
#guard hasNoOffer wideSources
  (.single
    [ .intersect true 0 1,
      .project [.col 1, .col 3] 1,
      .project [.col 1, .col 4] 0,
      .scan "wide" ])

#guard hasNoOffer wideSources
  (.single
    [ .minus true 0 1,
      .project [.col 1, .col 3] 1,
      .project [.col 1, .col 4] 0,
      .scan "wide" ])

-- Compile-time axiom hygiene check (no sorry, native_decide, or custom axioms).
run_cmd do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Lean.Name :=
    [ `SummonDB.DAG.remapExpr_eval
    , `SummonDB.DAG.project_remap_narrow
    , `SummonDB.DAG.unionReuseExpansion
    , `SummonDB.DAG.unionReuseExpansion_no_union_distinct
    , `SummonDB.DAG.UnionReuseTopicRule ]
  for nm in targets do
    let axioms ← Lean.collectAxioms nm
    for ax in axioms do
      if !allowed.contains ax then
        throwError s!"Unexpected axiom {ax} in {nm}"

end SummonDB.Tests.Integration
