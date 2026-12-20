import SummonDB.Rules.Projection.PushExpr
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def pushExprSources : Schemas
  | "left" => some [.number, .number]
  | "right" => some [.number, .number]
  | _ => some [.number, .number]

private def pushExprDb : DB
  | "left" => [[1, 10], [1, 10], [2, 20]]
  | "right" => [[1, 100], [1, 200], [2, 300]]
  | _ => []

private def leftValues : Node :=
  .values [.number, .number] [[1, 10], [1, 10], [2, 20], [3, 30]]

private def rightValues : Node :=
  .values [.number, .number] [[1, 100], [1, 200], [2, 300]]

/-- Integration witness for `proj.expr-pushdown`: pushes a nontrivial left-only computed
    expression below an inner join with nonempty matches and duplicate rows. -/
def PushExprWitness : Witness :=
  { id := "proj.expr-pushdown"
    graph :=
      [ .project [.col 0, .add (.mul (.col 1) (.lit 2)) (.lit 5)] 0
      , .join .inner (.eq (.col 0) (.col 2)) 0 1
      , leftValues
      , rightValues ]
    sources := pushExprSources
    db := pushExprDb }

/-! ## Descriptor Checks -/

#guard PushExprTopicRule.id == "proj.expr-pushdown"
#guard PushExprTopicRule.family == "projection"
#guard PushExprTopicRule.phases == [.explore]
#guard PushExprTopicRule.priority == 45

private def hasChangedOffer (sources : Schemas) (db : DB) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := PushExprTopicRule.offer p.val
  let rows := m.eval db
  return !offers.isEmpty && offers.all fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == rows &&
    a.output.dag.validate sources == m.validate sources

private def offerIsIdempotent (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let changed := (PushExprTopicRule.offer p.val).filter fun a => a.output.dag != m
  if changed.isEmpty then return false
  return changed.all fun a =>
    (PushExprTopicRule.offer a.output).isEmpty

private def hasNoOffer (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (PushExprTopicRule.offer p.val).isEmpty

/-! ## Positive Controls -/

-- Primary witness: nonempty inner join with duplicate left rows and multiple right matches
#guard hasChangedOffer PushExprWitness.sources PushExprWitness.db
  ⟨PushExprWitness.graph, PushExprWitness.roots⟩

#guard offerIsIdempotent PushExprWitness.sources
  ⟨PushExprWitness.graph, PushExprWitness.roots⟩

-- Verify concrete nonempty duplicate output and pushed plan structure on primary witness
#guard Id.run do
  let m : MultiRoot := ⟨PushExprWitness.graph, PushExprWitness.roots⟩
  let some p := CertifiedPlan.check PushExprWitness.sources m | return false
  let [alt] := PushExprTopicRule.offer p.val | return false
  let pushed := alt.output.dag
  let out := pushed.eval PushExprWitness.db
  let expected : List Table := [[[1, 25], [1, 25], [1, 25], [1, 25], [2, 45]]]
  let hasShiftedJoin := pushed.graph.any fun
    | .join .inner (.eq (.col 0) (.col 3)) _ _ => true
    | _ => false
  let hasRestoreProj := pushed.graph.any fun
    | .project [.col 0, .col 2] _ => true
    | _ => false
  let hasPushedLeftProj := pushed.graph.any fun
    | .project [.col 0, .col 1, .add (.mul (.col 1) (.lit 2)) (.lit 5)] _ => true
    | _ => false
  let rows := out.headD []
  return out == expected &&
    !rows.isEmpty &&
    rows.eraseDups.length < rows.length &&
    hasShiftedJoin && hasRestoreProj && hasPushedLeftProj

-- Multiple nontrivial computed expressions interleaved with trivial slots
#guard hasChangedOffer pushExprSources pushExprDb
  (.single
    [ .project [.lit 99, .abs (.col 1), .col 0, .add (.col 0) (.col 1)] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

-- `.calc` with a cross-side filter predicate and left-only nontrivial computed projection
#guard hasChangedOffer pushExprSources pushExprDb
  (.single
    [ .calc (.gt (.col 3) (.lit 150)) [.col 0, .add (.col 1) (.lit 7)] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

-- Certified left width via `.project` over `.scan`, with uncertified `.scan` on right
#guard hasChangedOffer pushExprSources pushExprDb
  (.single
    [ .project [.add (.col 0) (.col 1)] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 2
    , .project [.col 0, .col 1] 0
    , .scan "left"
    , .scan "right" ])

-- Multi-root witness sharing the inner join node
#guard hasChangedOffer PushExprWitness.sources PushExprWitness.db
  ⟨PushExprWitness.graph, [0, 1]⟩

-- Empty inner join result still rewrites soundly
#guard hasChangedOffer pushExprSources pushExprDb
  (.single
    [ .project [.add (.col 0) (.col 1)] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , .values [.number, .number] [[9, 90]]
    , rightValues ])

/-! ## Negative Controls -/

-- 1. Projection references a right-side column (not left-only)
#guard hasNoOffer pushExprSources
  (.single
    [ .project [.add (.col 0) (.lit 1), .col 2] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

-- 2. Computed expression combines left and right columns (not left-only)
#guard hasNoOffer pushExprSources
  (.single
    [ .project [.add (.col 0) (.col 2)] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

-- 3. Trivial left-only projections (no nontrivial computed expression with size > 1)
#guard hasNoOffer pushExprSources
  (.single
    [ .project [.col 0, .col 1] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

#guard hasNoOffer pushExprSources
  (.single
    [ .project [.col 0, .lit 42] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

-- 4. Only push left expressions where the join never null-extends the left input.
#guard hasChangedOffer pushExprSources pushExprDb
  (.single
    [ .project [.add (.col 1) (.lit 1)] 0
    , .join (.left 2) (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

#guard hasNoOffer pushExprSources
  (.single
    [ .project [.add (.col 1) (.lit 1)] 0
    , .join (.right 2) (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

#guard hasNoOffer pushExprSources
  (.single
    [ .project [.add (.col 1) (.lit 1)] 0
    , .join (.full 2 2) (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

#guard hasChangedOffer pushExprSources pushExprDb
  (.single
    [ .project [.add (.col 1) (.lit 1)] 0
    , .join .semi (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

#guard hasChangedOffer pushExprSources pushExprDb
  (.single
    [ .project [.add (.col 1) (.lit 1)] 0
    , .join .anti (.eq (.col 0) (.col 2)) 0 1
    , leftValues
    , rightValues ])

-- 5. Uncertified left input width (`.scan` directly on left side of inner join)
#guard hasNoOffer pushExprSources
  (.single
    [ .project [.add (.col 0) (.col 1)] 0
    , .join .inner (.eq (.col 0) (.col 2)) 0 1
    , .scan "left"
    , rightValues ])

-- 6. Non-join child under `.project`
#guard hasNoOffer pushExprSources
  (.single
    [ .project [.add (.col 0) (.col 1)] 0
    , .filter (.gt (.col 0) (.lit 0)) 0
    , leftValues ])

end SummonDB.Tests.Integration
