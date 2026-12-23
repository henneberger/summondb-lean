import SummonDB.Rules.Graph.EdgeBind
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def edgeBindSpecAll : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 2], all := true, limit := 2 }

private def edgeBindSpecDistinct : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 2], all := false, limit := 3 }

private def edgeSchema3 : Schema := [.number, .number, .number]

/-- Parallel edges `(1, 2)` with distinct unread edge payloads `100` and `200`,
followed by `(2, 3, 300)`. Dropping the unread 3rd column must keep both `[1, 2]` rows. -/
private def parallelEdges3 : Table :=
  [[1, 2, 100], [1, 2, 200], [2, 3, 300]]

private def edgeBindGraph : Graph :=
  [ .repeatUnion edgeBindSpecAll 0 1,
    .values [.number] [[1]],
    .values edgeSchema3 parallelEdges3 ]

/-- Integration witness for `graph.edge-bind-elide`:
- root 0: bag-semantics `repeatUnion` (`all := true`) over 3-column literal edges where only the
  2-column prefix `[src, dst]` is referenced by `condition` and `project`;
- root 1 (node 2): shared consumer referencing the full 3-column literal edge table. -/
def EdgeBindWitness : Witness :=
  { id := "graph.edge-bind-elide"
    graph := edgeBindGraph
    roots := [0, 2] }

/-! ## Soundness & Witness Theorems -/

theorem edgeBindTopicRule_offer_sound {s : Schemas} (p : CertifiedPlan s)
    {a : Alternative p} (ha : a ∈ EdgeBindTopicRule.offer p) :
    Refines (fun db => db.Conforms s) .bag a.output.dag p.dag ∧ a.output.dag.validate s = some p.schemas :=
  ⟨Rule.offer_preserves ha, a.validate_eq⟩

theorem edgeBindWitness_eval :
    MultiRoot.eval EdgeBindWitness.db ⟨EdgeBindWitness.graph, EdgeBindWitness.roots⟩ =
      [[[1], [2], [2], [3], [3]], [[1, 2, 100], [1, 2, 200], [2, 3, 300]]] := by
  decide

/-- Counterexample showing why `graph.edge-bind-elide` must not deduplicate narrowed edges:
under `all := true`, deduplicating `parallelEdges3.map (List.take 2)` loses bag multiplicity. -/
theorem edgeBind_bag_multiplicity_ne_dedup :
    edgeBindSpecAll.run [[1]] (parallelEdges3.map (List.take 2)) =
      [[1], [2], [2], [3], [3]] ∧
    edgeBindSpecAll.run [[1]] (parallelEdges3.map (List.take 2)).eraseDups ≠
      edgeBindSpecAll.run [[1]] parallelEdges3 := by
  decide

/-! ## Direct Rule Metadata & Changed-Offer Verification -/

#guard EdgeBindTopicRule.id == "graph.edge-bind-elide"
#guard EdgeBindTopicRule.phases == [.explore]
#guard EdgeBindTopicRule.priority == 45

private def hasChangedOffer (sources : Schemas) (db : DB) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let offers := EdgeBindTopicRule.offer p.val
  let rows := m.eval db
  return !offers.isEmpty && offers.all fun a =>
    a.output.dag != m &&
    a.output.dag.eval db == rows &&
    a.output.dag.validate sources == m.validate sources

private def hasNoOffer (sources : Schemas) (m : MultiRoot) : Bool := Id.run do
  let some p := CertifiedPlan.check sources m | return false
  return (EdgeBindTopicRule.offer p.val).isEmpty

-- Positive 1: main multi-root witness (`all := true`, preserves bag multiplicities and root 1)
#guard hasChangedOffer EdgeBindWitness.sources EdgeBindWitness.db
  ⟨EdgeBindWitness.graph, EdgeBindWitness.roots⟩

-- Positive 1b: inspect narrowed literal edge node, preserved full edge node, and idempotence
#guard Id.run do
  let m : MultiRoot := ⟨EdgeBindWitness.graph, EdgeBindWitness.roots⟩
  let some p := CertifiedPlan.check EdgeBindWitness.sources m | return false
  let [alt] := EdgeBindTopicRule.offer p.val | return false
  let out := alt.output.dag
  let hasNarrow := out.graph.any fun
    | .values [.number, .number] [[1, 2], [1, 2], [2, 3]] => true
    | _ => false
  let hasFull := out.graph.any fun
    | .values [.number, .number, .number] [[1, 2, 100], [1, 2, 200], [2, 3, 300]] => true
    | _ => false
  let idempotent := (EdgeBindTopicRule.offer alt.output).isEmpty
  return hasNarrow && hasFull && idempotent &&
    out.eval EdgeBindWitness.db ==
      [[[1], [2], [2], [3], [3]], [[1, 2, 100], [1, 2, 200], [2, 3, 300]]]

-- Positive 2: single-root set-semantics (`all := false`) narrowing 3 columns to 2
#guard hasChangedOffer EdgeBindWitness.sources EdgeBindWitness.db
  (.single
    [ .repeatUnion edgeBindSpecDistinct 0 1,
      .values [.number] [[1]],
      .values edgeSchema3 parallelEdges3 ])

-- Positive 3: partial narrowing (4 columns -> 3 columns when condition reads edge col 2)
private def edgeCondUsesCol2 : Iteration :=
  { condition := .and (.eq (.col 0) (.col 1)) (.gt (.col 3) (.lit 0))
    project := [.col 2]
    all := true
    limit := 2 }

#guard hasChangedOffer EdgeBindWitness.sources EdgeBindWitness.db
  (.single
    [ .repeatUnion edgeCondUsesCol2 0 1,
      .values [.number] [[1]],
      .values [.number, .number, .number, .number]
        [[1, 2, 5, 99], [1, 2, 5, 88], [2, 3, 7, 77]] ])

-- Positive 4: zero-column edge prefix (`k = 0`) still preserves bag multiplicity
private def edgeUsesNoEdgeCols : Iteration :=
  { condition := .eq (.col 0) (.lit 1)
    project := [.col 0]
    all := true
    limit := 1 }

#guard Id.run do
  let m : MultiRoot := .single
    [ .repeatUnion edgeUsesNoEdgeCols 0 1,
      .values [.number] [[1]],
      .values [.number, .number] [[10, 20], [30, 40]] ]
  let some p := CertifiedPlan.check EdgeBindWitness.sources m | return false
  let [alt] := EdgeBindTopicRule.offer p.val | return false
  let hasEmptySchema := alt.output.dag.graph.any fun
    | .values [] [[], []] => true
    | _ => false
  return hasEmptySchema &&
    alt.output.dag.eval EdgeBindWitness.db == [[[1], [1], [1]]] &&
    alt.output.dag.validate EdgeBindWitness.sources == m.validate EdgeBindWitness.sources

/-! ## Negative Controls -/

private def edgeBindSources : Schemas
  | "edges3" => some edgeSchema3
  | _ => some [.number]

-- Negative control 1: no actual edge narrowing (edge table already has only the 2 used columns)
#guard hasNoOffer edgeBindSources
  (.single
    [ .repeatUnion edgeBindSpecAll 0 1,
      .values [.number] [[1]],
      .values [.number, .number] [[1, 2], [2, 3]] ])

-- Negative control 2: iteration condition reads the trailing edge column (`col 3`)
#guard hasNoOffer edgeBindSources
  (.single
    [ .repeatUnion edgeCondUsesCol2 0 1,
      .values [.number] [[1]],
      .values edgeSchema3 parallelEdges3 ])

-- Negative control 3: iteration project reads the trailing edge column (`col 3`)
private def edgeProjUsesCol2 : Iteration :=
  { condition := .eq (.col 0) (.col 1)
    project := [.col 3]
    all := true
    limit := 2 }

#guard hasNoOffer edgeBindSources
  (.single
    [ .repeatUnion edgeProjUsesCol2 0 1,
      .values [.number] [[1]],
      .values edgeSchema3 parallelEdges3 ])

-- Negative control 4: non-literal edge input (`.scan`) must not be rewritten
#guard hasNoOffer edgeBindSources
  (.single
    [ .repeatUnion edgeBindSpecAll 0 1,
      .values [.number] [[1]],
      .scan "edges3" ])

-- Negative control 5: non-prefix gap (middle column unused, last column used) -> no narrowing
private def edgeGapSpec : Iteration :=
  { condition := .eq (.col 0) (.col 1)
    project := [.col 3]
    all := false
    limit := 2 }

#guard hasNoOffer edgeBindSources
  (.single
    [ .repeatUnion edgeGapSpec 0 1,
      .values [.number] [[1]],
      .values edgeSchema3 [[1, 999, 2], [2, 888, 3]] ])

-- Negative control 6: empty edge schema (`[]`) cannot be narrowed further
#guard hasNoOffer edgeBindSources
  (.single
    [ .repeatUnion edgeUsesNoEdgeCols 0 1,
      .values [.number] [[1]],
      .values [] [[], []] ])

end SummonDB.Tests.Integration
