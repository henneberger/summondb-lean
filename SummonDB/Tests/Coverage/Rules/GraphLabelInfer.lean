import SummonDB.Optimizer
import SummonDB.Verification.Alternatives
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphLabelInfer
open DAG Verification

/-- Only the production `graph.label-infer` rule is enabled. -/
private def rules := SummonDB.Rules.Graph.graphRules.filter (·.id == "graph.label-infer")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def pass : Pass :=
  SummonDB.Rules.Graph.Planning.labelInfer.toPass "graph.label-infer"

/-- Scans are typed by the schema for validation; no literal tables are used. -/
private def sources : Schemas := fun name =>
  if name == "nodes" then some [.number, .scalar .text]
  else if name == "edges" then some [.number, .scalar .text, .number]
  else none

private def person : Cell := Cell.text "Person"
private def city : Cell := Cell.text "City"

private def data : DB := fun name =>
  if name == "nodes" then
    [[1, person], [2, person], [3, city], [.null, person], [1, person]]
  else if name == "edges" then
    [[1, person, 2], [2, city, 3], [1, person, 2], [.null, person, 1]]
  else []

/-- `label = label` endpoint equality of the relationship pattern. -/
private def p : Pred := .eq (.col 1) (.col 3)

/-- The trusted schema label `Person` on the node label column. -/
private def qLabel : Pred := .eq (.col 1) (.lit (Cell.text "Person"))

/-! ### Independently specified rows (hand computed from the tables above) -/

/-- Nodes labelled `Person`, in scan order (duplicates and NULL id kept). -/
private def leftTable : Table :=
  [[1, person], [2, person], [.null, person], [1, person]]

/-- Edges whose `src` (`col 0`) is the literal `1` (a second reader of the edge scan). -/
private def srcOneEdges : Table := [[1, person, 2], [1, person, 2]]

/-- Edge scan with its destination label restricted to `Person`. -/
private def personEdges : Table :=
  [[1, person, 2], [1, person, 2], [.null, person, 1]]

private def edgesTable : Table :=
  [[1, person, 2], [2, city, 3], [1, person, 2], [.null, person, 1]]

/-- `join inner (col 1 = col 3)` of `leftTable` and `edgesTable`. -/
private def joined : Table :=
  [[1, person, 1, person, 2], [1, person, 1, person, 2], [1, person, .null, person, 1],
   [2, person, 1, person, 2], [2, person, 1, person, 2], [2, person, .null, person, 1],
   [.null, person, 1, person, 2], [.null, person, 1, person, 2], [.null, person, .null, person, 1],
   [1, person, 1, person, 2], [1, person, 1, person, 2], [1, person, .null, person, 1]]

/-- Root order `[0,0,1,2]`: the join twice, the shared edge-filter consumer, the raw edge scan. -/
private def expected : List Table := [joined, joined, srcOneEdges, edgesTable]

/-! ### Input plan: `[join, edgeFilter, edgeScan, labelFilter, nodeProject, nodeScan]`

Offsets (relative to the next node): the join reads the node label producer at `2`
and the edge scan at `1`; the label-filtered node producer and the raw edge scan are
both shared by other roots. -/

private def input : MultiRoot :=
  ⟨[.join .inner p 2 1,
    .filter (.eq (.col 0) (.lit 1)) 0,
    .scan "edges",
    .filter qLabel 0,
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 1, 2]⟩

/-- After `labelInfer`: the derived `Person` filter is inserted above the edge scan.
Node references are relative to the next node; roots are absolute. -/
private def rewritten : MultiRoot :=
  ⟨[.join .inner p 3 0,
    .filter qLabel 1,
    .filter (.eq (.col 0) (.lit 1)) 0,
    .scan "edges",
    .filter qLabel 0,
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 2, 3]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, physicalDepth := some 0,
    disabled := if enabled then [] else ["graph.label-infer"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.label-infer" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The exact root schema list shared by input and rewritten plans. -/
private def rootSchemas : List Schema :=
  [[.number, .scalar .text, .number, .scalar .text, .number],
   [.number, .scalar .text, .number, .scalar .text, .number],
   [.number, .scalar .text, .number],
   [.number, .scalar .text, .number]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "graph.label-infer" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pass.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step pass input = rewritten ∧
    (MultiRoot.step pass input).validate sources = some rootSchemas ∧
    input.validate sources = some rootSchemas := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression_costs :
    opt.objective input = 26100 ∧
    opt.objective rewritten = 13900 ∧
    (MultiRoot.step pass input).eval data = [joined, joined, srcOneEdges, edgesTable] := by
  decide

/-- Negative control: a semi join is not an inner join, so it is left untouched. -/
private def semiInput : MultiRoot :=
  ⟨[.join .semi p 2 1,
    .filter (.eq (.col 0) (.lit 1)) 0,
    .scan "edges",
    .filter qLabel 0,
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 1, 2]⟩

/-- Negative control: no cross-column endpoint equality in the join predicate. -/
private def noEquiInput : MultiRoot :=
  ⟨[.join .inner (.eq (.col 1) (.lit (Cell.text "City"))) 2 1,
    .filter (.eq (.col 0) (.lit 1)) 0,
    .scan "edges",
    .filter qLabel 0,
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 1, 2]⟩

/-- Negative control: the left fact is a NULL constant, which SQL `=` never matches. -/
private def nullLeftInput : MultiRoot :=
  ⟨[.join .inner p 2 1,
    .filter (.eq (.col 0) (.lit 1)) 0,
    .scan "edges",
    .filter (.isNull (.col 0)) 0,
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 1, 2]⟩

private def nullLeftRows : Table :=
  [[.null, person, 1, person, 2], [.null, person, 1, person, 2], [.null, person, .null, person, 1]]

/-- Negative control: the right producer is already a filter that entails the label. -/
private def taggedInput : MultiRoot :=
  ⟨[.join .inner p 2 0,
    .filter qLabel 0,
    .scan "edges",
    .filter qLabel 0,
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 1, 2]⟩

/-- Negative control: the left producer's width is not known (`scan`). -/
private def noWidthInput : MultiRoot :=
  ⟨[.join .inner p 0 1,
    .scan "nodes",
    .scan "edges"], [0, 1, 2]⟩

/-- Negative control: width is known but neither side proves a constant. -/
private def noFactsInput : MultiRoot :=
  ⟨[.join .inner p 1 0,
    .scan "edges",
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 1, 2]⟩

private def noWidthRows : Table :=
  [[1, person, 1, person, 2], [1, person, 1, person, 2], [1, person, .null, person, 1],
   [2, person, 1, person, 2], [2, person, 1, person, 2], [2, person, .null, person, 1],
   [3, city, 2, city, 3],
   [.null, person, 1, person, 2], [.null, person, 1, person, 2], [.null, person, .null, person, 1],
   [1, person, 1, person, 2], [1, person, 1, person, 2], [1, person, .null, person, 1]]

private def nodesTable : Table :=
  [[1, person], [2, person], [3, city], [.null, person], [1, person]]

/-- Mirror direction: the right producer proves a constant, so the left scan is tightened. -/
private def mirrorPred : Pred := .eq (.col 0) (.col 4)

private def mirrorInput : MultiRoot :=
  ⟨[.join .inner mirrorPred 2 0,
    .filter (.eq (.col 2) (.lit 2)) 0,
    .scan "edges",
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 1, 2]⟩

private def mirrorRewritten : MultiRoot :=
  ⟨[.join .inner mirrorPred 0 1,
    .filter (.eq (.col 0) (.lit 2)) 2,
    .filter (.eq (.col 2) (.lit 2)) 0,
    .scan "edges",
    .project [.col 0, .col 1] 0,
    .scan "nodes"], [0, 0, 2, 3]⟩

private def mirrorJoined : Table := [[2, person, 1, person, 2], [2, person, 1, person, 2]]

private def mirrorExpected : List Table :=
  [mirrorJoined, mirrorJoined, srcOneEdges, edgesTable]

private def mirrorRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := mirrorInput, sources, strategy, physicalDepth := some 0 }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mirror_regression : MultiRoot.step pass mirrorInput = mirrorRewritten ∧
    (MultiRoot.step pass mirrorInput).validate sources =
      some [[.number, .scalar .text, .number, .scalar .text, .number],
            [.number, .scalar .text, .number, .scalar .text, .number],
            [.number, .scalar .text, .number],
            [.number, .scalar .text, .number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req := request strategy enabled
  let some r := opt.optimize req | return false
  let shape := if enabled then r.plan == rewritten else r.plan == input
  let costOK := if enabled then r.cost == 13900 && r.cost < opt.objective input
                else r.cost == 26100 && r.cost == opt.objective input
  let rowsOK := r.execute data == expected
  let typed := r.plan.validate sources == some rootSchemas
  let offered := if enabled then
    (Verification.enumerate (Optimizer.Candidate.steps opt req r.input)
      (Optimizer.Candidate.initial opt req r.input)).any fun y =>
        y.logical.output.dag == rewritten
    else true
  return shape && costOK && rowsOK && typed && offered

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

private def mirrorCheck (strategy : Strategy) : Bool := Id.run do
  let req := mirrorRequest strategy
  let some r := opt.optimize req | return false
  let costOK := r.cost == 13600 && r.cost < 25800
  return r.plan == mirrorRewritten && costOK && r.execute data == mirrorExpected &&
    r.plan.validate sources == mirrorInput.validate sources

#guard mirrorCheck .exact
#guard mirrorCheck (.bounded 1)
#guard mirrorCheck (.hep 1)

/-- Run one negative control through the optimizer: validation succeeds, the pass offers
nothing, and the plan and rows are unchanged. -/
private def negative (q : OptimizationRequest) (rows : List Table) : Bool := Id.run do
  let some r := opt.optimize q | return false
  return r.plan == q.plan && r.execute data == rows && (r.plan.validate q.sources).isSome

private def nmRequest (plan : MultiRoot) (strategy : Strategy := .exact) : OptimizationRequest :=
  { plan, sources, strategy, physicalDepth := some 0 }

#guard negative (nmRequest semiInput) [leftTable, leftTable, srcOneEdges, edgesTable]
#guard negative (nmRequest noEquiInput) [[], [], srcOneEdges, edgesTable]
#guard negative (nmRequest nullLeftInput) [nullLeftRows, nullLeftRows, srcOneEdges, edgesTable]
#guard negative (nmRequest taggedInput) [joined, joined, personEdges, edgesTable]
#guard negative (nmRequest noWidthInput) [noWidthRows, nodesTable, edgesTable]
#guard negative (nmRequest noFactsInput) [noWidthRows, edgesTable, nodesTable]

def evidence : Evidence :=
  ⟨"graph.label-infer", ``SummonDB.Rules.Graph.Planning.labelInfer, ``sound,
   ``Optimizer.optimize, ``regression,
   "Inner join label inference from schema-proven constants: left- and right-producer constants, shared edge scan, repeated roots, NULL and duplicate rows, optimistic exact/bounded/HEP searches plus near misses"]⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphLabelInfer
