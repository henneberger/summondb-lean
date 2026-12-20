import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphEdgeBindElide
open DAG Verification

/-!
# Coverage evidence for `graph.edge-bind-elide`

The registered rule `graph.edge-bind-elide` (production file
`SummonDB/Rules/Graph/EdgeBind.lean`, exploration phase, priority 45) narrows the
literal `.values` edge relation feeding a `repeatUnion` when neither the iteration
condition nor its step projection reads the trailing edge columns.

The chain fixed for the regression is

  `[.repeatUnion spec (i + 1) 0, .values edgeSchema rows, .values seedSchema seed]`
  with roots `[0, 2, 0]`

so the edge reference `j = 0` is the literal right after the recursion, the
frontier root `i + 1 = 1` is the seed `.values` with derivable width `w`, and the
remaining root `2` re-reads the untouched original edge literal (all columns kept).
-/

/-- The production rule ID under test. -/
private def ruleId : String := "graph.edge-bind-elide"

/-- The production registry with every other rule disabled, so the only possible
offer in the pipeline is `graph.edge-bind-elide` itself. -/
private def rules : List Rule :=
  standardRegistry.rules.filter (·.id == ruleId)

private def disabled : List String :=
  standardRegistry.rules.map (·.id) |>.filter (· != ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number, .number]

/-- Edge rows: width-3 rows containing a NULL and a duplicate row. -/
private def edgeRows : Table :=
  [[1, 9, 9], [.null, 8, 8], [1, 9, 9], [2, 7, 7]]

private def edgeSchema : Schema := [.number, .number, .number]

private def seedSchema : Schema := [.number]

private def seedRows : Table := [[1]]

/-- `spec`: condition and projection read only the trailing edge column 2, so the
frontier width `w = 1` gives `k = usedEdgePrefix 1 spec = 2`. -/
private def spec : Iteration :=
  { condition := .notDistinct (.col 2) (.col 1), project := [.col 2], limit := 4 }

/-- The narrowing expected from `edgeBindElideRule`: edge rows truncated to their
first `k = 2` columns, schema truncated to `[.number, .number]`. -/
private def edgeRowsNarrow : Table := edgeRows.map (List.take 2)

private def edgeSchemaNarrow : Schema := edgeSchema.take 2

/-- The narrowed plan actually selected by `Optimizer.optimize`. -/
private def expected : MultiRoot :=
  ⟨[.repeatUnion spec 2 0, .values seedSchema seedRows,
    .values edgeSchemaNarrow edgeRowsNarrow], [0, 3, 0]⟩

/-- The original, unrewritten plan. -/
private def input : MultiRoot :=
  ⟨[.repeatUnion spec 1 0, .values seedSchema seedRows,
    .values edgeSchema edgeRows], [0, 2, 0]⟩

private def data : DB := fun _ => edgeRows

/-- Schemas of the originally elaborated plan (roots `[0, 2, 0]`). -/
private def inputSchemas : List Schema :=
  [[.number], [.number, .number, .number], [.number, .number, .number]]

/-- Schemas of the narrowed plan (roots `[0, 3, 0]`; the shared edge literal at root
`3` is narrowed to `[.number, .number]`). -/
private def outSchemas : List Schema :=
  [[.number], [.number, .number], [.number, .number]]

/-- Rows of the originally elaborated plan, pinned independently: root `0` (the
recursion over the full-width edge literal) yields `[[9], [9], [8]]` (bag order and
duplicate multiplicity preserved), the seed root `2` is `[[1]]`, and the repeated root
`0` yields the same narrowed output again. -/
private def inputRows : List Table :=
  [[[9], [9], [8]], [[1]], [[9], [9], [8]]]

/-- Rows of the narrowed plan for all roots, pinned independently: root `0` is
`[[9], [9], [8]]`, root `1` is the seed `[[1]]`, and root `3` is the shared edge
literal with only its first `k = 2` columns (NULL and duplicate rows kept verbatim). -/
private def outRows : List Table :=
  [[[9], [9], [8]], [[1]], [[1, 9], [.null, 8], [1, 9], [2, 7]]]

/-- Request builder: all rules but `graph.edge-bind-elide` disabled. -/
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then disabled else ruleId :: disabled }

/-- Baseline request: every production rule disabled and the same optimizer, so no
offer can be taken and the plan stays the original `input`. -/
private def baselineRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := standardRegistry.rules.map (·.id) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- All-database preservation of the production node-local rewrite. -/
theorem preserves (db : DB) (g : Graph) (n : Node) :
    (edgeBindElideRule.apply g n).result db g = n.exec db (read (tables db g)) :=
  edgeBindElideRule.sound db g n

/-- The same rewrite in the certified-pass shape used by the optimizer. -/
theorem edgeBindElide_preserves (db : DB) (m : MultiRoot) :
    (edgeBindElide.run m).eval db = m.eval db :=
  edgeBindElide.preserves db m

/-- All-database equivalence of the multi-root rebuild at any fixed node id: every root
read of the rebuilt graph equals the corresponding read of the original graph, so
repeated roots, shared scans and the untouched original edge literal are all preserved. -/
theorem rebuild_equivalent (db : DB) (g : Graph) (atId : Option Nat) (i : Nat) :
    let b := edgeBindElideRule.rebuild atId g
    read (tables db b.graph) (b.translate i) = read (tables db g) i := by
  exact edgeBindElideRule.correct db atId g i

/-- Multi-root rebuild for this exact expansion preserves all root results in order. -/
theorem rebuild_roots (db : DB) (m : MultiRoot) (atId : Option Nat) :
    (m.rebuild edgeBindElideRule atId).eval db = m.eval db :=
  MultiRoot.rebuild_correct edgeBindElideRule atId db m

/-- Plan-level, optimizer-level soundness for the exact rule: validation is preserved,
execution equals the original plan's evaluation on every database, and conforming
inputs stay typed. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (edgeBindElideRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (db : DB) (m : MultiRoot), (edgeBindElide.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, preserves, edgeBindElide_preserves, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, ?_, ?_⟩
  · rw [r.execute_correct db backend, ← r.original]
    exact r.sound db
  · exact r.execute_typed hd backend

/-- Fully executed optimizer check: exact selected plan, exact rows for all roots
(repeated root order included), exact schemas (equal to the original plan's), plan
validity, and a strictly cheaper cost than the same optimizer on the fully-disabled
baseline. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let some b := opt.optimize (baselineRequest strategy) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let rows := if enabled then outRows else inputRows
  let schemas := if enabled then outSchemas else inputSchemas
  let costOK := if enabled then r.cost < b.cost else r.cost == b.cost &&
    r.cost == opt.objective input
  return shape && costOK && r.plan.valid &&
    r.execute data == rows &&
    r.plan.validate (request strategy enabled).sources == some schemas &&
    r.plan.validate (request strategy enabled).sources ==
      input.validate (request strategy enabled).sources

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Independent concrete regression on this exact rewrite: the step produces the
narrowed plan, its exact schema assignment, and the independently pinned rows for all
roots (the repeated root `[0, 3, 0]` yields the same narrowed table twice). -/
theorem regression :
    MultiRoot.step edgeBindElide input = expected ∧
    (MultiRoot.step edgeBindElide input).validate sources = some outSchemas ∧
    (MultiRoot.step edgeBindElide input).eval data = outRows := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The registered rule appears exactly once in the production registry. -/
#guard (standardRegistry.rules.filter (·.id == ruleId)).length = 1

def evidence : Evidence :=
  ⟨"graph.edge-bind-elide", ``edgeBindElideRule, ``sound, ``Optimizer.optimize, ``regression,
   "Narrow unused trailing edge columns of a literal values edge relation feeding a \
repeatUnion when condition and projection read only the first k < e columns; repeated roots, \
the untouched original edge literal, NULL/duplicate/empty edge rows, and exact/bounded-1/hep-1/\
disabled optimizer routes. Scope limits: the edge reference is the node immediately following \
the recursion in the chain, the edge relation is a literal .values, and narrowing is guarded \
by project.length == w (k = usedEdgePrefix w spec < e). Node-local: the score comparison \
between offers was not machine-verified here."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphEdgeBindElide
