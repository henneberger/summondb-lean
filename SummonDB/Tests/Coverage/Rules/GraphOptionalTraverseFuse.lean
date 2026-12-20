import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphOptionalTraverseFuse
open DAG Verification

/-!
# Coverage evidence for `graph.optional-traverse-fuse`

The registered rule `graph.optional-traverse-fuse` (production file
`SummonDB/Rules/Graph/Optional.lean`, exploration phase, priority 45) fuses an
optional left-outer one-step traversal whose seed is a `UNION ALL` of two
optional left-outer traversals over the *same* edge relation into a single
optional traversal over the unioned seed:

  `.union true (optStep w p a e) (optStep w p b e)`

becoming

  `.join (.left w) p (.union true a b) e`

with the same exact row order and multiplicity (one NULL-padded row per
unmatched seed).

The fixed chain is

```
0: union true 0 1        -- UNION ALL of the two optional traversals
1: join (.left 1) p 1 3  -- seed `a` (ref 1 -> node 3),  edge `e` (ref 3 -> node 5)
2: join (.left 1) p 1 2  -- seed `b` (ref 1 -> node 4),  edge `e` (ref 2 -> node 5)
3: scan "a"
4: scan "b"
5: scan "e"
```

with roots `[0, 4, 0]`. The edge scan `e` is shared by both optional traversals
and root `0` is repeated. After the rewrite the two joins are dead, so
`MultiRoot.prune` replaces them with `.values [] []`, and the roots translate to
`[0, 5, 0]` (`4 -> translate 4 = 5`: node `5` of the fused graph is `scan "b"`).
-/

/-- The production rule ID under test. -/
private def ruleId : String := "graph.optional-traverse-fuse"

/-- The production registry with every other rule disabled, so the only possible
offer in the pipeline is `graph.optional-traverse-fuse` itself. -/
private def rules : List Rule :=
  standardRegistry.rules.filter (·.id == ruleId)

private def disabled : List String :=
  standardRegistry.rules.map (·.id) |>.filter (· != ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [DataType.number]

/-- The optional-traversal predicate on the concatenated row `seed ++ edge`
(both sides are one-number wide). -/
private def p : Pred := .eq (.col 0) (.col 1)

/-- Filter predicate used by the width-unknown near miss below. -/
private def edgePred : Pred := .gt (.col 0) (.lit 0)

/-- The original plan. -/
private def input : MultiRoot :=
  ⟨[.union true 0 1,
    .join (.left 1) p 1 3,
    .join (.left 1) p 1 2,
    .scan "a",
    .scan "b",
    .scan "e"],
   [0, 4, 0]⟩

/-- The fused plan actually selected by `Optimizer.optimize`: the union node is
replaced by `[join, union]` (indices shift by 2), the two dead joins become
`.values [] []` under `prune`, and the roots translate `[0,4,0] -> [0,5,0]`. -/
private def expected : MultiRoot :=
  ⟨[.join (.left 1) p 0 5,
    .union true 2 3,
    .values [] [],
    .values [] [],
    .scan "a",
    .scan "b",
    .scan "e"],
   [0, 5, 0]⟩

/-- Table data: `a` holds a NULL and a duplicate, `e` holds a NULL edge and a
duplicated edge, and `b` is a two-row seed. -/
private def data : DB := fun name =>
  if name == "a" then [[1], [.null], [4], [4]]
  else if name == "b" then [[5], [1]]
  else [[1], [4], [.null], [4]]

/-- Schemas of the original plan for roots `[0, 4, 0]`: the union is
`[number, number]`, and `scan "b"` is `[number]`. -/
private def inputSchemas : List Schema :=
  [[DataType.number, DataType.number], [DataType.number], [DataType.number, DataType.number]]

/-- Schemas of the fused plan for roots `[0, 5, 0]`: the fused left join is
`[number, number]` and its seed root `5` (`scan "b"`) is `[number]`. -/
private def outSchemas : List Schema :=
  [[DataType.number, DataType.number], [DataType.number], [DataType.number, DataType.number]]

/-- The fused traversal output, pinned independently: seeds from `a ++ b` are
`[[1],[.null],[4],[4],[5],[1]]`, and for each seed row the edge rows of `e`
matching `col 0 = col 1` are appended, with one NULL-padded row when none match:

`[1]` matches `[1]`; `[.null]` matches nothing; `[4]` matches both `[4]`;
`[5]` matches nothing; `[1]` matches `[1]`. -/
private def fusedRows : Table :=
  [[1, 1], [.null, .null], [4, 4], [4, 4], [4, 4], [4, 4], [5, .null], [1, 1]]

/-- All three roots in root order: fused root `0`, the `b` scan at root `5`, and the
repeated fused root `0`. -/
private def outRows : List Table := [fusedRows, [[5], [1]], fusedRows]

/-- The original plan's rows for roots `[0, 4, 0]` (the unfused union is the
concatenation of the two optional traversals; `setRows true` keeps duplicates). -/
private def inputRows : List Table := [fusedRows, [[5], [1]], fusedRows]

/-- Empty edge boundary: when `e` is empty every seed row is NULL-padded, for both the
fused (roots `[0,5,0]`) and the unfused (roots `[0,4,0]`) plan. Seeds are
`a ++ b = [[1],[.null],[4],[4],[5],[1]]`. -/
private def emptyEdgeRows : Table :=
  [[1, .null], [.null, .null], [4, .null], [4, .null], [5, .null], [1, .null]]

private def emptyEdgeOut : List Table := [emptyEdgeRows, [[5], [1]], emptyEdgeRows]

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
    (optionalTraverseFuseRule.apply g n).result db g = n.exec db (read (tables db g)) :=
  optionalTraverseFuseRule.sound db g n

/-- The same rewrite in the certified-pass shape used by the optimizer. -/
private def optionalPass : Pass := optionalTraverseFuseRule.toPass ruleId

theorem optionalTraverseFuse_preserves (db : DB) (m : MultiRoot) :
    (optionalPass.run m).eval db = m.eval db :=
  optionalPass.preserves db m

/-- All-database equivalence of the multi-root rebuild at any fixed node id: every root
read of the rebuilt graph equals the corresponding read of the original graph, so
repeated roots and shared scans are all preserved. -/
theorem rebuild_equivalent (db : DB) (g : Graph) (atId : Option Nat) (i : Nat) :
    let b := optionalTraverseFuseRule.rebuild atId g
    read (tables db b.graph) (b.translate i) = read (tables db g) i := by
  exact optionalTraverseFuseRule.correct db atId g i

/-- Multi-root rebuild for this exact expansion preserves all root results in order. -/
theorem rebuild_roots (db : DB) (m : MultiRoot) (atId : Option Nat) :
    (m.rebuild optionalTraverseFuseRule atId).eval db = m.eval db :=
  MultiRoot.rebuild_correct optionalTraverseFuseRule atId db m

/-- Plan-level, optimizer-level soundness for the exact rule: validation is preserved,
execution equals the original plan's evaluation on every database, and conforming
inputs stay typed. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (optionalTraverseFuseRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (db : DB) (m : MultiRoot), (optionalPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, preserves, optionalTraverseFuse_preserves, ?_⟩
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
  let costOK := if enabled then r.cost < b.cost else r.cost == b.cost
  return shape && costOK && r.plan.valid &&
    r.execute data == rows &&
    r.plan.validate (request strategy enabled).sources == some schemas &&
    r.plan.validate (request strategy enabled).sources ==
      input.validate (request strategy enabled).sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Second positive instance: the same optional step twice (`union true 0 1` over one seed)

The seed references collapse to `union true 2 2` after the fusion, which is also a
boundary exercise (the fused union duplicates the same node reference). -/

private def inputDup : MultiRoot :=
  ⟨[.union true 0 1,
    .join (.left 1) p 1 2,
    .join (.left 1) p 0 1,
    .scan "a",
    .scan "e"],
   [0]⟩

/-- The fused plan: node 0 refers to the union node `1` (ref `0`) and to `scan "e"`
(node `5`, ref `4`); the union node `1` refers twice to `scan "a"` (node `4`, ref `2`). -/
private def expectedDup : MultiRoot :=
  ⟨[.join (.left 1) p 0 4,
    .union true 2 2,
    .values [] [],
    .values [] [],
    .scan "a",
    .scan "e"],
   [0]⟩

/-- Traversal output over `a`: the single optional step is applied twice and
concatenated (`UNION ALL`). -/
private def resultDup : Table :=
  [[1, 1], [.null, .null], [4, 4], [4, 4], [4, 4], [4, 4],
   [1, 1], [.null, .null], [4, 4], [4, 4], [4, 4], [4, 4]]

private def requestPlan (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then disabled else ruleId :: disabled }

private def baselineRequestOf (plan : MultiRoot) (strategy : Strategy) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled := standardRegistry.rules.map (·.id) }

private def checkDup (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (requestPlan inputDup strategy enabled) | return false
  let some b := opt.optimize (baselineRequestOf inputDup strategy) | return false
  let plan := if enabled then expectedDup else inputDup
  let costOK := if enabled then r.cost < b.cost else r.cost == b.cost
  return r.plan == plan && costOK && r.plan.valid &&
    r.execute data == [resultDup] &&
    r.plan.validate sources == some [[DataType.number, DataType.number]]

#guard checkDup .exact true
#guard checkDup (.bounded 1) true
#guard checkDup .exact false

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Independent concrete regression on this exact rewrite: the step produces the fused
plan, its exact schema assignment, and the independently pinned rows for all roots. -/
theorem regression :
    MultiRoot.step optionalPass input = expected ∧
    (MultiRoot.step optionalPass input).validate sources = some outSchemas ∧
    (MultiRoot.step optionalPass input).eval data = outRows ∧
    MultiRoot.step optionalPass inputDup = expectedDup ∧
    (MultiRoot.step optionalPass inputDup).eval data = [resultDup] := by decide

/-- ### Valid near misses

These are valid plans that pass validation and must be left unchanged by the optimizer,
together with their pinned rows. -/

/-- `UNION ALL` replaced by `UNION DISTINCT`: `accepts` only matches `.union true`, so
this valid plan is not rewritten. -/
private def nmUnionFalse : MultiRoot :=
  ⟨[.union false 0 1,
    .join (.left 1) p 1 3,
    .join (.left 1) p 1 2,
    .scan "a",
    .scan "b",
    .scan "e"],
   [0, 4, 0]⟩

/-- Rows of the `UNION DISTINCT` near miss: the traversal output is
`[[1,1], [.null,.null], [4,4], [5,.null]]` (first occurrences only, so `[1,1]` appears
once, `[4,4]` once, and `[5,.null]` once). -/
private def nmUnionFalseRows : List Table :=
  let out : Table := [[1, 1], [.null, .null], [4, 4], [5, .null]]
  [out, [[5], [1]], out]

/-- The two optional traversals use different edge relations (`e` vs `e2`), so the
edge references after `prior` differ and the fusion is rejected. -/
private def nmSplitEdges : MultiRoot :=
  ⟨[.union true 0 1,
    .join (.left 1) p 1 3,
    .join (.left 1) p 1 3,
    .scan "a",
    .scan "b",
    .scan "e",
    .scan "e2"],
   [0, 4, 0]⟩

/-- The two optional traversals use different predicates (`p` vs `p2`), so the fusion
is rejected. -/
private def nmPredicateMismatch : MultiRoot :=
  ⟨[.union true 0 1,
    .join (.left 1) p 1 3,
    .join (.left 1) (.and p (.gt (.col 0) (.lit 0))) 1 2,
    .scan "a",
    .scan "b",
    .scan "e"],
   [0, 4, 0]⟩

/-- A single optional traversal over a `.filter edgePred e` edge input whose left seed has
no derivable width (`scan "a"` has `rowWidthProperty = none`), so the inner-filter
fusion is rejected. -/
private def nmNoLeftWidth : MultiRoot :=
  ⟨[.join (.left 1) p 0 1,
    .scan "a",
    .filter edgePred 0,
    .scan "e"],
   [0, 1]⟩

/-- Rows of the width-unknown near miss: the filter `edgePred = col 0 > 0` keeps edges
`[1],[4],[4]`, and the left join pads `[.null]` (and every other unmatched seed). -/
private def nmNoLeftWidthRows : List Table :=
  [[[1, 1], [.null, .null], [4, 4], [4, 4], [4, 4], [4, 4]],
   [[1], [.null], [4], [4]]]

private def request' (m : MultiRoot) : OptimizationRequest :=
  { plan := m, sources, strategy := .exact, disabled }

private def checkUnchanged (m : MultiRoot) (out : List Table)
    (expectedSchemas : Option (List Schema)) : Bool := Id.run do
  let some r := opt.optimize (request' m) | return false
  let some b := opt.optimize { plan := m, sources, strategy := .exact,
    disabled := standardRegistry.rules.map (·.id) } | return false
  return r.plan == m && r.plan.valid && r.cost == b.cost && r.execute data == out &&
    r.plan.validate sources == expectedSchemas && m.validate sources == expectedSchemas

/-- Empty edge table boundary: the fused plan still pads every unmatched seed row. -/
private def emptyEdge : DB := fun name =>
  if name == "e" then []
  else if name == "a" then [[1], [.null], [4], [4]]
  else [[5], [1]]

private def checkEmptyEdge (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  return r.plan == plan && r.execute emptyEdge == emptyEdgeOut

#guard checkUnchanged nmUnionFalse nmUnionFalseRows (some inputSchemas)
#guard checkUnchanged nmSplitEdges outRows (some inputSchemas)
#guard checkUnchanged nmPredicateMismatch outRows (some inputSchemas)
#guard checkUnchanged nmNoLeftWidth nmNoLeftWidthRows
  (some [[DataType.number, DataType.number], [DataType.number]])

#guard checkEmptyEdge .exact true
#guard checkEmptyEdge .exact false

/-! ## Second certified branch: optional traversal over a filtered edge input

`.join (.left 1) p seed (.filter q e)` fuses into
`.join (.left 1) (.and p (predShiftCols wl q)) seed e` when the left seed has a
derivable width `wl`. The filter node becomes dead and is pruned; the rewrite is
certified, but in this shape the fused plan is not cheaper under the legacy work
pricing, so the optimizer keeps the unfused winner. We pin the offer directly
instead of claiming selection. -/

/-- The filtered-edge optional traversal: `seed = project [col 0] (scan "a")` has
width `wl = 1`, and `filter edgePred` reads `edgePred` on the scanned edge table. -/
private def filterInput : MultiRoot :=
  ⟨[.join (.left 1) p 0 2,
    .project [.col 0] 0,
    .scan "a",
    .filter edgePred 0,
    .scan "e"],
   [0, 1]⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The filtered-edge branch is offered: the rebuilt plan differs from the input. -/
private theorem filterBranch_offered :
    MultiRoot.rebuild optionalTraverseFuseRule none filterInput ≠ filterInput := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Without a derivable left width the same shape is not rewritten (`nmNoLeftWidth`). -/
private theorem filterBranch_noWidth_not_offered :
    MultiRoot.rebuild optionalTraverseFuseRule none nmNoLeftWidth = nmNoLeftWidth := by decide

/-- The registered rule appears exactly once in the production registry. -/
#guard (standardRegistry.rules.filter (·.id == ruleId)).length = 1

def evidence : Evidence :=
  ⟨"graph.optional-traverse-fuse", ``optionalTraverseFuseRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "UNION ALL seed fusion of two optional one-step left traversals over a shared edge scan \
(a union node plus two `.join (.left w) p a e` branches): NULL/duplicate/empty rows, repeated \
roots, exact/bounded-1/hep-1/disabled optimizer routes, and four valid near misses left \
unchanged. Scope limits: only the three certified branches of the Expansion (union-true seed \
fusion, inner-filter fusion guarded by rowWidthProperty, inner+anti padded fusion guarded by \
cardProperty upper ≤ 1) are implemented; the optimizer selection was machine-checked against \
the fully-disabled baseline only."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphOptionalTraverseFuse
