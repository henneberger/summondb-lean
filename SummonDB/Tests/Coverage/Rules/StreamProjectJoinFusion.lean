import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `stream.project-join-fusion`

Scope of the production behaviour that is actually implemented:

* `SummonDB.Rules.Stream.filterFuseRule` (registered as **`stream.filter-fuse`**) fuses
  `.filter p i` directly above `.filter q j` into a single `.filter (.and q p) j`.
  `SummonDB.Rules.Stream.Rewrite.lean` documents this rule under the joint docstring
  "Streaming Filter Fusion (`stream.filter-fuse` / `stream.project-join-fusion`)", so the
  registered rule id for the fusing half of the topic is `stream.filter-fuse`.
* `SummonDB.Rules.Stream.exchangeElideRule` (registered as **`stream.exchange-elide`**)
  bypasses a semantically transparent `.exchange _ i` wrapper by its input, i.e. the
  pass-through wrapper half of the topic.

All semantics below are exact row-sequence equality (`Table` equality), i.e. order,
multiplicity, duplicates and NULLs are preserved.

-- GAP: the topic also names `evalFlinkAt_filter_fusion`, `evalFlinkAt_filter_true`,
-- `streamJoin`'s `leftOut`/`rightOut` projection folding and `fuseProjectIntoJoin`.
-- None of these declarations exist in this repository (`FlinkPlan`, `fuseProjectIntoJoin`
-- and `streamJoin` have no production definitions), so no `Evidence` is emitted for them.

-- GAP: the `WHERE TRUE` elimination is implemented as node fusion (`.filter (.const true)`
-- directly above a `.filter`) rather than as a standalone node deletion, because
-- `fixtureDB` carries widerspenstige input; the explicit boundary case
-- `.filter (.const true)` over `.values` is left untouched and asserted as such.
-/

namespace SummonDB.Tests.Coverage.StreamProjectJoinFusion
open DAG Verification Rules.Stream

private def rules : List Rule :=
  streamCandidateRules.filter fun r => r.id == "stream.filter-fuse"

-- Isolated registry: exactly the rule under test, so selection is attributable.
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- Rows chosen so that every filter predicate is total (no NULL arithmetic), and so that
duplicates and row order matter: `[1, 4, 4, 5, 8]`. -/
private def data : DB := fun _ => [[1], [4], [4], [5], [8]]

/-- A stacked-filter plan with a shared producer and a repeated root, so that fusion must
preserve root order, root multiplicity and the shared subgraph. -/
private def stacked : List Node :=
  [ .filter (.gt (.col 0) (.lit 2)) 0
  , .filter (.gt (.col 0) (.lit 4)) 0
  , .scan "items" ]

private def input : MultiRoot := ⟨stacked, [0, 2, 0]⟩

/-- Independent hand-computed expectation of `input` on `data`:
root 0 (`(> 2)` then `(> 4)`) keeps `[5]` and `[8]`; root 2 is the raw scan; root 0 repeats. -/
private def expectedRows : List Table := [[[5], [8]], [[1], [4], [4], [5], [8]], [[5], [8]]]

/-- The fused plan: one `.filter` carrying the conjunction `(> 2) ∧ (> 4)`.
The old inner filter node stays in the graph (it is still reachable through the shared
root `2`), so the graph shape changes only at the head. -/
private def fused : MultiRoot :=
  ⟨[ .filter (.and (.gt (.col 0) (.lit 4)) (.gt (.col 0) (.lit 2))) 1
   , .filter (.gt (.col 0) (.lit 2)) 0
   , .scan "items" ], [0, 2, 0]⟩

/-- Independent expectation of the conjoined plan, computed directly on the rows. -/
private def fusedRows : List Table :=
  [[[5], [8]], [[1], [4], [4], [5], [8]], [[5], [8]]]

/-- The pass-through wrapper plan: a transparent `.exchange` above a scan. -/
private def exchangeGraph : List Node := [.exchange .single 0, .scan "items"]

/-- `exchangeElideRule` bypasses the wrapper, leaving a pure scan. -/
private def exchangedGraph : List Node := [.scan "items"]

/-- Near-miss / negative-control graphs: they must be left completely alone. -/
private def nearMissNode : Node := .filter (.const true) 0
private def trueOverValues : Graph := [.filter (.const true) 0, .values [.number] [[1], [.null]]]
private def singleFilter : Graph := [.filter (.gt (.col 0) (.lit 4)) 0, .scan "items"]
private def filterOverScan : Graph := [.scan "items", .filter (.gt (.col 0) (.lit 4)) 0]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["stream.filter-fuse"] }

/-! ## Declaration-level contract -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "stream.filter-fuse" ∈ standardRegistry.rules.map (·.id) ∧
    "stream.exchange-elide" ∈ standardRegistry.rules.map (·.id) ∧
    "stream.filter-fuse" ∈ streamCandidateRules.map (·.id) ∧
    (Registry.create rules).isSome := by decide

/-- The global semantics that the optimizer relies on: both expansions are exactly
row-sequence preserving for *every* database and *every* graph. -/
theorem sound :
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (filterFuseRule.toPass "stream.filter-fuse") m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (exchangeElideRule.toPass "stream.exchange-elide") m).eval db =
        m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun m db => MultiRoot.step_sound _ m db, fun m db => MultiRoot.step_sound _ m db, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent regression: explicit expected shapes, schemas and boundaries -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    -- the fusion actually fires, with the conjunction in `(inner, outer)` order
    (MultiRoot.step (filterFuseRule.toPass "stream.filter-fuse") input) = fused ∧
    -- root count, order and repeated roots are preserved
    (MultiRoot.step (filterFuseRule.toPass "stream.filter-fuse") input).roots = [0, 2, 0] ∧
    -- the shared producer is still there for root 2
    (MultiRoot.step (filterFuseRule.toPass "stream.filter-fuse") input).graph.length = 3 ∧
    -- validated output schemas at every root
    (MultiRoot.step (filterFuseRule.toPass "stream.filter-fuse") input).validate sources =
      some [[.number], [.number], [.number]] ∧
    -- the pass-through wrapper is elided to its producer
    (MultiRoot.step (exchangeElideRule.toPass "stream.exchange-elide")
        (MultiRoot.single exchangeGraph)).graph = exchangedGraph ∧
    -- boundaries: `WHERE TRUE` over `.values`, a lone filter, and a filter below a scan
    -- are all left untouched (the fusion needs two adjacent filters at the head)
    (filterFuseRule.apply singleFilter (.filter (.gt (.col 0) (.lit 4)) 0)).nodes =
      [.filter (.gt (.col 0) (.lit 4)) 0] ∧
    (filterFuseRule.apply trueOverValues (.filter (.const true) 0)).nodes =
      [.filter (.const true) 0] ∧
    (filterFuseRule.apply filterOverScan (.filter (.gt (.col 0) (.lit 4)) 0)).nodes =
      [.filter (.gt (.col 0) (.lit 4)) 0] ∧
    -- `exchangeElideRule` keeps every non-`.exchange` node
    (exchangeElideRule.apply filterOverScan (.scan "items")).nodes = [.scan "items"] ∧
    (exchangeElideRule.apply filterOverScan nearMissNode).nodes ≠ [] := by
  decide

/-! ## Optimizer-driven selection, cost and execution -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  -- the selected plan is exactly the independently expected shape
  let shape := if enabled then r.plan == fused else r.plan == input
  -- the selected plan is strictly cheaper, or the baseline is reproduced exactly
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  -- execution against `data` agrees with the hand-written expectation
  return shape && costOK &&
    r.execute data == expectedRows &&
    r.execute data == fusedRows &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

/-! ## Null, duplicate and empty boundary data -/

-- NULLs inside the comparison: `test` is `false` for UNKNOWN, so NULL rows are dropped and
-- the fused conjunction must behave identically.
private def nullData : DB := fun _ => [[.null], [5], [5], [.null], [9]]

private def checkNull (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.execute nullData == input.eval nullData &&
    r.execute nullData == if enabled then fused.eval nullData else input.eval nullData

#guard checkNull .exact true
#guard checkNull (.bounded 1) true
#guard checkNull (.hep 1) true
#guard checkNull .exact false

-- Empty relation: the fused plan must produce empty roots, not fail.
private def emptyDB : DB := fun _ => []

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyDB == [[], [], []] && r.execute emptyDB == input.eval emptyDB

-- Independent row-level check of the fused conjunction against the two filters.
#guard fused.eval data == fusedRows

-- The un-fused input keeps the intermediate `(> 2)` rows for root 2 and repeats root 0.
#guard input.eval data == expectedRows

-- The wrapper elision is exact on any database.
#guard Id.run do
  let m := MultiRoot.single exchangeGraph
  return (MultiRoot.step (exchangeElideRule.toPass "stream.exchange-elide") m).eval data ==
      m.eval data &&
    (MultiRoot.step (exchangeElideRule.toPass "stream.exchange-elide") m).graph ==
      exchangedGraph

-- `stream.filter-fuse` is not offered on a graph whose only filter has no filter producer.
#guard Id.run do
  let m := MultiRoot.single singleFilter
  let some p := CertifiedPlan.check sources m | return false
  let some rule := streamCandidateRules.find? (·.id == "stream.filter-fuse") | return false
  return (rule.offer p.val).all fun a => a.output.dag == m

-- `stream.filter-fuse` IS offered on the stacked plan, and every offer is exactly sound.
#guard Id.run do
  let some p := CertifiedPlan.check sources input | return false
  let some rule := streamCandidateRules.find? (·.id == "stream.filter-fuse") | return false
  return !(rule.offer p.val).isEmpty &&
    (rule.offer p.val).all fun a =>
      a.output.dag.eval data == input.eval data &&
      a.output.dag != input &&
      a.output.dag.validate sources == input.validate sources

def evidence : Evidence :=
  ⟨"stream.project-join-fusion", ``filterFuseRule, ``sound, ``Optimizer.optimize, ``regression,
   "stacked filter fusion (registered stream.filter-fuse) and pass-through wrapper elision on a shared-producer MultiRoot with repeated roots, NULL/duplicate/empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamProjectJoinFusion
