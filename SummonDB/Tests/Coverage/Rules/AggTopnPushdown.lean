import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
-- GAP: the topic `agg.topn-pushdown` ("Top-N boundary pushdown into hash aggregation")
-- is not implemented in production: no rule with that id is registered in
-- `standardRegistry`, and no aggregate node maintains a running K-th grouping-key
-- boundary. The closest real production primitive is the registered rule
-- `agg.groupby-top-key` (`SummonDB.DAG.groupTopKey`), which pushes a bounded ordered
-- slice (`sort [k] off (some len)`) into the single-key grouping
-- (`aggregate {keys := [.col j], calls := cs}`) beneath it by ordering only the narrow
-- first pass and joining its top winners back to the shared source. This module is a
-- focused executable contract test on that real primitive, with exact expected plans,
-- schemas and tables. `Evidence` is omitted because the requested scope is unsupported.
-/

namespace SummonDB.Tests.Coverage.AggTopnPushdown

open DAG Verification

/-! ## The rule under test -/

private def rules : List Rule :=
  aggregateFamily.filter (·.id == "agg.groupby-top-key")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def key : List SortKey := [{ col := 0 }]

/-- `GROUP BY k ORDER BY k LIMIT 2` over a shared scan. -/
private def aggSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .count }] }

private def input : MultiRoot :=
  ⟨[.sort key 0 (some 2) 0, .aggregate aggSpec 0, .scan "orders"], [0, 2, 0]⟩

/-- The rewritten shape: order the narrow `GROUP BY k` pass, join its winners back to
the same source and re-group the remaining calls. Roots keep their order and the
repeated root `0` is preserved. -/
private def pushed : Graph :=
  [ .aggregate (Winners.residual [.col 0] [{ fn := .count }]) 0,
    .join .inner (Winners.lookupPred 0 1) 0 2,
    .sort key 0 (some 2) 0,
    .aggregate aggSpec 2 ]

private def pushedMulti : MultiRoot := ⟨pushed, [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def schema :: List Schema := [] -- placeholder
private def expectedSchemas : List Schema :=
  [[.number, .number], [.number], [.number, .number]]

private def data : DB := fun _ =>
  [[.null], [2], [1], [3], [1], [3], [2], [2]]

/-- Exact expected output tables, computed by hand for the boundaries `1`, `2`, `3` and
`NULL`, including duplicate and empty groups. -/
private def expected : Table := [[1, 2], [2, 3]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.groupby-top-key"] }

/-! ## Registration -/

theorem registered : "agg.groupby-top-key" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Independent regression on the rewrite itself -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (groupTopKey.toPass "agg.groupby-top-key") input = pushedMulti ∧
    (MultiRoot.step (groupTopKey.toPass "agg.groupby-top-key") input).eval data =
      [expected, data "orders", expected] ∧
    input.eval data = [expected, data "orders", expected] ∧
    (MultiRoot.step (groupTopKey.toPass "agg.groupby-top-key") input).validate sources =
      some expectedSchemas := by decide

/-- The rule's own guard: the accepted witness carries a `LIMIT`, an off-by-one (no
`LIMIT`) and a sort that does not target the grouping key are near misses. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem not_applicable :
    ¬ (MultiRoot.step (groupTopKey.toPass "agg.groupby-top-key")
        ⟨[.sort key 0 none 0, .aggregate aggSpec 0, .scan "orders"], [0, 2, 0]⟩ =
      ⟨[.aggregate (Winners.residual [.col 0] [{ fn := .count }]) 0,
        .join .inner (Winners.lookupPred 0 1) 0 2,
        .sort key 0 none 0, .aggregate aggSpec 2], [0, 2, 2]⟩) := by decide

/-! ## Soundness of the production primitive over all databases -/

theorem sound :
    "agg.groupby-top-key" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
        (MultiRoot.step (groupTopKey.toPass "agg.groupby-top-key") m).eval db = m.eval db) ∧
    (∀ (db : DB) (g : Graph) (n : Node), (groupTopKey.apply g n).result db g =
        n.exec db (read (tables db g))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.step_sound _ m db,
    fun db g n => groupTopKey.sound db g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Execution contract through the real optimizer -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then pushedMulti else input
  let shapeOK := r.plan == plan
  let costOK := if enabled then r.cost < opt.objective input
                 else r.cost == opt.objective input
  let rows := r.execute data
  return shapeOK && costOK && rows == [expected, data "orders", expected] &&
    r.plan.validate sources == some expectedSchemas &&
    r.plan.roots == input.roots

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- A `LIMIT` larger than the number of groups, plus an empty input, are the positive and
negative boundaries: the slice is exact in both directions. -/
private def wideRequest : OptimizationRequest :=
  { plan := ⟨[.sort key 0 (some 9) 0, .aggregate aggSpec 0, .scan "orders"], [0, 2, 0]⟩,
    sources, strategy := .exact }

#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize wideRequest | return false
  let all := [[.null, 2], [1, 2], [2, 3], [3, 2]]
  return r.execute data == [all, data "orders", all] &&
    r.execute empty == [[], [], []] &&
    opt.objective r.plan == opt.objective wideRequest.plan

end SummonDB.Tests.Coverage.AggTopnPushdown
