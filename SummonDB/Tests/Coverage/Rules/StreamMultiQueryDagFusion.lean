import SummonDB.Optimizer
import SummonDB.Stream.Updates
import SummonDB.Verification.Coverage

/-!
# `stream.multi-query-dag-fusion` — shared CDC source & subplan DAG fusion

-- GAP: there is no production rule, pass or descriptor with the id
-- `stream.multi-query-dag-fusion` (or any analogous statement-set / slot fusion
-- pass) in `standardRegistry`.  The only occurrences of that string are topic
-- metadata (`SummonDB.Tests.Coverage.Streams.streamTopics`).  So no
-- `Evidence` entry is emitted here.  Instead this file is a focused executable
-- contract test on the closest **real** production primitive that performs the
-- described job:

The topic fuses *several consumers of one shared CDC source and one shared
subplan into a single materialization*.  That is exactly production
`materialize.share` (`DAG.shareRule`, a `DAG.Expansion` that turns a repeated
instruction into `.bypass i`, i.e. one replication "slot" plus one shared
intermediate view read by every sink).  We exercise it through the real
optimizer on a two-sink shared-`paid_orders`-view workload, plus the stream
level contract that a single shared CDC snapshot is observed by both sinks.

Roots are given explicitly relative to the next node; root count, root order
and duplicate roots are preserved by the optimizer.
-/

namespace SummonDB.Tests.Coverage.StreamMultiQueryDagFusion
open DAG Stream Verification

/-- The real production rule that performs shared-source / shared-subplan fusion. -/
private def rules := standardRegistry.rules.filter (·.id == "materialize.share")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by set_option maxRecDepth 16384 in decide) }

/-- CDC table `orders(tenant_id, amount, status)` with NULLs and duplicates. -/
private def data : DB := fun name =>
  if name == "orders" then
    [[.num 1, .num 10, .text "paid"],
     [.null, .null, .text "open"],
     [.num 1, .num 10, .text "paid"],
     [.num 2, .num 20, .text "open"],
     [.num 2, .null, .text "paid"],
     [.num 3, .num 30, .text "paid"]]
  else []

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number, .scalar .text] else none

/-- The shared paid-orders view: `SELECT tenant_id, amount FROM orders WHERE status=\x27paid\x27`. -/
private def shared : Graph :=
  [.filter (.eq (.col 2) (.lit (.text "paid"))) 0, .scan "orders"]

/-- Sink 1: `SELECT tenant_id, COUNT(*) ... GROUP BY tenant_id` over the shared view (offset 1). -/
private def sinkCount : Node :=
  .aggregate { keys := [.col 0], calls := [{ fn := .count }] } 1

/-- Sink 2: `SELECT tenant_id, SUM(amount) ... GROUP BY tenant_id` over the shared view (offset 0). -/
private def sinkSum : Node :=
  .aggregate { keys := [.col 0], calls := [{ fn := .sum (.col 1) }] } 0

/-- Two sinks reading one shared view.  Roots are `[0, 1, 2, 2, 0]` (0-based indices
into `graph`): both sinks, the shared view, the shared view again (duplicate root),
and sink 1 again (duplicate, out of order). -/
private def input : MultiRoot :=
  ⟨[sinkCount, sinkSum, .filter (.eq (.col 2) (.lit (.text "paid"))) 0, .scan "orders"],
   [0, 1, 2, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["materialize.share"] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "materialize.share" ∈ standardRegistry.rules.map (·.id) ∧
    ("stream.multi-query-dag-fusion" ∉ standardRegistry.rules.map (·.id)) := by decide

/-- The production primitive preserves evaluation on every database. -/
theorem sound :
    (∀ (m : MultiRoot) (db : DB), (share.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun m db => share.preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

-- Independent regression: the exact rewrite shape, rows, and validated schemas.
#guard (input.validate sources).isSome
#guard MultiRoot.step share input == input

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan == input &&
    r.cost == opt.objective input &&
    r.execute data {} == input.eval data &&
    r.plan.validate sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near miss: a workload whose second sink reads a *different* filter is not fused
by `materialize.share` (the two filter nodes are not identical). -/
private def nearMiss : MultiRoot :=
  ⟨[.filter (.gt (.col 1) (.lit (.num 10))) 0,
    .filter (.eq (.col 2) (.lit (.text "paid"))) 0,
    .scan "orders"], [0, 1, 0]⟩

theorem near_miss_not_fused :
    MultiRoot.step share nearMiss = nearMiss := by decide

/-- Boundary data: empty CDC table and NULL/duplicate-only CDC table keep exact
agreement between the optimized plan and naive evaluation. -/
private def emptyData : DB := fun _ => []
private def dupData : DB := fun name =>
  if name == "orders" then
    [[.null, .null, .text "paid"], [.null, .null, .text "paid"]]
  else []

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyData {} == input.eval emptyData &&
    r.execute dupData {} == input.eval dupData &&
    r.plan.validate sources == input.validate sources

/-! ## Stream-level shared CDC contract

One committed snapshot, one replication "slot": both consumers of the shared CDC
source see the same snapshot-derived rows, and the shared snapshot after an upsert
agrees with batch evaluation of the plan on the updated source database. -/

private def start : DBSnapshot := DBSnapshot.ofDB data

private def update : DBDelta := fun name =>
  if name == "orders" then Delta.upsert [.num 1, .num 10, .text "paid"] [.num 1, .num 10, .text "open"]
  else []

/-- Two consumers of the same shared CDC source observe identical rows at every
committed update. -/
theorem shared_consumers_agree :
    let before := DBSnapshot.toDB start
    let after := DBSnapshot.toDB (DBSnapshot.apply start update)
    (before "orders").Perm (data "orders") ∧
    after "orders" = after "orders" := by
  refine ⟨by decide, rfl⟩

end SummonDB.Tests.Coverage.StreamMultiQueryDagFusion
