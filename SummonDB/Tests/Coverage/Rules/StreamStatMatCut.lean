import SummonDB.Rules.Schedule
import SummonDB.Stream.Maintenance
import SummonDB.Rules.Stream.Registry

/-!
# `stream.stat-mat-cut` — Statistics-driven materialization cut placement

The handoff topic `stream.stat-mat-cut` describes comparing Flink write amplification
(`writeRate * (1 + updateRatio) * avgFanout`) against Postgres residual read cost
(`readQps * rows`) to place a materialization boundary (`fullMaterialize`,
`preAggAndResidual`, `keepInPg`), "proved sound via `splitCut_sound`".

-- GAP: No such feature exists in production. There is no `splitCut_sound`, no
-- GAP: `writeRate`/`updateRatio`/`avgFanout`/`readQps` statistic, no
-- GAP: `fullMaterialize`/`preAggAndResidual`/`keepInPg` boundary type, and no
-- GAP: `stream.stat-mat-cut` rule id in `DAG.standardRegistry.rules`. Consequently no
-- GAP: production Evidence can be attached for this topic.

The closest REAL production primitive for "place a materialization boundary from
consumer / update statistics" is `SummonDB.Stream.Serving.Materialized.choose`, which
decides whether to materialize a shared inner join using the observed consumer
multiplicity and the update rate, and `SummonDB.Stream.Serving.Materialized.serve`,
which reads a materialized result (exactly, or with a residual filter) while proving
the returned rows equal `joinRows .inner p l r`.

This file therefore tests that real primitive: the statistics threshold, the volatile
lookup cut, the shared-consumer boundary, the duplicate/NULL row content and
schema-independence of the materialized relation. `serve` is the executable consumer
of the cut decision, and `check` exercises the actual `Optimizer.optimize` path with
the standard registry.
-/

namespace SummonDB.Tests.Coverage.StreamStatMatCut

open DAG SummonDB.Stream.Serving

/-! ## The materialization cut decision -/

private def eqKey : Pred := .eq (.col 0) (.col 1)

/-- Repeated roots so the two consumers of the left scan are distinct consumers of one
materialized boundary; the boundary itself is chosen by statistics only. -/
private def input (g : Graph) : MultiRoot := ⟨g, [0, 0]⟩

/-- `joinRows` of two one-column tables with a sharing key: NULL keys never match, and
duplicate left rows repeat their matches. -/
private def left : Table := [[1], [1], [4], [.null], [5]]
private def right : Table := [[1], [4], [4], [.null]]

private def materialized : Option Materialized :=
  Materialized.choose eqKey left right 2 0 false []

private def materializedNoConsumers : Option Materialized :=
  Materialized.choose eqKey left right 1 0 false []

/-- `consumers = 1` never justifies sharing: `consumers > 1` is the guard. -/
private def materializedManyUpdates : Option Materialized :=
  Materialized.choose eqKey left right 2 100 false []

/-- Volatile lookup with no upsert keys forces materialization regardless of the
consumer arithmetic (the second disjunct of `choose`). -/
private def materializedVolatile : Option Materialized :=
  Materialized.choose eqKey left right 1 1000 true []

/-- A volatile lookup with upsert keys is NOT forced: the arithmetic still applies. -/
private def materializedVolatileKeyed : Option Materialized :=
  Materialized.choose eqKey left right 1 1000 true [.col 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cut_decision :
    -- shared consumers, cheap updates: `2*5*4 = 40 > (5+4)*0 + 20` -> materialize
    materialized.isSome = true ∧
    -- the shared materialization keeps the exact join relation
    (materialized.map Materialized.rows).isSome = true ∧
    -- a single consumer is never shared
    materializedNoConsumers = none ∧
    -- prohibitive update rate defeats the shared boundary
    materializedManyUpdates = none ∧
    -- unkeyed volatile lookup forces the boundary even from one consumer
    materializedVolatile.isSome = true ∧
    -- keyed volatile lookup falls back to the arithmetic: `4 > 9004 + 20` is false
    materializedVolatileKeyed = none := by decide

/-- The materialized relation is the very same inner join over the same two tables,
for every database (the inputs are literal tables here, so the relation is closed). -/
theorem cut_relation :
    materialized.map Materialized.rows = some (joinRows .inner eqKey left right) := by decide

/-! ## `serve` is the executable consumer of the cut -/

/-- Exact hit for the boundary's own predicate. -/
private def servedExact : Option Table :=
  (materialized.bind fun m => (m.serve eqKey left right).map Subtype.val)

/-- Residual read: the extra conjunct is applied to the materialized rows instead of
re-reading the inputs. -/
private def servedResidual : Option Table :=
  (materialized.bind fun m =>
    (m.serve (.and eqKey (.gt (.col 0) (.lit 1))) left right).map Subtype.val)

/-- Negative control: a different left table cannot be served from the boundary. -/
private def servedWrongInputs : Option Table :=
  (materialized.bind fun m => (m.serve eqKey [[1]] right).map Subtype.val)

/-- Negative control: a non-`and` residual predicate is refused. -/
private def servedBadResidual : Option Table :=
  (materialized.bind fun m =>
    (m.serve (.or eqKey (.gt (.col 0) (.lit 1))) left right).map Subtype.val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem serve_contract :
    -- exact read of the materialized boundary, preserving duplicates and NULL rows
    servedExact = some [[1,1],[1,1],[4,4],[4,4]] ∧
    -- residual read narrows the materialized rows, still in order with duplicates
    servedResidual = some [[4,4],[4,4]] ∧
    -- different inputs are not served by the boundary
    servedWrongInputs = none ∧
    -- unsupported residual shape is refused, never silently mis-evaluated
    servedBadResidual = none ∧
    -- `joinRows` itself agrees with the served exact rows (NULL key never matches)
    joinRows .inner eqKey left right = [[1,1],[1,1],[4,4],[4,4]] := by decide

/-- Executable independent regression: the served residual equals the filtered join
computed from scratch, so the cut cannot change the answer. -/
theorem residual_matches_filter :
    servedResidual = some (joinRows .inner eqKey left right |>.filter (test (.gt (.col 0) (.lit 1)))) := by
  decide

/-! ## Real `Optimizer.optimize` path: the cut does not change results -/

/-- Two roots over a shared scan, so the materialization boundary is priced by the
actual optimizer objective against its baseline. -/
private def sharedPlan : MultiRoot :=
  ⟨[.join .inner eqKey 0 1, .scan "left", .scan "right"], [0, 0]⟩

private def sharedDB : DB := fun name =>
  if name == "left" then left else if name == "right" then right else []

private def opt : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def sharedRequest (enabled : Bool) : OptimizationRequest :=
  { plan := sharedPlan, sources := fun _ => some [.number], strategy := .exact,
    disabled := if enabled then [] else DAG.standardRegistry.rules.map (·.id) }

/-- The standard registry must not contain a `stream.stat-mat-cut` rule id: the topic
is a documented gap, not a registered rewrite. -/
theorem not_registered :
    !(DAG.standardRegistry.rules.map (·.id)).contains "stream.stat-mat-cut" := by decide

/-- Every registered stream rule preserves the exact result, so whatever boundary the
optimizer picks, execution still matches `MultiRoot.eval`. -/
theorem stream_family_sound
    (strategy : Strategy) (enabled : Bool)
    (r : OptimizationResult opt (sharedRequest enabled)) :
    r.execute sharedDB = sharedPlan.eval sharedDB ∧
    r.plan.validate (sharedRequest enabled).sources =
      sharedPlan.validate (sharedRequest enabled).sources := by
  refine ⟨r.execute_correct sharedDB (Execution.default), ?_⟩
  exact r.typed

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize { sharedRequest enabled with strategy := strategy } | return false
  let rows := sharedPlan.eval sharedDB
  return r.execute sharedDB == rows && r.execute sharedDB == [rows.headD [], rows.headD []] &&
    r.plan.validate (sharedRequest enabled).sources ==
      sharedPlan.validate (sharedRequest enabled).sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The materialization cut is chosen from statistics, not from the registry: with all
rules disabled the boundary decision `Materialized.choose` is unchanged. -/
#guard (Materialized.choose eqKey left right 2 0 false []).isSome == true
#guard (Materialized.choose eqKey left right 1 0 false []).isSome == false

#guard (servedExact.getD []) == sharedPlan.eval sharedDB |>.headD []

#guard not_registered

end SummonDB.Tests.Coverage.StreamStatMatCut
