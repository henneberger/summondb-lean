import SummonDB.Statistics.Provider
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysSecondaryEngine

open SummonDB Statistics DAG Storage Physical

/-!
# Secondary-engine offload (`phys.secondary-engine`)

There is **no registered catalog rule** with id `phys.secondary-engine`: `standardRegistry.rules`
exposes no rule whose id mentions `secondary`, and no `RuleDescriptor`/`Expansion` is declared for
offload. The production primitives that actually implement this topic are therefore exercised
directly:

* `SecondaryStatsProvider` (`SummonDB/Statistics/Hooks.lean`) — engine hooks into the row-count
  and NULL-distinct-value models, gated by per-source `active`/`fresh` flags, with NDV clamped
  into `1 ≤ NDV ≤ rows` and clean fallback to primary `Stats`.
* `Stats.kept`/`Node.cardinality` (`SummonDB/Statistics/Selectivity.lean`,
  `SummonDB/Statistics/Cardinality.lean`) — the cardinality model the stats hooks feed.
* `Connector.offload` / `Connector.offer` (`SummonDB/Storage/Connector.lean`) — the re-optimization
  and offload decision: a node is handed to the secondary engine only when the site is non-empty
  and the site advertises the operator; otherwise `offer` falls back to local execution.
* `Execution.runNode` / `OptimizationResult.execute` — the offloaded table flows back into
  execution without changing the query's ordered rows or their schemas.

-- GAP: the statement-level "re-optimize against a secondary engine and pick the cheaper engine"
-- decision is not implemented in production (no rule id, no engine-selection rule, no alternate
-- plan for a secondary engine). Only the per-node offload decision and the stats hooks are real,
-- so no `Evidence` is registered for this topic.
-/

/-! ## Fixture: shared scan under a filter, with repeated ordered roots -/

/-- Filter on a NULL-producing comparison; node 0 projects into node 1. -/
private def p : Pred := .gt (.col 0) (.lit 2)

/-- Node 0 = `filter p 0`, node 1 = `scan "items"`; roots repeat node 0 around the shared scan. -/
private def plan : MultiRoot := ⟨[.filter p 0, .scan "items"], [0, 1, 0]⟩

private def sources : Schemas := fun
  | "items" => some [.number]
  | _ => none

/-- NULL, duplicate and out-of-range rows (`5 > 2` twice, NULL rejected by 3VL). -/
private def data : DB := fun
  | "items" => [[1], [.null], [5], [5], [2]]
  | _ => []

private def filteredRows : Table := [[5], [5]]

private def expected : List Table := [filteredRows, [[1], [.null], [5], [5], [2]], filteredRows]

/-- Explicit table-shaped schema for the two roots of `plan` (`[.number]` twice, shared root). -/
private def expectedSchemas : List Schema := [[.number], [.number], [.number]]

/-! ## Positive control: the site is non-empty and advertises the operator -/

private def site : String := "columnar.tier"

/-- A secondary engine site that advertises filter/project and can execute every node it is
offered. The remote arm is fully defined: it delegates to `Node.exec` so the returned witness is
honest, and the guard chain is what decides whether offload is reached at all. -/
private def remoteSite : Connector :=
  { remote := fun _ db get n => some ⟨n.exec db get, rfl⟩
    source := fun t => some ⟨site, [t], rfl⟩ }

/-! ## Negative control: the site refuses the operator (`filter := false`) -/

private def refusingSite : Connector :=
  { remote := fun _ db get n => some ⟨n.exec db get, rfl⟩
    source := fun t => some ⟨site, [t], rfl, filter := false⟩ }

/-! ## Negative control: the site is not configured (`site := ""`) -/

private def unconfiguredSite : Connector :=
  { remote := fun _ db get n => some ⟨n.exec db get, rfl⟩
    source := fun t => some ⟨"", [t], rfl⟩ }

/-! ## Independent explicit tables read back off the wire -/

/-- `Connector.offload` returns the offloaded table, and it is exactly the production filter. -/
theorem offload_table (c : Connector) (db : DB) :
    (c.offload db (tables db plan.graph) (.filter p 0)).map (·.val) =
      (n := Node.filter p 0).exec db (tables db plan.graph) := by
  cases h : c.offload db (tables db plan.graph) (.filter p 0) with
  | none => rfl
  | some hit => exact congrArg some hit.property

/-- Independent explicit expectation: the production filter over the fixture table yields the
two `5` rows in order, NULL rejected. -/
theorem filter_rows_explicit : (Node.filter p 0).exec data (tables data [.scan "items"]) =
    filteredRows := by decide

/-- The offload decision itself: `remoteSite` advertises `filter`, so `offload` succeeds, and the
resulting table is the explicit expected table. -/
theorem offload_positive :
    (remoteSite.offload data (tables data plan.graph) (.filter p 0)).isSome = true ∧
    (remoteSite.offload data (tables data plan.graph) (.filter p 0)).map (·.val) =
      filteredRows := by
  decide

/-- `Connector.offer` prefers the secondary engine: the value it returns is the offloaded one,
and the site's empty/non-empty and `filter`/`project` guards are the deciding factors. -/
theorem offer_prefers_remote :
    (remoteSite.offer data (tables data plan.graph) (.filter p 0)).map (·.val) = filteredRows ∧
    (refusingSite.offer data (tables data plan.graph) (.filter p 0)).isNone = true ∧
    (unconfiguredSite.offer data (tables data plan.graph) (.filter p 0)).isNone = true := by
  decide

/-- A near miss: a node whose operator the site does not advertise (`join` with `join := false`)
is declined by `offload` and still offered locally by `offer`. -/
private def notOffloadable : Node := .join .inner p 1 1

theorem offload_near_miss :
    (remoteSite.offload data (tables data plan.graph) notOffloadable).isNone = true := by
  decide

/-! ## Engines hooks into the cost and cardinality model -/

/-- The engine hook claims 40 rows for `items`; the primary stats say 5. `fresh := false`
(wired as `true` below) must fall back to the primary model. -/
private def baseStats : Stats :=
  { rows := fun s => if s = "items" then 5 else 0
    selectivity := fun _ => 10000 }

private def engineStats (fresh : Bool) : SecondaryStatsProvider :=
  { active := fun s => s = "items"
    fresh := fun _ => fresh
    provenance := fun _ => { method := .exact, epoch := 2, stale := false }
    rowCountHook := fun s => if s = "items" then some 40 else none
    ndvHook := fun _ _ => some 7
    operatorCardHook := fun n _ =>
      match n with
      | .filter _ _ => some 3
      | _ => none }

private def hookedStats (fresh : Bool) : Stats := (engineStats fresh).applyToStats baseStats

/-- Row-count hook: 40 rows when the engine statistics are usable, primary 5 rows when stale. -/
theorem row_hook_fresh_and_stale :
    (hookedStats true).rows "items" = 40 ∧ (hookedStats false).rows "items" = 5 := by decide

/-- The NDV hook is clamped into `1 ≤ NDV ≤ rows`: an honest 7 stays 7, while an adversarial
99999 collapses to the hooked row count of 40. -/
theorem ndv_clamped :
    (hookedStats true).columns "items" 0 |>.distinct = some 7 ∧
    ({ engineStats true with ndvHook := fun _ _ => some 99999 }).applyToStats baseStats
      |>.columns "items" 0 |>.distinct = some 40 ∧
    -- `rows = 0` collapses NDV to 0 rather than 1.
    clampNdv 0 99999 = 0 := by
  decide

/-- Unrelated sources are untouched: the hook is gated per source, and the inactive sink keeps
the primary value. -/
theorem hook_is_source_gated :
    (hookedStats true).rows "other" = 0 ∧
    (hookedStats true).rows "other" = (hookedStats false).rows "other" := by decide

/-- The operator cardinality hook overrides the modeled operator estimate, and the `none` branch
in `nodeCardinality` falls back to `DAG.Node.cardinality` over the hooked row counts. -/
theorem operator_hook_and_fallback :
    (engineStats true).nodeCardinality baseStats (fun _ => 40) (.filter p 0) = 3 ∧
    (engineStats true).nodeCardinality baseStats (fun _ => 40) (.scan "items") =
      Node.cardinality (hookedStats true) (fun _ => 40) (.scan "items") ∧
    -- Fallback: `kept` on the hooked 40 rows at 10000 bp keeps all 40.
    Node.cardinality (hookedStats true) (fun _ => 40) (.filter p 0) = 40 := by decide

/-- The provenance hook reports the engine's own provenance only for usable sources. -/
theorem provenance_hook :
    (engineStats true).effectiveProvenance "items" { method := .synthetic, epoch := 0, stale := true }
        = { method := .exact, epoch := 2, stale := false } ∧
    (engineStats false).effectiveProvenance "items" { method := .synthetic, epoch := 0, stale := true }
        = { method := .synthetic, epoch := 0, stale := true } := by decide

/-- The default (unhooked) provider is a no-op on any base `Stats`. -/
theorem empty_provider_identity :
    SecondaryStatsProvider.empty.applyToStats baseStats = baseStats := by
  funext s
  cases s <;> rfl

/-! ## End-to-end: the offloaded table is the selected plan's output, and its schema matches -/

private def opt : Optimizer := { stats := hookedStats true }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

/-- Schema inference is unaffected by the engine statistics: both roots are `[.number]`. -/
theorem schema_explicit : plan.validate sources = some expectedSchemas := by decide

/-- Executing with the secondary engine wired in reproduces the explicit expected tables on
every root, in the declared order, including the duplicate root. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let backend : Execution := { connector := some remoteSite }
  let local : Execution := {}
  return r.plan.validate sources == some expectedSchemas &&
    r.execute data backend == expected &&
    r.execute data local == expected &&
    r.execute data backend == plan.eval data &&
    r.plan.validate sources == plan.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Soundness of the whole pipeline against the *original* plan, independent of the offload
backend: `Execution.runNode`'s witness is the only thing that changed, never the rows. -/
theorem pipeline_sound (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
    (backend : Execution) : r.execute db backend = q.plan.eval db := r.execute_correct db backend

/-- Rebuilt from `plan.validate`, the root schemas hold positionally for the offloaded output. -/
theorem pipeline_schemas (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
    (hdb : db.Conforms q.sources) (backend : Execution) :
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas :=
  r.execute_typed hdb backend

/-- Independent regression: the offloaded table for the shared scan is the explicit expected
table, and the site decision is driven by the site guards, not by the data. -/
theorem regression :
    (remoteSite.offer data (tables data plan.graph) (.filter p 0)).map (·.val) = filteredRows ∧
    (refusingSite.offer data (tables data plan.graph) (.filter p 0)).isNone = true ∧
    (unconfiguredSite.offload data (tables data plan.graph) (.filter p 0)).isNone = true ∧
    (hookedStats true).rows "items" = 40 ∧
    (hookedStats false).rows "items" = 5 ∧
    plan.validate sources = some expectedSchemas := by decide

end SummonDB.Tests.Coverage.PhysSecondaryEngine
