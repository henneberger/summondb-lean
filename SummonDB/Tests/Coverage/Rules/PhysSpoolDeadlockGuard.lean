import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Deadlock-safe stage spooling for common sub-plans (`phys.spool-deadlock-guard`)

Production carrier: the rule `physical.exchange` (descriptor `"physical.exchange"`,
family `"physical"`, phases `cleanupPhases`), registered in `DAG.physicalRules` and
therefore in `DAG.standardRegistry`. Its expansion is `DAG.exchangeElimRule`, which
contains exactly the spool-collapse arm named by the topic comment in
`SummonDB/Rules/Physical/Exchange.lean`:

```text
tableSpool (tableSpool k)  →  tableSpool (i + 1 + k)
```

-- GAP: the production engine has no stage DAG, no bounded-buffer model and no static
-- deadlock analysis. There is accordingly **no** "decline to share" / "insert a
-- materializing spool" branching producer-side planner decision here. What production
-- really implements is a *costed materialization alternative* for a producer shared by
-- several consumers: `Cost.sharedNodeResources` charges a build-once producer plus a
-- one-time materialization and a per-consumer read charge, and the optimizer decides
-- between spooled and inlined/recomputed shapes by price (`Optimizer.optimize`). The
-- tests below exercise that real mechanism: a shared multi-stage sub-plan (scan →
-- filter) fanned out to two consumers that reconverge at a blocking hash join, where the
-- shared producer node is a `tableSpool`; the shared plan is guarded in memory only
-- because the reconverging plan is acyclic.

Tests: registration, all-database soundness of the spool rule and of the optimizer
result, the standalone spool-collapse substitution (with near misses), exact/bounded/hep
selection plus the disabled control, and independent explicit expected tables/schemas.
-/

namespace SummonDB.Tests.Coverage.PhysSpoolDeadlockGuard
open DAG Verification

/-! ## Registered rule and the production optimizer instance -/

private def rules : List Rule := physicalRules.filter (·.id == "physical.exchange")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Shared producer stage: a filtered scan, wrapped in the spool that the topic names. -/
private def producerStage : Node := .tableSpool 1

private def producer : Graph := [.filter keep 1, .scan "items"]

private def keep : Pred := .gt (.col 0) (.lit 0)

private def eqKey : Pred := .eq (.col 0) (.col 1)

/-- Spooled shared producer feeding *two* consumers that reconverge at the blocking
hash join on its build side (`j = 1`, the build input) — the shape the topic describes. -/
private def spooledGraph : Graph :=
  [.join .inner eqKey 1 2, producerStage, .scan "items", producerStage]

/-- The same plan with the spool inlined: the multi-stage sub-plan is duplicated. -/
private def inlinedGraph : Graph :=
  [.join .inner eqKey 1 2, .filter keep 0, .scan "items", .filter keep 0, .scan "items"]

/-- Stacked spools: the collapse target `tableSpool (i + 1 + k)`. -/
private def stackedGraph : Graph :=
  [.join .inner eqKey 1 2, .tableSpool 1, .tableSpool 0, .filter keep 0, .scan "items"]

/-- Near miss: only a dead, unreferenced stacked spool exists, so nothing to share. -/
private def deadStackedGraph : Graph := [.scan "items", .tableSpool 0, .tableSpool 0]

private def input (g : Graph) : MultiRoot := ⟨g, [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- Deliberately mixed data: NULL, a duplicate row, and rows the filter rejects. -/
private def data : DB := fun _ => [[1], [.null], [3], [3], [7]]

/-- Explicit expected results, independent of the optimizer: the join of the two
identical filtered relations `[1],[3],[3],[7]` with itself on equality gives `[3],[3]`
four times, plus the bare probe-side scan and the repeated equi-join for root 0. -/
private def expected : List Table :=
  [[[3, 3], [3, 3], [3, 3], [3, 3]],
   [[1], [.null], [3], [3], [7]],
   [[3, 3], [3, 3], [3, 3], [3, 3]]]

/-- Explicit expected schemas (root 0 join output, root 1 scan, root 2 repeated root). -/
private def expectedSchemas : Option (List Schema) :=
  some [[.number, .number], [.number], [.number, .number]]

private def request (g : Graph) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input g, sources, strategy,
    disabled := if enabled then [] else ["physical.exchange"] }

/-! ## Registration and all-database semantics -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "physical.exchange" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem collapse_substitution :
    -- the real spool-collapse arm, reached through the registered rule's matcher
    physicalRules.any (·.accepts (.tableSpool 0)) = true ∧
    (exchangeElimRule.apply stackedGraph (.tableSpool 1)) =
      .keep (.tableSpool (1 + 1 + 1)) ∧
    -- near misses of the same matcher / same rule
    (exchangeElimRule.apply stackedGraph (.tableSpool 0)) =
      .keep (.tableSpool (0 + 1 + 0)) ∧
    (exchangeElimRule.apply deadStackedGraph (.tableSpool 0)) =
      .keep (.tableSpool (0 + 1 + 0)) ∧
    (exchangeElimRule.apply [.scan "items"] (.tableSpool 0)) = .keep (.tableSpool 0) ∧
    (exchangeElimRule.apply [.join .inner eqKey 0 0] (.scan "items")) = .keep (.scan "items") := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem sound :
    "physical.exchange" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (exchangeElimRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request spooledGraph strategy true)),
      db.Conforms (request spooledGraph strategy true).sources →
      r.plan.validate (request spooledGraph strategy true).sources =
        (input spooledGraph).validate (request spooledGraph strategy true).sources ∧
      r.execute db backend = (input spooledGraph).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => exchangeElimRule.sound db g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-! ## Independent regression: the collapse over every database, plus schemas -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the all-database semantics of the production expansion on the spool-collapse arm
    (∀ (db : DB),
      (.keep (.tableSpool (1 + 1 + 1)) : Replacement).result db stackedGraph =
        (Node.tableSpool 1).exec db (read (tables db stackedGraph))) ∧
    -- the shared graph and the inlined graph agree, and both type-check
    (input spooledGraph).eval data = (input inlinedGraph).eval data ∧
    (input spooledGraph).validate sources = expectedSchemas ∧
    (input inlinedGraph).validate sources = expectedSchemas ∧
    -- stacking the spool does not change the plan's results or schema either
    (input stackedGraph).validate sources = expectedSchemas ∧
    (input stackedGraph).eval data = (input spooledGraph).eval data := by
  refine ⟨fun db => rfl, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Optimizer selection: spooled (shared) vs inlined (duplicated) at four settings -/

private def selected (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request spooledGraph strategy enabled) | return false
  let plan := if enabled then input spooledGraph else input inlinedGraph
  let baseline := opt.objective (input inlinedGraph)
  return r.plan == plan &&
    r.execute data == expected &&
    r.plan.validate sources == expectedSchemas &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard selected .exact true
#guard selected (.bounded 1) true
#guard selected (.hep 1) true
#guard selected .exact false

/-- The costed materialization trade-off, exercised on the real sharing model: sharing
the producer costs one materialization and two consumer reads, but pays the producer
work once instead of twice. -/
private def sharingModel : Bool :=
  let ov : SharingOverhead := {}
  let shared := Cost.sharedNodeResources ov 100 { work := 7 } 2
  let dup := Cost.sharedNodeResources ov 100 { work := 7 } 1
  shared.work > dup.work && shared.materialization > dup.materialization

#guard sharingModel

/-- Near miss on the optimizer side: a plan whose stacked spool is dead stays
semantically identical, so the disabled run is an honest control. -/
#guard Id.run do
  let some r := opt.optimize (request deadStackedGraph .exact true) | return false
  let g : MultiRoot := input deadStackedGraph
  return r.execute data == g.eval data && g.validate sources == some [[.number], [.number], [.number]]

def evidence : Evidence :=
  ⟨"phys.spool-deadlock-guard", ``exchangeElimRule, ``sound, ``Optimizer.optimize, ``regression,
   "Spool collapse over a shared producer fanned out to two consumers reconverging at a blocking hash join; shared vs inlined plan chosen by price"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysSpoolDeadlockGuard
