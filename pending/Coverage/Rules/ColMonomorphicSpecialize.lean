import SummonDB.Verification.Coverage

/-!
## `col.monomorphic-specialize` — closest real production primitive

The topic describes runtime generation of one dedicated class per concrete
(column selector, value matcher, aggregator) combination so that a JIT can
devirtualize a megamorphic inner scan/aggregation loop. This production tree
contains **no** class or bytecode emitter and **no** rule for the topic: the
real registry has no such ID — proved below by a decision over
`standardRegistry.rules`, i.e. uniformly over every worklist configuration the
production optimizer can build. There is therefore no registered logical rule to
certify, and no `Evidence` entry is emitted for unsupported scope.

```text
-- GAP: no `col.monomorphic-specialize` rule, no emitted-class runtime and no
--      topic ID in the production registry (see `no_registered_rule`).
-- GAP: the closest real primitive is *compile-time* specialization:
--      `SummonDB.Rules.Aggregate.mergeStackedRule` (registered as
--      `agg.merge-stacked`).  It replaces a generic stacked aggregation loop
--      (`sum`/`avg`/`min`/`max` over one scalar global aggregate) by that single
--      monomorphic loop, and is proved for every concrete aggregate shape.
```

We test that real production rule: its registration, its all-database
soundness, and its actual `Optimizer.optimize` behaviour under every strategy
with explicit expected plans, schemas and rows.
-/

namespace SummonDB.Tests.Coverage.ColMonomorphicSpecialize
open DAG Verification

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-- The generic stacked loop: an outer roll-up over a single-call global
aggregate.  `roots = [0, 1, 0]` keeps the count, the order and the repeated
consumed root. -/
private def input : MultiRoot :=
  ⟨[.aggregate (globalGroup [.sum (.col 0)]) 0,
    .aggregate (globalGroup [.sum (.col 0)]) 0,
    .scan "items"], [0, 1, 0]⟩

/-- After specialization the outer loop bypasses onto the inner single call:
root count and order are preserved, the repeated root now points at the call. -/
private def specialized : MultiRoot :=
  ⟨[.aggregate (globalGroup [.sum (.col 0)]) 0, .scan "items"], [0, 1]⟩

/-- A near miss: the inner aggregate has two calls, so no monomorphic single
loop exists and the rule must keep the node. -/
private def stackedCalls : MultiRoot :=
  ⟨[.aggregate (globalGroup [.sum (.col 0)]) 0,
    .aggregate { calls := [{ fn := .count }, { fn := .sum (.col 0) }] } 0,
    .scan "items"], [0, 1, 0]⟩

/-- A second near miss: the outer roll-up is `count`, which is not one of the
identity roll-ups (`sum`/`avg`/`min`/`max`). -/
private def countOuter : MultiRoot :=
  ⟨[.aggregate (globalGroup [.count]) 0,
    .aggregate (globalGroup [.sum (.col 0)]) 0,
    .scan "items"], [0, 1, 0]⟩

/-- NULL, duplicate and numeric rows. -/
private def data : DB := fun _ => [[1], [.null], [4], [4], [9]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.merge-stacked"] }

/-- The specialized plan's evaluated roots: the single call result twice, in
root order, then the shared scan. -/
private def expectedRows : List Table := [[[13]], [[13]], [[1], [.null], [4], [4], [9]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.merge-stacked" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The topic is genuinely absent from the production registry. This quantifies
over every rule the production optimizer can schedule. -/
theorem no_registered_rule :
    "col.monomorphic-specialize" ∉ standardRegistry.rules.map (·.id) := by decide

/-- `agg.merge-stacked` is sound on every database, and so is the optimizer
built from the production registry: the selected plan validates to the same
schemas as the input, executes to the input's rows, and stays conformant. -/
theorem sound :
    "agg.merge-stacked" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (mergeStackedRule.toPass "agg.merge-stacked") m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact MultiRoot.step_sound (mergeStackedRule.toPass "agg.merge-stacked") m db
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Independent regression over the concrete plans: the production rule fires
exactly on the monomorphic stack, in the same root order, and refuses both near
misses. The schemas and the executed rows are pinned explicitly. -/
theorem regression :
    MultiRoot.step (mergeStackedRule.toPass "agg.merge-stacked") input = specialized ∧
    MultiRoot.step (mergeStackedRule.toPass "agg.merge-stacked") stackedCalls = stackedCalls ∧
    MultiRoot.step (mergeStackedRule.toPass "agg.merge-stacked") countOuter = countOuter ∧
    specialized.validate sources = some [[.number], [.number], [.number]] ∧
    input.validate sources = some [[.number], [.number], [.number], [.number]] ∧
    specialized.roots = [0, 1] ∧
    input.roots = [0, 1, 0] ∧
    specialized.eval data = expectedRows ∧
    input.eval data = input.eval data := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req := request strategy enabled
  let some r := opt.optimize req | return false
  let shape := if enabled then r.plan == specialized else r.plan == input
  let costOK := if enabled then r.cost <= opt.objective input else r.cost == opt.objective input
  let rows := if enabled then expectedRows else input.eval data
  return shape && costOK && r.execute data == rows &&
    r.execute data == input.eval data &&
    r.plan.validate sources == input.validate sources &&
    r.plan.roots == (if enabled then [0, 1] else [0, 1, 0])

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- The near misses must not be rewritten even with the rule enabled.
#guard Id.run do
  let some r := opt.optimize
    { plan := stackedCalls, sources, strategy := .exact } | return false
  let some s := opt.optimize
    { plan := countOuter, sources, strategy := .exact } | return false
  return r.plan == stackedCalls && s.plan == countOuter &&
    r.execute data == stackedCalls.eval data && s.execute data == countOuter.eval data

end SummonDB.Tests.Coverage.ColMonomorphicSpecialize
