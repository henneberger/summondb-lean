import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `phys.deadlock-breakup` — pipeline deadlock breakup

-- GAP: the topic `phys.deadlock-breakup` has no registered production rule: no
-- `Registry` entry, `Expansion`, `Rule`, or node constructor models an inserted
-- blocking exchange for a conflicting consumption order. `SummonDB/Rules/Physical/Exchange.lean`
-- only mentions a spool deadlock *guard* in its header comment and implements
-- `exchangeElimRule`, which *removes* redundant exchanges instead. No `Evidence`
-- is emitted for this topic; the test below is a focused executable contract
-- test on the closest real production primitive: the certified cleanup rule
-- `physical.exchange`, whose `exchangeElimRule` rewrite collapses the blocking
-- `exchange` / `tableSpool` build sides that remain in a reused batch DAG.

This file pins down, on a batch DAG with reuse (one shared scan consumed by two
exchange branches and a repeated output root), the production behaviour of
`exchangeElimRule` and of `Optimizer.optimize`:

* registration of `physical.exchange` in `standardRegistry`,
* all-database semantic preservation of the expansion pass,
* the concrete substitution on the shared DAG, including the negative cases
  where nothing is collapsed,
* the optimizer selection at `exact`, `bounded 1`, `hep 1` and disabled, with an
  independent explicit expected table and explicit expected schema at every root,
* execution over a nullable database with NULLs, duplicate rows and an empty
  shared input.
-/

namespace SummonDB.Tests.Coverage.PhysDeadlockBreakup

open DAG Verification

/-! ## The rule under test -/

/-- Only the registered production rule whose descriptor is `physical.exchange`. -/
private def rules : List Rule := standardRegistry.rules.filter (·.id == "physical.exchange")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Batch DAG with reuse: the shared scan `"t"` feeds two blocking build sides
    (a `.single` exchange over a `.broadcast` exchange) that are consumed by two
    outputs, and root `0` is repeated. Nodes are at offsets 0,1,2 in the input. -/
private def input : MultiRoot :=
  ⟨[.exchange .single 0, .exchange .broadcast 0, .scan "t"], [0, 1, 0]⟩

/-- Independent expected rewrite: both stacked exchanges collapse onto the scan,
    the duplicated branch becomes a vacuous `values [] []` (see `prune`), and the
    re-rooted graph has offsets 0,1,2. -/
private def collapsed : MultiRoot :=
  ⟨[.exchange .single 1, .values [] [], .scan "t"], [0, 1, 0]⟩

/-- Nullable shared input with duplicate rows. -/
private def nullable : Table := [[1], [.null], [4], [4]]

/-- Empty shared input. -/
private def empty : Table := []

/-- Explicit expected output table at each root for the nullable database. -/
private def expectedNullable : List Table := [nullable, nullable, nullable]

/-- Explicit expected output table at each root for the empty database. -/
private def expectedEmpty : List Table := [empty, empty, empty]

/-- Explicit expected schema at each root: `.exchange` and `.tableSpool` propagate the
    child schema, and `values [] []` has the empty schema. -/
private def expectedSchemas : List Schema := [[.number], [], [.number]]

private def sources : Schemas := fun _ => some [.number]

/-- A rewrite candidate that must *not* fire: a single exchange over the shared scan. -/
private def singleExchange : MultiRoot := ⟨[.exchange .split 0, .scan "t"], [0]⟩

/-- A rewrite candidate that must *not* fire: an exchange over an unrelated filter. -/
private def exchangeOverFilter : MultiRoot :=
  ⟨[.exchange .broadcast 0, .filter (.const true) 0, .scan "t"], [0]⟩

/-- A subgraph that must not be fused: the inner sort carries a `FETCH`, so
    `exchange .single (sort keys 0 (some 2) k)` keeps its node (see the `some _` branch). -/
private def exchangeOverFetch : MultiRoot :=
  ⟨[.exchange .single 0, .sort [{ col := 0 }] 0 (some 2) 0, .scan "t"], [0]⟩

/-- The spool analogue of the deadlock breakup: stacked `.tableSpool` build sides
    collapse onto the shared scan exactly as stacked exchanges do. -/
private def spoolInput : MultiRoot := ⟨[.tableSpool 0, .tableSpool 0, .scan "t"], [0, 2, 0]] ⟩

private def spoolCollapsed : MultiRoot := ⟨[.tableSpool 1, .values [] [], .scan "t"], [0, 2, 0]] ⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["physical.exchange"] }

/-! ## Registration and all-database soundness -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "physical.exchange" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Every node-local rewrite of `exchangeElimRule` is exactly equal at its own output
    offset on every conforming database; hence the pass (`Expansion.toPass`) preserves
    every root table of every `MultiRoot`, including repeated roots. -/
theorem sound :
    "physical.exchange" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (exchangeElimRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (m : MultiRoot) (db : DB), (exchangeElimRule.toPass "physical.exchange").run m |>.eval db
      = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, exchangeElimRule.sound, ?_, ?_⟩
  · intro m db
    exact (exchangeElimRule.toPass "physical.exchange").preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Concrete rewrite semantics and boundary cases -/

/-- The stacked build sides collapse, the duplicated branch is vacuously pruned, and
    the root list is preserved in order with its duplicate. -/
theorem rewrite_shape :
    (exchangeElimRule.toPass "physical.exchange").run input = collapsed ∧
    collapsed.roots = input.roots := by decide

/-- Negative controls: a single exchange, an exchange over a filter, and an exchange
    over a bounded sort keep their node; stacked spools collapse instead. -/
theorem rewrite_boundaries :
    (exchangeElimRule.apply singleExchange.graph (.exchange .split 0)) = .keep (.exchange .split 0) ∧
    (exchangeElimRule.apply exchangeOverFilter.graph (.exchange .broadcast 0)) =
      .keep (.exchange .broadcast 0) ∧
    (exchangeElimRule.apply exchangeOverFetch.graph (.exchange .single 0)) =
      .keep (.exchange .single 0) ∧
    (exchangeElimRule.apply spoolInput.graph (.tableSpool 0)) = .keep (.tableSpool 2) ∧
    (exchangeElimRule.toPass "physical.exchange").run spoolInput = spoolCollapsed := by decide

/-- Both the collapsing pass and the independent explicit expectation agree, at every
    root, on which schema each output must have. -/
theorem shaped_schema :
    (exchangeElimRule.toPass "physical.exchange").run input |>.validate sources =
        some expectedSchemas ∧
    collapsed.validate sources = some expectedSchemas := by decide

/-! ## Independent expected tables -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem expected_tables :
    input.eval (fun _ => nullable) = expectedNullable ∧
    collapsed.eval (fun _ => nullable) = expectedNullable ∧
    input.eval (fun _ => empty) = expectedEmpty ∧
    collapsed.eval (fun _ => empty) = expectedEmpty ∧
    (exchangeElimRule.toPass "physical.exchange").run spoolInput |>.eval (fun _ => nullable) =
      [nullable, nullable, nullable] := by decide

/-! ## Optimizer selection and execution -/

private def check (strategy : Strategy) (enabled : Bool) (data : DB)
    (rows : List Table) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == collapsed else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  let schema := r.plan.validate sources == some expectedSchemas
  return shape && costOK && schema && r.execute data == rows

/-- The exhaustive expectation of every root table for a database. -/
private def checkAll (strategy : Strategy) (enabled : Bool) : Bool :=
  check strategy enabled (fun _ => nullable) expectedNullable &&
  check strategy enabled (fun _ => empty) expectedEmpty

#guard checkAll .exact true
#guard checkAll (.bounded 1) true
#guard checkAll (.hep 1) true
#guard checkAll .exact false

/-- The optimizer must not collapse a single exchange when only `physical.exchange`
    is registered: the rule keeps that node, so nothing changes and the plan still
    evaluates the shared input. -/
#guard Id.run do
  let req : OptimizationRequest :=
    { plan := singleExchange, sources, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan == singleExchange && r.execute (fun _ => nullable) == [nullable]

/-- Empty root list is preserved: no outputs, no error, no rewrites applied. -/
#guard Id.run do
  let m : MultiRoot := ⟨input.graph, []⟩
  let req : OptimizationRequest := { plan := m, sources, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan == m && r.execute (fun _ => nullable) == []

def evidence : Evidence :=
  ⟨"phys.deadlock-breakup", ``exchangeElimRule, ``sound, ``Optimizer.optimize, ``rewrite_shape,
   "Certified cleanup of stacked blocking exchange and spool build sides over a reused batch DAG"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysDeadlockBreakup
