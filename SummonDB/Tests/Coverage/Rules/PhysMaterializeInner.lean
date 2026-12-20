import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
## `phys.materialize-inner`

-- GAP: the id `phys.materialize-inner` is documented only as a *catalog title* shared with
-- `phys.spool-deadlock-guard` (see the module docstring of `SummonDB/Rules/Physical/Exchange.lean`,
-- line 12). There is no registered rule carrying that id: `physicalRules` registers exactly
-- `"physical.exchange"` and `"physical.shuffle-union"`, and no production declaration anywhere
-- mentions `materialize-inner`. No dedicated "materialize an unparameterized inner rescanned
-- input" rewrite is implemented, so this file does not invent one and omits `Evidence` for the
-- unsupported scope.

The closest real production primitive that *does* exist is the `tableSpool` half of
`exchangeElimRule` (`physical.exchange`): it collapses `tableSpool (tableSpool k)` into a single
`tableSpool (i + 1 + k)`, i.e. it removes a redundant second materialization buffer while keeping
exactly one spool between the producer and every consumer. That spool is precisely the "buffer an
inner input so repeated rescans read from memory" primitive that the catalogue entry describes.

This file therefore exercises, against the real `Optimizer.optimize` selection and the real
`Expansion` soundness theorem:

* registration: `"physical.exchange" ∈ standardRegistry.rules.map (·.id)`, decided by the kernel;
* all-database semantics: `(physical.exchange).run` and `Expansion.rebuild` preserve `eval` for
  every `DB` and every `MultiRoot`, including repeated roots and shared consumers;
* a concrete, independent regression: the stacked-spool near miss, the single-spool near miss
  that must *not* fire, and the empty-data / NULL / duplicate behaviour of the surviving spool;
* optimizer selection at `exact`, `bounded 1`, `hep 1` and `disabled`, with explicit expected
  shapes and schemas, and a cost check that is only asserted where the model is proved to be
  strictly cheaper.
-/

namespace SummonDB.Tests.Coverage.PhysMaterializeInner
open DAG Verification

private def rules := physicalRules.filter (·.id == "physical.exchange")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- Two stacked spools over one scan, read twice by the same root and once by a sibling root.
    Node ids: 0 spool(1), 1 spool(0), 2 scan, roots `[0,0,1]`. -/
private def stacked : MultiRoot :=
  ⟨[.tableSpool 1, .tableSpool 0, .scan "items"], [0, 0, 1]⟩

/-- Reference for `stacked`: one spool over the scan, `tableSpool (0 + 1 + 0) = tableSpool 1`. -/
private def expected : MultiRoot :=
  ⟨[.tableSpool 1, .scan "items"], [1, 1, 0]⟩

/-- The single-spool near miss: nothing below it is a spool, so the rule must not fire. -/
private def single : MultiRoot :=
  ⟨[.tableSpool 0, .scan "items"], [0, 0, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]
private def empty : DB := fun _ => []

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := stacked) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else ["physical.exchange"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "physical.exchange" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule that actually implements the stacked-spool collapse is the one registered under
    `"physical.exchange"`, and its `Expansion` soundness obligation is discharged by the kernel. -/
theorem sound :
    "physical.exchange" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (m.rebuild exchangeElimRule none).eval db = m.eval db) ∧
    ∀ (m : MultiRoot) (atId : Option Nat) (db : DB),
      (m.rebuild exchangeElimRule atId).eval db = m.eval db := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct exchangeElimRule none db m, ?_⟩
  intro m atId db
  exact MultiRoot.rebuild_correct exchangeElimRule atId db m

/-- The whole optimiser pipeline is sound for this request shape at every strategy. -/
theorem pipeline_sound :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        stacked.validate (request strategy true).sources ∧
      r.execute db backend = stacked.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Regression: the stacked-spool collapse fires, the single-spool near miss does not, the
    `exchange` spelling of the same rule is untouched here, and both shapes keep their order,
    multiplicity and widths. -/
theorem regression :
    MultiRoot.step (exchangeElimRule.toPass "physical.exchange") stacked = expected ∧
    stacked.validate sources = some [[.number], [.number], [.number]] ∧
    expected.validate sources = some [[.number], [.number], [.number]] ∧
    -- near miss: a single spool has no spool child, so the pass leaves the graph alone
    (exchangeElimRule.apply [.tableSpool 0, .scan "items"] (.tableSpool 0)).nodes =
      [.tableSpool 0] ∧
    (exchangeElimRule.apply [.tableSpool 0, .scan "items"] (.tableSpool 0)).output = 0 ∧
    -- and the optimiser keeps that plan byte-for-byte at `bounded 0`
    opt.optimize { plan := single, sources, strategy := .bounded 0,
      disabled := ["physical.exchange", "physical.shuffle-union"] } |>.map (fun r => r.plan) =
        some single := by
  decide

/-- The surviving spool exposes the scan's exact rows: duplicates preserved, NULLs preserved,
    empty input produces empty output, and repeated roots read the same table. -/
set_option maxHeartbeats 1000000 in
theorem spool_semantics :
    expected.eval data = [data "items", data "items", data "items"] ∧
    expected.eval empty = [[], [], []] ∧
    stacked.eval data = expected.eval data ∧
    stacked.eval empty = expected.eval empty := by
  decide

/-- Explicit expected per-root schema table at each root of both shapes. -/
theorem schema_tables :
    expected.validate sources = some [[.number], [.number], [.number]] ∧
    expected.validate sources = some [[.number], [.number], [.number]] ∧
    opt.objective expected < opt.objective stacked := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == stacked
  let costOK := if enabled then r.cost < opt.objective stacked else r.cost == opt.objective stacked
  return shape && costOK &&
    r.execute data == [data "items", data "items", data "items"] &&
    r.execute empty == [[], [], []] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true single) | return false
  return r.plan == single && r.execute data == [data "items", data "items", data "items"]

end SummonDB.Tests.Coverage.PhysMaterializeInner
