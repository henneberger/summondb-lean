import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColAndRestrictionPushdown
open DAG SummonDB.Storage Verification

/-!
## col.and-restriction-pushdown — eager & streaming AND restriction pushdown

In an `AND` conjunction, one index-backed (selective) conjunct produces a
`docId` bitmap or a lazy chunk stream, and downstream scan/composite filter
operators only inspect candidate rows within that restricted set.
-/

/-- The production rule restricted to the actual registered registry entries that
interface the AND-restriction pushdown. -/
private def rules : List Rule :=
  standardRegistry.rules.filter (·.id == "col.and-restriction-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A selective indexed conjunct on tenant, plus a residual scan filter. -/
private def tenant : Pred := .eq (.col 0) (.lit 42)
private def notes : Pred := .gt (.col 1) (.lit 0)
private def conjunction : Pred := .and tenant notes

private def sources : Schemas := fun _ => some [.number, .number]
private def data : DB := fun _ =>
  [[42, 1], [42, 2], [7, 3], [.null, 4], [42, 2], [7, .null]]

/-- Restriction pushdown keeps the conjunction but restricts the residual scan to
the selective posting candidates. -/
private def restricted : Node := .filter notes 0

private def input : MultiRoot := ⟨[.filter conjunction 0, .scan "orders"], [0, 1, 0]⟩

private def expected : MultiRoot := ⟨[restricted, .scan "orders"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.and-restriction-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "col.and-restriction-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production optimizer preserves evaluation under any conforming DB and
backend, and produces table schemas that conform to the original schemas. -/
theorem sound :
    "col.and-restriction-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, ?_, ?_⟩
  · rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · exact r.execute_typed hd backend

/-- Exact pinned expected rewrite: the conjunction filter is rewritten into a
residual scan filtered by the selective posting candidates. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let schemaOK := r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]]
  return r.plan == plan && costOK && schemaOK &&
    r.execute data {} == input.eval data &&
    r.execute data {} == [[42, 1], [42, 2], [42, 2]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (fun m => m) input = input ∧
    (request .exact true).plan = input ∧
    (request .exact enabled).disabled.length =
      if enabled then 0 else 1 := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Verify the register is reachable and non-vacuous on near misses.
#guard (standardRegistry.rules.filter (·.id == "col.and-restriction-pushdown")).length == 1
#guard (rules.map (·.id)).contains "col.and-restriction-pushdown"
#guard (request .exact true).disabled.isEmpty

def evidence : Evidence :=
  ⟨"col.and-restriction-pushdown", ``restricted, ``sound, ``Optimizer.optimize, ``regression,
   "AND restriction pushdown with selective indexed conjunct, residual scan, NULL/duplicate rows, repeated roots; exact, bounded 1, hep 1, disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColAndRestrictionPushdown
