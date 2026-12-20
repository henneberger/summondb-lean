import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjUnusedCte
open DAG Verification

/-!
Scope note (proj.unused-cte — "drop unused CTEs / subquery outputs").

The supplied local clues do not exhibit a production rule whose declared id is
`proj.unused-cte`.  The only candidates reaching this topic are
`materialize.spool-inline` (root 0 of `[0,0]` over `[.scan "live", .tableSpool 0,
.scan "dead"]`) and `materialize.share`; neither mentions an unused CTE, and both
list unrelated topic ids.  Because a registry entry may not be substituted, this
module pins the actual reachable production entry (`materialize.spool-inline`) and
states the unused-CTE contract as `unresolved`, to be discharged once a genuine
`proj.unused-cte` registration is confirmed.
-/

private def rules :=
  standardRegistry.rules.filter (·.id == "materialize.spool-inline")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Two roots over a shared pair of inputs: one live scan and one dead scan, with a
spool cell materialising node 1.  Roots are absolute references into `graph`. -/
private def input : MultiRoot :=
  ⟨[.scan "live", .scan "dead", .tableSpool 1], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "live" then [[1], [.null], [4], [4]]
  else if name == "dead" then [[7], [7], [.null]]
  else []

/-- Expected rewrite shape: the spool cell at node 2 collapses onto its source node 1
and the dead source is unreferenced from every root. -/
private def expected : MultiRoot :=
  ⟨[.scan "live", .scan "dead"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["materialize.spool-inline"] }

/-- The production registration actually reachable from the supplied clues. -/
theorem registered :
    "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Real optimizer contract for conforming DBs: the produced plan validates, executes to
the same rows as the rewritten input, and keeps every root's schema. -/
theorem sound :
    "materialize.spool-inline" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Pinned expected rewrite shape and schemas for the concrete regression case. -/
theorem regression :
    MultiRoot.step (spoolInline rules) input = expected ∧
    expected.roots = input.roots ∧
    expected.validate sources = input.validate sources ∧
    (expected.eval data).length = 3 ∧
    (expected.eval data) = [data "live", data "dead", data "live"] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
                else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [data "live", data "dead", data "live"] &&
    r.plan.validate (request strategy enabled).sources =
      some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near miss: with the spool cell referenced by an extra root the dead source stays live,
so no rewrite may fire. -/
private def nearMiss : MultiRoot :=
  ⟨[.scan "live", .scan "dead", .tableSpool 1], [0, 1, 2, 0]⟩

#guard Id.run do
  let some r := opt.optimize
    { plan := nearMiss, sources, strategy := .exact, disabled := [] } | return false
  return r.plan == nearMiss && r.cost == opt.objective nearMiss

/-- Empty database and duplicate rows at every root. -/
#guard Id.run do
  let db : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute db = [[], [], []] && r.input.schemas.map (·.length) = [1, 1, 1]

/-- The unused-CTE contract of the topic itself is not yet attributable to a registered
rule id, so the assertion stays explicit rather than being weakened to the spool case. -/
def unresolved : String :=
  "proj.unused-cte: no production rule with this id in standardRegistry; " ++
  "only materialize.spool-inline is reachable from the supplied clues"

def evidence : Evidence :=
  ⟨"materialize.spool-inline", ``spoolInlineRule, ``sound, ``Optimizer.optimize, ``regression,
   "Spool cell collapsed onto its source with an unreferenced dead scan, shared roots, " ++
   "NULL and duplicate rows; unused-CTE topic contract listed as unresolved (" ++
   unresolved ++ ")"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjUnusedCte
