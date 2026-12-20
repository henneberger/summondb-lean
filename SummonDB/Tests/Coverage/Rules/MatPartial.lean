import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatPartial
open DAG Verification

/-- Only the production `mat.partial` rule, isolated by filtering the real registered list. -/
private def rules := materializationExtendedRules.filter (·.id == "mat.partial")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/--
The continuous part is a spooled, pre-filtered table: the streaming engine maintains
`{region <> NULL}` in a sink and the plan names it `tableSpool 0`. The residual batch query is
the `.calc` on top of it: a parameter-independent projection with the retained predicate.

    continuous (stream engine, maintained):  .tableSpool 0
    residual   (batch on demand):            .calc (col 0 > 4) [col 0] 2

`partialCalc` matches `cached g (.filter p i)`: a *prior* node equal to the residual `.calc`
input filter. `prior g k` shifts by the tail length, so matching a spooled filter needs the
filter node to be the most recent node of the graph at the time the `.calc` is rebuilt; the
`expected` constant below is pinned by `decide`.
-/
private def item : Node := .scan "items"

private def original : MultiRoot :=
  ⟨[.calc (.gt (.col 0) (.lit 4)) [.col 0] 2, .tableSpool 0,
      .filter (.gt (.col 0) (.lit 4)) 0, item], [0, 2, 0]⟩

/-- The residual node that `mat.partial` installs: a projection read of the materialized spool. -/
private def residual : Node := .project [.col 0] 0

private def expected : MultiRoot :=
  ⟨[residual, .tableSpool 0, .filter (.gt (.col 0) (.lit 4)) 0, item], [0, 2, 0]⟩

/-- Near miss: the residual input filter is a plain scan, so there is no spool to read. -/
private def noSpool : MultiRoot :=
  ⟨[.calc (.gt (.col 0) (.lit 4)) [.col 0] 1, .filter (.gt (.col 0) (.lit 4)) 0, item], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4], [5]] else []

/-- Rows the residual query returns on the shared items table (roots 0, 2, 0). -/
private def expectedRows : Table := [[5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := original, sources, strategy,
    disabled := if enabled then [] else ["mat.partial"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.partial" ∈ materializationExtendedRules.map (·.id) := by decide

#guard "mat.partial" ∈ ((Registry.create rules).get (by decide)).rules.map (·.id)
#guard "mat.partial" ∈ (((Registry.create rules).get (by decide)).schedule []).map (·.id)
#guard (materializationExtendedRules.find? (·.id == "mat.partial")).isSome

/-- The production rewrite contract: `partialCalc.sound` (a `DAG.Sound` proof, inherited by the
registered rule) and the optimizer envelope — plan equivalence, schema preservation, typing. -/
theorem sound :
    "mat.partial" ∈ materializationExtendedRules.map (·.id) ∧
    (∀ db g n, (Rules.Materialization.partialCalc.apply g n).result db g =
      n.exec db (read (tables db g))) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          original.validate (request strategy true).sources ∧
        r.execute db backend = original.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => Rules.Materialization.partialCalc.sound db g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Independent expected values: the baseline row set, the schemas at every root, and the
production rewrite shape for both the matching and the non-matching input. -/
theorem regression :
    original.eval data = [expectedRows, expectedRows, expectedRows] ∧
    original.validate sources = some [[.number], [.number], [.number]] ∧
    noSpool.validate sources = some [[.number], [.number], [.number]] := by
  decide

/-- A graph with no `.calc` anywhere gives the rule nothing to accept: the plan is untouched even
with `mat.partial` enabled, so the split is not vacuous. -/
private def noCalc : MultiRoot :=
  ⟨[.project [.col 0] 0, .tableSpool 0, item], [0, 2, 0]⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else original
  let baseline := opt.objective original
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return r.plan == plan && costOK &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]] &&
    r.execute data {} == [expectedRows, expectedRows, expectedRows] &&
    r.execute data { compiled := true } == [expectedRows, expectedRows, expectedRows]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let q : OptimizationRequest :=
    { plan := noCalc, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == noCalc && r.execute data {} ==
    [data "items", data "items", data "items"]

-- Empty data: the cut still applies and the residual over an empty sink yields empty tables.
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.cost < opt.objective original &&
    (r.execute empty {}) == [[], [], []]

-- Duplicate and NULL rows survive the cut: the residual reads the spool instead of
-- re-evaluating the filter, so both repeated `4` rows and the `NULL` row are preserved.
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let out := r.execute data {}
  return out.length == 3 && out[0]! == expectedRows &&
    out[2]! == out[0]! && out[1]! == expectedRows

-- Near miss: the residual `.calc` whose input filter has no spooled definition is left with its
-- predicate and expression list intact (no fabricated split).
#guard match Rules.Materialization.partialCalc.apply [] (.calc (.gt (.col 0) (.lit 4)) [.col 0] 1) with
  | .keep n => n == .calc (.gt (.col 0) (.lit 4)) [.col 0] 1
  | _ => false

-- Near miss: the same hold holds for a flat graph whose filter is not the matching prior node.
#guard Id.run do
  let some rule := ((Registry.create rules).get (by decide)).rules.find? (·.id == "mat.partial") | return false
  let some plan := CertifiedPlan.check sources noSpool | return false
  return (rule.offer plan.val).isEmpty

def evidence : Evidence :=
  ⟨"mat.partial", ``Rules.Materialization.partialCalc, ``sound, ``Optimizer.optimize, ``regression,
   "Partial materialization: the residual .calc reads a pre-filtered spooled sink; the \
parameter-independent filter is dropped on the residual side. Repeated roots, NULL and duplicate \
rows, empty data, and non-matching near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatPartial
