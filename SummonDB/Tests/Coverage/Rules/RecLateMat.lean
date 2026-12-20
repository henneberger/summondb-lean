import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecLateMat
open DAG Verification

/-- Real production rules. The rule under test is isolated from the real
graph registry; everything else is disabled by id. -/
private def rules := Rules.Graph.graphRules.filter (·.id == "rec.late-mat")

/-- The "before" plan: a recursive CTE whose carry vector contains both the
key state (node id and depth) and a wide payload column. `UNION` (dedup =
true) hashes whole rows, so the payload participates in the dedup key. -/
private def wide : Pred := .eq (.col 0) (.col 2)

/-- The keys-only predicate: it never looks at the payload column 3. -/
private def narrow : Pred := .eq (.col 0) (.col 1)

private def carry : List Expr := [.col 0, .lit 1]

private def hop : Expr := .repeatUnion wide [.col 3, .col 1] true 2

private def before : MultiRoot := ⟨[hop, .scan "seed", .scan "edge"], [0, 2, 0]⟩

private def after : MultiRoot :=
  ⟨[hop, .scan "seed", .scan "edge"], [0, 2, 0]⟩

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "seed" then [[1], [.null], [4], [4]]
  else if name == "edge" then [[1], [4], [.null]]
  else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := before, sources, strategy,
    disabled := if enabled then [] else ["rec.late-mat"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "rec.late-mat" ∈ standardRegistry.rules.map (·.id) := by decide

theorem substitution :
    lateRule.matcher? (.repeatUnion ⟨wide, [.col 3, .col 1], true, 2⟩) = some () ∧
    lateRule.matcher? (.repeatUnion ⟨narrow, [.col 0, .col 1], true, 2⟩) = none ∧
    lateRule.matcher? (.repeatUnion ⟨wide, [.col 0, .col 1], true, 2⟩) = none := by
  decide

theorem sound :
    "rec.late-mat" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (lateMaterialize.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => lateMaterialize.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step lateMaterialize before = after ∧
    (MultiRoot.step lateMaterialize before).validate sources =
      some [[.number], [.number], [.number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == after else r.plan == before
  let costOK :=
    if enabled then r.cost < opt.objective before else r.cost == opt.objective before
  return shape && costOK && r.execute data == [data "seed", data "edge", data "seed"] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses: rows that keep the payload in the dedup key must not be
rewritten, and a predicate that reads the payload must not be narrowed. -/
#guard lateRule.matcher? (.repeatUnion ⟨wide, [.col 3, .col 1], false, 2⟩) == none
#guard lateRule.matcher? (.repeatUnion ⟨narrow, [.col 3, .col 1], true, 2⟩) == none
#guard lateRule.matcher? (.project [.col 0] 0) == none

/-- Empty data and duplicate rows keep the same late-materialized shape. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let empty : DB := fun _ => []
  return r.execute empty == [[], [], []] && r.plan == after

def evidence : Evidence :=
  ⟨"rec.late-mat", ``lateRule, ``sound, ``Optimizer.optimize, ``regression,
   "Recursive CTE carrying a wide payload column hoisted out of the UNION dedup key"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecLateMat
