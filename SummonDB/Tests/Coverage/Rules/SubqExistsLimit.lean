import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.SubqExistsLimit
open DAG Verification

/-! Coverage evidence for `subq.exists-limit` (`SummonDB.Rules.Decorrelation.existsLimit`).

The registered rule is isolated from `standardRegistry` so that every optimization below runs
exactly the one rule under test.  The main plan shares the `lhs` scan between two roots,
repeats its join root, and swaps the inner `rhs` scan for a `sort ... (some 1)` node.  The outer
predicate only reads column 0, so the positive-fetch sort can be removed by the width-aware
`predColsBelow` guard in `canDropExistsSortWidth`.  The sort has eight ordering keys so that
removing it reduces the modelled work below the baseline; no cost weights are changed. -/

private def sortKeys : List SortKey := List.replicate 8 { col := 0 }

private def outerPred : Pred := .gt (.col 0) (.lit 2)

private def rules := Rules.Decorrelation.decorrelationRules.filter (·.id == "subq.exists-limit")

private def opt : Optimizer :=
  { stats := { rows := fun name => if name == "lhs" then 5 else 100,
               selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def lhsRows : Table := [[1], [.null], [4], [4], [5]]
private def rhsRows : Table := [[1], [.null], [4], [4]]

private def data : DB := fun name =>
  if name == "lhs" then lhsRows
  else if name == "rhs" then rhsRows
  else []

private def input : MultiRoot :=
  ⟨[.correlate .semi outerPred (some 1) 1 0,
    .sort sortKeys 0 (some 1) 1,
    .scan "lhs",
    .scan "rhs"], [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.correlate .semi outerPred (some 1) 1 2,
    .values [] [],
    .scan "lhs",
    .scan "rhs"], [0, 2, 0]⟩

private def expectedRows : List Table :=
  [[[4], [4], [5]], [[1], [.null], [4], [4], [5]], [[4], [4], [5]]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, physicalDepth := some 0,
    disabled := if enabled then [] else ["subq.exists-limit"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "subq.exists-limit" ∈ standardRegistry.rules.map (·.id) := by decide

theorem preserves :
    ∀ (m : MultiRoot) (db : DB),
      ((existsLimit.toPass "subq.exists-limit").run m).eval db = m.eval db :=
  fun m db => MultiRoot.rebuild_correct existsLimit none db m

theorem sound :
    "subq.exists-limit" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((existsLimit.toPass "subq.exists-limit").run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = some r.input.schemas ∧
      r.plan.valid = true ∧
      r.plan.Equivalent q.plan ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, preserves, ?_⟩
  intro q r db backend hd
  refine ⟨?_, r.valid, r.sound, r.execute_correct db backend, r.execute_typed hd backend⟩
  show r.selected.logical.output.dag.validate q.sources = some r.input.schemas
  rw [r.selected.logical.output.typed, r.selected.logical.schemaEq]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (existsLimit.toPass "subq.exists-limit") input = expected ∧
    expected.validate sources = some [[.number], [.number], [.number]] ∧
    expected.eval data = expectedRows := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := if enabled then expectedRows else input.eval data
  return shape && costOK && r.execute data == rows &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ### Offered rewrite and actual winner -/

private def selection : Bool := Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let xs := enumerate (Candidate.steps opt (request .exact true) r.input)
    (Candidate.initial opt (request .exact true) r.input)
  return r.plan == expected ∧ r.cost < opt.objective input ∧
    xs.all (fun c => r.cost ≤ c.price) ∧
    xs.any (fun c => c.logical.output.dag == expected)

#guard selection

def evidence : Evidence :=
  ⟨"subq.exists-limit", ``SummonDB.Rules.Decorrelation.existsLimit, ``sound,
   ``Optimizer.optimize, ``regression,
   "Ordered positive-fetch exists body over shared scans with repeated roots, outer-only predicate, constants/NULL/duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqExistsLimit
