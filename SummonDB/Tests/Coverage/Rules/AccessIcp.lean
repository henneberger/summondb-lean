import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Access
import SummonDB.Physical.Access.IndexScan

namespace SummonDB.Tests.Coverage.AccessIcp
open DAG Verification

private def rules := explorationRules.filter (·.id == "access.icp")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "people" then some [.number, .number] else some [.number]

private def data : DB := fun name =>
  if name == "people" then
    [[1, 10001], [2, 10001], [.null, 10001], [1, 20002], [1, .null]]
  else [[1], [.null]]

private def input : MultiRoot :=
  ⟨[.scan "people"], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["access.icp"] }

theorem registered : "access.icp" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "access.icp" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (accessIcp.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => accessIcp.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def expected (enabled : Bool) : Table :=
  if enabled then [[1, 10001], [2, 10001], [1, 20002]]
  else [[1, 10001], [2, 10001], [.null, 10001], [1, 20002], [1, .null]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == ⟨pushed, input.roots⟩ else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected enabled] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step accessIcp input = ⟨pushed, input.roots⟩ ∧
    (MultiRoot.step accessIcp input).validate (request .exact true).sources =
      some [[.number, .number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"access.icp", ``accessIcp, ``sound, ``Optimizer.optimize, ``regression,
   "Index condition pushdown evaluating stored-column predicates during the scan while preserving NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessIcp
