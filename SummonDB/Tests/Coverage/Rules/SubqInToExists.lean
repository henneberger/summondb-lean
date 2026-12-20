import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqInToExists
open DAG Verification

private def rules : List Rule :=
  Rules.Decorrelation.decorrelationRules.filter (·.id == "subq.in-to-exists")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else some [.number, .number]

private def input : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1, .scan "orders", .scan "items"],
   [0, 2, 0]⟩

private def pushed : MultiRoot :=
  ⟨[.correlate .semi (.eq (.col 0) (.col 2)) (some 1) 0 1, .scan "orders", .scan "items"],
   [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "orders" then [[1, 10], [.null, 11], [4, 12], [4, 13], [7, 14]]
  else [[1, 0], [4, 1], [4, 2], [.null, 3], [9, 4]]

private def expected : Table := [[1, 10], [4, 12], [4, 13]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.in-to-exists"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (semiApply.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => semiApply.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected, data "orders", data "items"] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step semiApply input = pushed ∧
    pushed.validate sources = some [[.number, .number], [.number, .number]] ∧
    MultiRoot.step semiApply ⟨[.join .semi (.eq (.col 0) (.col 1)) 0 1, .scan "orders", .scan "items"], [0, 2, 0]⟩ =
      ⟨[.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1, .scan "orders", .scan "items"],
       [0, 2, 0]⟩ := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute data == [expected, data "orders", data "items"] &&
    (data "orders").filter (fun row => (data "items").any fun inner => row[0] == inner[0]) == expected

def evidence : Evidence :=
  ⟨"subq.in-to-exists", ``semiApply, ``sound, ``Optimizer.optimize, ``regression,
   "Filter-context IN semijoin rewritten to a correlated single-match existence join with NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqInToExists
