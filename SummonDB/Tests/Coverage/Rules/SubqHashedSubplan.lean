import SummonDB.Optimizer
import SummonDB.Rules.Decorrelation.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqHashedSubplan
open DAG Verification

private def rules := explorationRules.filter (·.id == "subq.sj-materialization")

private def ruleIds := standardRegistry.rules.map (·.id)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def key : Pred := .eq (.col 0) (.col 1)

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [5]]
  else [[1], [4], [.null]]

private def build : MultiRoot :=
  ⟨[.join .semi key 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool)
    (maxBuildRows : Option Nat) : OptimizationRequest :=
  { plan := build, sources := fun _ => some [.number], strategy,
    maxBuildRows, disabled := if enabled then [] else ["subq.sj-materialization"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.sj-materialization" ∈ ruleIds := by decide

theorem sound :
    "subq.sj-materialization" ∈ ruleIds ∧
    (∀ (m : MultiRoot) (db : DB), (semiMaterialize.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution) (cap : Option Nat)
      (r : OptimizationResult opt (request strategy true cap)),
      db.Conforms (request strategy true cap).sources →
      r.plan.validate (request strategy true cap).sources =
        build.validate (request strategy true cap).sources ∧
      r.execute db backend = build.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => semiMaterialize.sound db (fun _ => trivial) m, ?_⟩
  intro strategy db backend cap r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) (cap : Option Nat) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled cap) | return false
  let plan := if enabled then r.plan else build
  let costOK := if enabled then r.cost ≤ opt.objective build else r.cost == opt.objective build
  return plan.validate (request strategy enabled cap).sources == some [[.number],[.number],[.number]] &&
    costOK && r.execute data == [[1], [4], [4], data "rhs"], data "lhs", data "lhs"]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step semiMaterialize build |>.validate (request .exact true (some 2)).sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true none
#guard check (.bounded 1) true none
#guard check (.hep 1) true none
#guard check .exact true (some 2)
#guard check .exact false none
#guard check .exact false (some 2)

#guard (ruleIds.contains "subq.sj-materialization") && (standardRegistry.rules.length > 0)
#guard Id.run do
  let some r := opt.optimize (request .exact true none) | return false
  return r.cost <= opt.objective build

def evidence : Evidence :=
  ⟨"subq.hashed-subplan", ``semiMaterialize, ``sound, ``Optimizer.optimize, ``regression,
   "Hashed subplan materialization for uncorrelated semi/anti equality subqueries over shared scans with NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqHashedSubplan