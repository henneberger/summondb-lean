import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqCostBasedUnnest
open DAG Verification

private def rules := Rules.Decorrelation.decorrelationRules.filter (·.id == "decorrelate.unnest")

private def opt : Optimizer :=
  { stats := { rows := fun name => if name == "orders" then 1000 else 100,
               selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def eq01 : Pred := .eq (.col 1) (.col 2)

private def lhsNode : Node := .scan "customers"
private def rhsNode : Node := .scan "orders"

private def input : MultiRoot :=
  ⟨[.correlate .semi eq01 (some 1) 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

private def unnested : MultiRoot :=
  ⟨[.join .semi eq01 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

private def sources : Schemas := fun name =>
  if name == "customers" then some [.number, .number]
  else some [.number, .number, .number, .number]

private def data : DB := fun name =>
  if name == "customers" then [[1, 9], [2, 9], [3, 9], [.null, 9], [1, 9]]
  else [[7, 1, 1], [7, 2, 2], [7, 3, 2], [7, .null, .null], [7, 1, 1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["decorrelate.unnest"] }

private def expectedRows : Table := [[1, 9], [2, 9], [3, 9], [1, 9]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (correlateDecorrelateRule.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => correlateDecorrelateRule.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem substitution :
    correlateDecorrelateRule.match? (.correlate .semi eq01 (some 1) 0 1) =
      some [.join .semi eq01 0 1] ∧
    correlateDecorrelateRule.match? (.correlate .anti eq01 (some 1) 0 1) =
      some [.join .anti eq01 0 1] ∧
    correlateDecorrelateRule.match? (.correlate .semi eq01 (some 4) 0 1) = none ∧
    correlateDecorrelateRule.match? (.scan "customers") = none := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == unnested else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expectedRows, data "customers", data "orders"] &&
    r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number, .number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step correlateDecorrelateRule input = unnested ∧
    unnested.validate sources == some [[.number, .number], [.number, .number], [.number, .number, .number, .number]] ∧
    input.eval data == [expectedRows, data "customers", data "orders"] ∧
    unnested.eval data == [expectedRows, data "customers", data "orders"] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard correlationRetains (.correlate .semi eq01 (some 1) 0 1) &&
  correlationRetains (.correlate .anti eq01 (some 1) 0 1) &&
  !correlationRetains (.correlate .semi eq01 (some 4) 0 1) &&
  !correlationRetains (.scan "customers")

def evidence : Evidence :=
  ⟨"subq.cost-based-unnest", ``correlateDecorrelateRule, ``sound, ``Optimizer.optimize, ``regression,
   "Cost-based dual-form unnesting of a correlated semi subquery with shared roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqCostBasedUnnest
