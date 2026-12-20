import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysDistribution
open DAG Verification

private def rules := physicalRules.filter (·.id == "physical.exchange")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def items : Table := [[1], [.null], [4], [4], [7]]
private def data : DB := fun _ => items
private def schema : Schema := [.number]

private def input : MultiRoot :=
  ⟨[.exchange .broadcast 0, .exchange .single 0, .scan "items"], [0, 0]⟩

private def expected : MultiRoot :=
  ⟨[.exchange .single 0, .scan "items"], [0, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some schema, strategy,
    disabled := if enabled then [] else ["physical.exchange"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "physical.exchange" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "physical.exchange" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (exchangeElimRule.run m).eval db = m.eval db) ∧
    (∀ (g : Graph) (n : Node) (db : DB),
      n ∈ g → (exchangeElimRule.apply g n).sound := by
        intro g n db _; exact exchangeElimRule.sound db g n) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => exchangeElimRule.sound db m.graph m.root, ?_,
    ?_⟩
  · intro g n db _; exact exchangeElimRule.sound db g n
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def allSchemas : Schemas := fun _ => some schema

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step exchangeElimRule input = expected ∧
    expected.validate allSchemas = some [schema, schema] ∧
    expected.eval data = [items, items] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  return r.plan == plan &&
    r.execute data == [items, items] &&
    r.plan.validate (request strategy enabled).sources == some [schema, schema] &&
    (if enabled then r.cost <= baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.execute data == [items, items]

#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.execute data == [items, items]

#guard Id.run do
  let some r := opt.optimize (request (.bounded 1) true) | return false
  return r.plan == expected && r.execute data == [items, items]

#guard Id.run do
  let some r := opt.optimize (request (.hep 1) true) | return false
  return r.plan == expected && r.execute data == [items, items]

def evidence : Evidence :=
  ⟨"phys.distribution", ``exchangeElimRule, ``sound, ``Optimizer.optimize, ``regression,
   "Redundant nested exchange elimination over a shared scan with NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysDistribution
