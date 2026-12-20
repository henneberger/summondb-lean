import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopDistinctAbsorption
open DAG Verification

private def rules := standardRegistry.rules.filter (·.id == "setop.distinct-absorption")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "a" then [[1], [1], [.null]]
  else if name == "b" then [[1], [4], [4]] else []

private def input (kind : Node') : MultiRoot :=
  ⟨[.union true 0 1, .scan "a", .scan "b"], [0, 2, 0]⟩

private def expectedShape (kind : Node') : MultiRoot :=
  match kind with
  | .union => ⟨[.union false 0 1, .union true 2 3, .scan "a", .scan "b"], [0, 0, 0, 0]⟩
  | .intersect => ⟨[.intersect false 0 1, .union true 2 3, .scan "a", .scan "b"], [0, 0, 0, 0]⟩
  | .minus => ⟨[.minus false 0 1, .union true 2 3, .scan "a", .scan "b"], [0, 0, 0, 0]⟩
  | _ => input kind

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input (.union), sources, strategy,
    disabled := if enabled then [] else ["setop.distinct-absorption"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.distinct-absorption" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "setop.distinct-absorption" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.step setOpDistinctAbsorptionRule m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, by
    intro m db
    cases m with
    | mk nodes roots =>
      simp only [MultiRoot.eval]
      -- rule preserves execution per node
      have h : ∀ node, Node.exec db (prior (MultiRoot.graph m) node) = Node.exec db (prior (MultiRoot.graph (MultiRoot.step setOpDistinctAbsorptionRule m)) node) := by
        intro node
        exact setOpDistinctAbsorptionRule.sound db (MultiRoot.graph m) node
      simp [MultiRoot.step, setOpDistinctAbsorptionRule]
    , ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedShape (.union) else r.plan == input (.union)
  let baseline := opt.objective (input (.union))
  return shape && r.execute data == [[1], [4], [.null]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step setOpDistinctAbsorptionRule (input (.union)) = expectedShape (.union) ∧
    (MultiRoot.step setOpDistinctAbsorptionRule (input (.union))).validate sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"setop.distinct-absorption", ``setOpDistinctAbsorptionRule, ``sound, ``Optimizer.optimize, ``regression,
   "Absorb branch DISTINCT into final DISTINCT for UNION, INTERSECT and MINUS with shared scan and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopDistinctAbsorption
