import SummonDB.Optimizer
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopUnionStreaming
open DAG Verification

private def rules := explorationRules.filter (·.id == "setop.union-streaming")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def pred : Pred := .gt (.col 0) (.lit 0)
private def calcNode : Node := .calc pred [.col 0] 0

private def input : MultiRoot :=
  ⟨[calcNode, .union true 0 0, .scan "nums"], [0]⟩

private def pushed : Graph :=
  [.union true 0 1, calcNode, calcNode]

private def expected : MultiRoot := ⟨pushed, [0]⟩

private def data : DB := fun name =>
  if name == "nums" then [[1], [.null], [3], [3]] else [[2], [-1], [2]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["setop.union-streaming"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.union-streaming" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.union-streaming" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (streamUnionCalc.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => streamUnionCalc.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem nearMiss :
    streamUnionCalc.apply input 0 = .keep calcNode ∧
    (MultiRoot.step streamUnionCalc input).roots = [0] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows : Table := [[1], [2], [3], [3]]
  let schemaOK :=
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]]
  return shape && costOK && schemaOK &&
    r.execute data ⟨fun _ _ => some [] , fun _ _ => some []⟩ == [rows, rows, rows]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step streamUnionCalc input = expected ∧
    (MultiRoot.step streamUnionCalc input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard streamUnionCalc.apply ⟨[.union false 0 0, .scan "nums"], [0]⟩ 0 == .keep (.union false 0 0)

def evidence : Evidence :=
  ⟨"setop.union-streaming", ``streamUnionCalc, ``sound, ``Optimizer.optimize, ``regression,
   "UNION ALL streaming over a calculated predicate with NULL, duplicate and empty rows plus a UNION DISTINCT near miss"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopUnionStreaming
