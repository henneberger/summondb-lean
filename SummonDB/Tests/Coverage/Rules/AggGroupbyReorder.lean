import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggGroupbyReorder
open DAG Verification

private def rules := explorationRules.filter (·.id == "agg.groupby-reorder")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun _ => [[1, 7], [2, 7], [1, 7], [.null, 7], [2, .null]]

private def spec : AggregateSpec :=
  { keys := [.col 0, .col 1], calls := [{fn := .count}] }

private def sortedSpec : AggregateSpec :=
  { keys := [.col 1, .col 0], calls := [{fn := .count}] }

private def input : MultiRoot :=
  ⟨[.aggregate spec 0, .sort [{col := 1}, {col := 0}] 0 none 0, .scan "orders"], [0, 2, 0]⟩

private def pushed : MultiRoot :=
  ⟨[.project [.col 1, .col 0] 0,
    .aggregate sortedSpec 0,
    .sort [{col := 1}, {col := 0}] 0 none 0,
    .scan "orders"], [0, 3, 0]⟩

private def expected : MultiRoot :=
  ⟨[.project [.col 1, .col 0] 0, .aggregate sortedSpec 0, .scan "orders"], [0, 2, 0]⟩

private def inputSchema : Schema := [.number, .number, .number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.groupby-reorder"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.groupby-reorder" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.groupby-reorder" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (rekeyRule true).toPass "pass" |>.run m |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (rekeyRule true).sound db (fun _ _ => rfl) m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem rekey_shape :
    spec.canRekey (DAG.orderedKeys spec (summed? ∅)) = true ∧
    (rekeyRule true).toPass "pass" |>.run input = pushed := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [input.eval data 0, input.eval data 0, data "orders"] &&
    r.plan.validate (request strategy enabled).sources ==
      some [inputSchema, inputSchema, [.number, .number]] &&
    r.execute data backendSound == r.execute data backendSound

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step (rekeyRule true |>.toStep?) input = pushed := by
  exact rekey_shape.2

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard
  spec.canRekey [.col 0, .col 1] = true ∧
  spec.canRekey [.col 1, .col 0] = true ∧
  input.validate sources = some [inputSchema, inputSchema, [.number, .number]] ∧
  pushed.validate sources = some [inputSchema, inputSchema, [.number, .number]]

def evidence : Evidence :=
  ⟨"agg.groupby-reorder", ``rekeyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Rekey grouping on a sorted input while restoring the original grouped output order"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggGroupbyReorder
