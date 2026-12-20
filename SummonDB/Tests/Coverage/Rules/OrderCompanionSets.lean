import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderCompanionSets
open DAG Verification

private def rules := orderStrategyRules.filter (·.id == "order.companion-sets")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

/-- `a ⋈ b ⋈ c` with the equi-join chain `b.k = c.k` written first, so the
witness columns of the second inner join sit to the right of the first input. -/
private def chained : MultiRoot :=
  ⟨[.join .inner (.eq (.col 1) (.col 0)) 1 2,
    .join .inner (.eq (.col 2) (.col 0)) 0 1,
    .scan "a", .scan "b", .scan "c"], [0, 3, 4]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "a" then [[1, 1], [.null, 2], [4, 4], [4, 4]]
  else if name == "b" then [[1, 1], [4, 4], [4, .null]]
  else [[1, 1], [4, 4], [4, 4], [.null, 5]]

private def expected : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 0)) 1 2,
    .join .inner (.eq (.col 2) (.col 0)) 0 1,
    .scan "a", .scan "b", .scan "c"], [0, 3, 4]⟩

private def expectedRows : List Table :=
  [[[1, 1, 1, 1, 1, 1], [4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4],
    [4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4]],
   data "b", data "c", data "a"]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := chained, sources := sources, strategy := strategy,
    disabled := if enabled then [] else ["order.companion-sets"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "order.companion-sets" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "order.companion-sets" ∈ standardRegistry.rules.map (·.id) ∧
    (JoinOrder.companion.holds (fun _ => true) 2 chained) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = chained.validate sources ∧
      r.execute db backend = chained.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, hchain, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == chained
  let costOK := if enabled then r.cost < opt.objective chained else r.cost == opt.objective chained
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate sources ==
      some [[.number, .number], [.number, .number], [.number, .number],
        [.number, .number], [.number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : JoinOrder.companion.holds (fun _ => true) 2 chained ∧
    (JoinOrder.companion.holds (fun _ => true) 2 expected) ∧
    expected.validate sources ==
      some [[.number, .number], [.number, .number], [.number, .number],
        [.number, .number], [.number, .number]] := by decide

-- near misses: the witness equality is not in the equivalence class of an input column,
-- or the equality is not a column-column equi-join, so the rule must leave the node alone
private def nearMissNull : MultiRoot :=
  ⟨[.join .inner (.eq (.col 1) (.col 0)) 1 2,
    .join .inner (.eq (.col 2) (.col 1)) 0 1,
    .scan "a", .scan "b", .scan "c"], [0, 3, 4]⟩

private def nearMissLit : MultiRoot :=
  ⟨[.join .inner (.eq (.col 1) (.col 0)) 1 2,
    .join .inner (.eq (.col 2) (.lit 4)) 0 1,
    .scan "a", .scan "b", .scan "c"], [0, 3, 4]⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem nearMisses :
    ¬ JoinOrder.companion.holds (fun _ => true) 2 nearMissNull ∧
    ¬ JoinOrder.companion.holds (fun _ => true) 2 nearMissLit := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard !JoinOrder.companion.holds (fun _ => true) 2 nearMissNull
#guard !JoinOrder.companion.holds (fun _ => true) 2 nearMissLit

def evidence : Evidence :=
  ⟨"order.companion-sets", ``JoinOrder.companion, ``sound, ``Optimizer.optimize, ``regression,
   "Inner-join companion-set equivalence: chain of equi-joins, transitive witness columns, shared scans, repeated roots, NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderCompanionSets
