import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortLimitPushdown
open DAG Verification

private def rules := explorationRules.filter (·.id == "sort.limit-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def lhs : Node := .scan "lhs"
private def rhs : Node := .scan "rhs"

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [1], [7], [4]]
  else [[2], [.null], [9], [2], [6]]

/-- Offset 1 and fetch 2 over ordered UNION ALL. Each branch is bounded by 1 + 2 = 3. -/
private def input : MultiRoot :=
  ⟨[.sort [] 1 (some 2) 0, .union true 1 2, lhs, rhs], [0, 3, 0]⟩

private def pushed : Graph :=
  [ .sort [] 1 (some 2) 0
  , .union true 0 1
  , .sort [] 0 (some 3) 3
  , .scan "lhs"
  , .scan "rhs" ]

private def expected : MultiRoot := ⟨pushed, [0, 3, 0]⟩

private def expectedRows : Table := [[1], [4]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["sort.limit-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "sort.limit-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "sort.limit-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (sortLimitPushdownRule.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => sortLimitPushdownRule.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def nearMisses : List MultiRoot :=
  [ ⟨[.sort [⟨0, false, false⟩] 1 (some 2) 0, .union true 1 2, lhs, rhs], [0, 3, 0]⟩,
    ⟨[.sort [] 1 (some 2) 0, .union false 1 2, lhs, rhs], [0, 3, 0]⟩,
    ⟨[.sort [] 1 none 0, .union true 1 2, lhs, rhs], [0, 3, 0]⟩ ]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem transformation :
    MultiRoot.step sortLimitPushdownRule input == expected = true ∧
    nearMisses.all (fun m => MultiRoot.step sortLimitPushdownRule m == m) = true := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let q := request strategy enabled
  let some r := opt.optimize q | return false
  let baseline := opt.objective input
  let plan := if enabled then expected else input
  return r.plan == plan &&
    r.execute data == [if enabled then expectedRows else [[1], [1], [7], [4]]] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"sort.limit-pushdown", ``sortLimitPushdownRule, ``sound, ``Optimizer.optimize, ``transformation,
   "Bounded ordered UNION ALL limit/offset pushdown with deterministic row validation and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortLimitPushdown
