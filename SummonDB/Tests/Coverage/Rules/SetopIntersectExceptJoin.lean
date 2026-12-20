import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopIntersectExceptJoin
open DAG Verification

private def rules := explorationRules.filter (·.id == "setop.intersect-except-join")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "lhs" || name == "rhs" then some [.number, .number] else none

private def data : DB := fun name =>
  if name == "lhs" then [[1, 2], [.null, .null], [4, 5], [4, 5], [7, 8]]
  else if name == "rhs" then [[4, 5], [.null, .null], [9, 9]]
  else []

private def input (kind : SetOpKind) : MultiRoot :=
  ⟨[.intersect false 0 1] , [0]⟩ |> fun _ =>
  ⟨[if kind == .intersect then .intersect false 0 1 else .minus false 0 1,
      .scan "lhs", .scan "rhs"], [0, 1, 0]⟩

private def expectedSchema : Schema := [.number, .number]

private def expectedPlan (kind : SetOpKind) : MultiRoot :=
  ⟨[.aggregate {keys := [.col 0, .col 1], sets := some [[0, 1]], calls := []} 0,
      .join (if kind == .intersect then .semi else .anti) (.and (.eq (.col 0) (.col 0)) (.eq (.col 1) (.col 1)))
        0 1,
      .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def expectedRows (kind : SetOpKind) : Table :=
  if kind == .intersect then [[.null, .null], [4, 5]] else [[1, 2], [7, 8]]

private def request (kind : SetOpKind) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input kind, sources, strategy,
    disabled := if enabled then [] else ["setop.intersect-except-join"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "setop.intersect-except-join" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "setop.intersect-except-join" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (setJoinRule.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input .intersect |>.validate (request strategy true).sources ∧
      r.execute db backend = input .intersect |>.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => setJoinRule.sound db _ m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) (kind : SetOpKind) : Bool := Id.run do
  let some r := opt.optimize (request kind strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan kind else r.plan == input kind
  let base := opt.objective (input kind)
  let costOK := if enabled then r.cost < base else r.cost == base
  return shape && costOK &&
    r.execute data == [expectedRows kind, data "lhs", data "rhs"] &&
    r.plan.validate sources == some [expectedSchema, [.number, .number], [.number, .number]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step setJoinRule (input .intersect) = expectedPlan .intersect ∧
    MultiRoot.step setJoinRule (input .minus) = expectedPlan .minus ∧
    (MultiRoot.step setJoinRule (input .intersect)).validate sources =
      some [expectedSchema, [.number, .number], [.number, .number]] ∧
    (MultiRoot.step setJoinRule (input .minus)).validate sources =
      some [expectedSchema, [.number, .number], [.number, .number]] := by decide

#guard check .exact true .intersect
#guard check (.bounded 1) true .intersect
#guard check (.hep 1) true .intersect
#guard check .exact false .intersect
#guard check .exact true .minus
#guard check (.bounded 1) true .minus
#guard check (.hep 1) true .minus
#guard check .exact false .minus

#guard refutes "setop.intersect-except-join"
  [.intersect true 0 1, .values [.number, .number] [[1, 2], [1, 2]], .values [.number, .number] [[1, 2]]]
#guard refutes "setop.intersect-except-join"
  [.minus true 0 1, .values [.number, .number] [[1, 2], [1, 2]], .values [.number, .number] [[1, 2]]]

def evidence : Evidence :=
  ⟨"setop.intersect-except-join", ``setJoinRule, ``sound, ``Optimizer.optimize, ``regression,
   "DISTINCT INTERSECT and EXCEPT over null-safe full-row membership with repeated shared scans, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopIntersectExceptJoin
