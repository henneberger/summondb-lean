import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownSetop
open DAG Verification

private def rules := setOpCandidateRules.filter (·.id == "setop.filter-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def twoSources : Schemas := fun name =>
  if name == "lhs" then some [.number]
  else if name == "rhs" then some [.number]
  else none

private def data : DB := fun name =>
  if name == "lhs" then [[1], [1], [.null], [4], [4], [9]]
  else [[2], [2], [4], [.null], [9]]

private def p : Pred := .gt (.col 0) (.lit 4)

private def input (op : Node) : MultiRoot :=
  ⟨[.filter p 0, op, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources := twoSources, strategy,
    disabled := if enabled then [] else ["setop.filter-pushdown"] }

private def separated (keep : Row → Bool) (a b : Table) : Table :=
  a.filter keep ++ b.filter keep

private def keep : Row → Bool := fun r => decide (4 < (r.atCol 0 |> Cell.number?).getD 0)

private def expectAll : Table := [[9], [9]]
private def expectDistinct : Table := [[9]]
private def expectIntersect : Table := [[9]]
private def expectMinus : Table := [[9]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.filter-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxHeartbeats 4000000 in
theorem sound :
    "setop.filter-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (n : Node) (out : Graph), filterThroughSetOp.match? p n = some out →
      ∀ (db : DB) (g : Graph),
        eval db (out ++ g) = (n.exec db (read (tables db g))).filter (test p)) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((filterThroughSetOp.expand.toPass "setop.filter-pushdown").run m) =
        MultiRoot.eval db m) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, filterThroughSetOp.sound,
    fun m db => MultiRoot.rebuild_correct filterThroughSetOp.expand none db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The filter is pushed into both branches, keeping the scan shared. -/
private def pushedGraph (op : Node) : Graph :=
  [.filter p 3, .filter p 2, op, .scan "lhs", .scan "rhs"]

/-- All set-operation shapes covered by the same rewrite. -/
private def shapes : List Node :=
  [.union true 0 1, .union false 0 1,
   .intersect true 0 1, .intersect false 0 1,
   .minus true 0 1, .minus false 0 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem regression :
    ∀ op ∈ shapes,
      MultiRoot.step (filterThroughSetOp.expand.toPass "setop.filter-pushdown") (input op) =
        ⟨pushedGraph op, [0, 4, 0]⟩ ∧
      (MultiRoot.step (filterThroughSetOp.expand.toPass "setop.filter-pushdown")
          (input op)).validate twoSources = some [[.number], [.number], [.number]] := by
  intro op hop
  refine ⟨?_, ?_⟩ <;> revert hop <;> cases op <;> decide

private def expected (op : Node) : List Table :=
  match op with
  | .union true .. => [expectAll, data "lhs", expectAll]
  | .union false .. => [expectDistinct, data "lhs", expectDistinct]
  | .intersect true .. => [expectIntersect, data "lhs", expectIntersect]
  | .intersect false .. => [expectIntersect, data "lhs", expectIntersect]
  | .minus true .. => [expectMinus, data "lhs", expectMinus]
  | .minus false .. => [expectMinus, data "lhs", expectMinus]
  | _ => []

private def check (strategy : Strategy) (enabled : Bool) (op : Node) : Bool := Id.run do
  let base := input op
  let some r := opt.optimize (request base strategy enabled) | return false
  let plan := if enabled then ⟨pushedGraph op, [0, 4, 0]⟩ else base
  let baseline := opt.objective base
  return r.plan == plan &&
    r.execute data == expected op &&
    r.plan.validate twoSources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

end SummonDB.Tests.Coverage.PredPushdownSetop
