import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownSetop
open DAG Verification

/-- The producer of topic `pred.pushdown-setop`; the descriptor's family is `setop`
    and its registered ID is `setop.filter-pushdown`. -/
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

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := m, sources := twoSources, strategy,
    disabled := if enabled then [] else ["setop.filter-pushdown"] }

/-- Independent reference: the filter applied branch-by-branch, before combining. -/
private def branchWise : Row → Bool :=
  fun r => decide (4 < (r.atCol 0 |> Cell.number?).getD 0)

/-- Independent, explicit expected output for each set-operation shape over `data`. -/
private def expectAll : Table := [[9], [9]]
private def expectDistinct : Table := [[9]]
private def expectIntersect : Table := [[9]]
private def expectMinus : Table := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.filter-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The node-local rewrite: the filter lands on both branches, the set operation
    becomes node `0` of the replacement, and both branch references shift by one. -/
theorem local_rewrite :
    filterThroughSetOp.match? p (.union true 0 1) =
        some [.union true 0 1, .filter p 1, .filter p 1] ∧
    filterThroughSetOp.match? p (.union false 0 1) =
        some [.union false 0 1, .filter p 1, .filter p 1] ∧
    filterThroughSetOp.match? p (.intersect true 0 1) =
        some [.intersect true 0 1, .filter p 1, .filter p 1] ∧
    filterThroughSetOp.match? p (.intersect false 0 1) =
        some [.intersect false 0 1, .filter p 1, .filter p 1] ∧
    filterThroughSetOp.match? p (.minus true 0 1) =
        some [.minus true 0 1, .filter p 1, .filter p 1] ∧
    filterThroughSetOp.match? p (.minus false 0 1) =
        some [.minus false 0 1, .filter p 1, .filter p 1] ∧
    -- near misses: an asymmetric reference and non-set-operation nodes
    filterThroughSetOp.match? p (.union true 0 0) =
        some [.union true 0 1, .filter p 1, .filter p 0] ∧
    filterThroughSetOp.match? p (.scan "lhs") = none ∧
    filterThroughSetOp.match? p (.values [] []) = none := by
  decide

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
  [op, .filter p 2, .filter p 2, .values [] [], .scan "lhs", .scan "rhs"]

/-- All set-operation shapes covered by the same rewrite. -/
private def shapes : List Node :=
  [.union true 0 1, .union false 0 1,
   .intersect true 0 1, .intersect false 0 1,
   .minus true 0 1, .minus false 0 1]

private def pushPass : Pass :=
  filterThroughSetOp.expand.toPass "setop.filter-pushdown"

/-- Independent explicit expectation for the rewritten multi-root plan, per shape. -/
private def expectedPlan (op : Node) : MultiRoot :=
  ⟨pushedGraph op, [0, 4, 0]⟩

private def expected (op : Node) : List Table :=
  match op with
  | .union true .. => [expectAll, data "lhs", expectAll]
  | .union false .. => [expectDistinct, data "lhs", expectDistinct]
  | .intersect true .. => [expectIntersect, data "lhs", expectIntersect]
  | .intersect false .. => [expectIntersect, data "lhs", expectIntersect]
  | .minus true .. => [expectMinus, data "lhs", expectMinus]
  | .minus false .. => [expectMinus, data "lhs", expectMinus]
  | _ => []

private def schema3 : List Schema := [[.number], [.number], [.number]]

/-- The reference branch-by-branch table for a shape, evaluated independently of the
    rewritten plan: `lhs` and `rhs` filtered before being combined. -/
private def branchWiseTable (op : Node) : Table :=
  match op with
  | .union true .. => (data "lhs").filter branchWise ++ (data "rhs").filter branchWise
  | .union false .. =>
    ((data "lhs").filter branchWise ++ (data "rhs").filter branchWise).eraseDups
  | .intersect true .. =>
    matchBag true ((data "lhs").filter branchWise) ((data "rhs").filter branchWise)
  | .intersect false .. =>
    matchBag true ((data "lhs").filter branchWise).eraseDups
      ((data "rhs").filter branchWise).eraseDups
  | .minus true .. =>
    matchBag false ((data "lhs").filter branchWise) ((data "rhs").filter branchWise)
  | .minus false .. =>
    matchBag false ((data "lhs").filter branchWise).eraseDups
      ((data "rhs").filter branchWise).eraseDups
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    (∀ op ∈ shapes,
      MultiRoot.step pushPass (input op) = expectedPlan op ∧
      (MultiRoot.step pushPass (input op)).validate twoSources = some schema3 ∧
      (expectedPlan op).valid = true) ∧
    -- the rewritten plan computes exactly the branch-by-branch reference table
    (∀ op ∈ shapes, (expectedPlan op).eval data = [branchWiseTable op, data "lhs",
      branchWiseTable op]) ∧
    -- and agrees with the untouched input plan on every shape
    (∀ op ∈ shapes, MultiRoot.eval data (expectedPlan op) = MultiRoot.eval data (input op)) ∧
    -- positive boundary: repeated branch reference stays a single shared scan
    (expectedPlan (.union true 0 1)).graph.countP (fun | .scan .. => true | _ => false) = 2 ∧
    -- negative boundary: a filter over a node the rewrite does not accept is untouched
    pushPass.run ⟨[.filter p 0, .scan "lhs"], [0, 1, 0]⟩ =
      ⟨[.filter p 0, .scan "lhs"], [0, 1, 0]⟩ ∧
    MultiRoot.step pushPass ⟨[.filter p 0, .scan "lhs"], [0, 1, 0]⟩ =
      ⟨[.filter p 0, .scan "lhs"], [0, 1, 0]⟩ ∧
    -- empty data: pushing the filter into empty branches keeps the shared scan roots
    (expectedPlan (.union true 0 1)).eval (fun _ => []) =
      [[], [], []] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def isUnion : Node → Bool
  | .union .. => true
  | _ => false

private def check (strategy : Strategy) (enabled : Bool) (op : Node) : Bool := Id.run do
  let base := input op
  let some r := opt.optimize (request base strategy enabled) | return false
  let rewrites := enabled && isUnion op
  let plan := if rewrites then expectedPlan op else base
  let baseline := opt.objective base
  let costOk := if enabled && isUnion op then r.cost < baseline else r.cost == baseline
  return r.plan == plan &&
    r.execute data == expected op &&
    r.plan.validate twoSources == some schema3 &&
    r.plan.valid &&
    costOk

#guard shapes.all fun op => check .exact true op
#guard shapes.all fun op => check (.bounded 1) true op
#guard shapes.all fun op => check (.hep 1) true op
#guard shapes.all fun op => check .exact false op

/- Boundary: a predicate that is false for every row empties every branch while the
   shared scans and the repeated root order survive. -/
#guard Id.run do
  let nonePred : Pred := .gt (.col 0) (.lit 99)
  let g : Graph := [.filter nonePred 0, .union true 0 1, .scan "lhs", .scan "rhs"]
  let m : MultiRoot := ⟨g, [0, 2, 0]⟩
  let some r := opt.optimize
    { plan := m, sources := twoSources, strategy := .exact } | return false
  let pushed : Graph := [.union true 0 1, .filter nonePred 2, .filter nonePred 2,
    .values [] [], .scan "lhs", .scan "rhs"]
  return r.plan == (⟨pushed, [0, 4, 0]⟩ : MultiRoot) &&
    r.execute data == [[], data "lhs", []] &&
    r.plan.validate twoSources == some schema3

/- Boundary: the rewrite is refused when the input plan does not validate, so the
   optimizer returns no result for a mis-typed root offset. -/
#guard (opt.optimize
  { plan := ⟨[.filter p 0, .union true 0 1, .scan "lhs", .scan "rhs"], [0, 2, 9]⟩,
    sources := twoSources, strategy := .exact }).isNone

def evidence : Evidence :=
  ⟨"pred.pushdown-setop", ``filterThroughSetOp, ``sound, ``Optimizer.optimize, ``regression,
   "Filter pushed into every UNION / INTERSECT / EXCEPT branch, preserving the shared scans and the repeated root order for ALL, DISTINCT, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPushdownSetop
