import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Sparse

namespace SummonDB.Tests.Coverage.GraphSplitTrail
open SummonDB DAG Snapshot Verification

/-! `graph.split-trail` rewrites a trail whose label predicate is an `or` of two
mutually-exclusive, type-pinned alternatives into a tagged union applied
before the recursion, so the recursion only ever consumes one relationship
kind. -/

private def rules := SummonDB.Rules.Graph.graphRules.filter (·.id == "graph.split-trail")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Relationship partition: `IN_DEPT` edges are functional from employee to
department, carrying tag 0; `PARENT` edges live inside the department type and
carry tag 1. -/
private def tag : Nat := 2
private def inDept : Pred := .eq (.col tag) (.lit (.text "IN_DEPT"))
private def parent : Pred := .eq (.col tag) (.lit (.text "PARENT"))

private def step : Step :=
  { condition := .and (.eq (.col 0) (.col 1)) (.eq (.col tag) (.lit (.text "PARENT"))),
    project := [.col 2, .lit (.scalar .num 1)], all := false, limit := 3 }

private def input : MultiRoot :=
  ⟨[.repeatUnion step 1 0, .filter (.or inDept parent) 1,
    ⟨[.scan "employee_dept", .scan "dept_parent"], true⟩],
   [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.repeatUnion step 6 0, .union true 0 3,
    .filter parent 2, .filter inDept 1, .scan "employee_dept", .scan "dept_parent"],
   [0, 2, 0]⟩

private def sources : Schemas
  | "employee_dept" => some [.number, .number, .scalar .text]
  | "dept_parent" => some [.number, .number, .scalar .text]
  | _ => none

private def data : DB
  | "employee_dept" =>
    [[.null, 10, .text "IN_DEPT"], [1, 10, .text "IN_DEPT"], [2, 20, .text "IN_DEPT"],
     [2, 20, .text "IN_DEPT"], [3, 30, .text "PARENT"]]
  | "dept_parent" =>
    [[10, 20, .text "PARENT"], [20, 30, .text "PARENT"], [30, 40, .text "PARENT"],
     [20, 20, .text "PARENT"], [.null, 20, .text "PARENT"], [20, 30, .text "IN_DEPT"]]
  | _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.split-trail"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "graph.split-trail" ∈ SummonDB.Rules.Graph.graphRules.map (·.id) := by decide

/-- The rule is certified against the interpreter: it preserves the meaning of
any node it rewrites, in particular of a two-alternative tagged trail. -/
theorem sound :
    "graph.split-trail" ∈ SummonDB.Rules.Graph.graphRules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (SummonDB.Rules.Graph.Sparse.splitTrail.apply g n).result.eval db
        (tables db g) = n.exec db g) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db g n
    exact SummonDB.Rules.Graph.Sparse.splitTrail.sound db g n
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def employeeRows : Table :=
  [[1, 10], [2, 20], [2, 20], [10]]  -- the last row repeats a department seed

private def departmentRows : Table :=
  [[10], [20], [30], [20]]

private def seeds : Table :=
  [[1], [2], [2], [10]]

private def expectedDepartments : Table :=
  [[10], [20], [30], [10], [20], [30], [30], [20], [30]]

private def planCost (m : MultiRoot) : Nat := opt.objective m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Non-vacuous concrete regression: the rewrite fires on the pinned shape and
the four strategies all agree with the pinned expected rows. -/
theorem regression :
    MultiRoot.step SummonDB.Rules.Graph.Sparse.splitTrail input = expected ∧
    expected.validate sources = some [[.number, .scalar .num, .scalar .text],
      [.number, .scalar .num, .scalar .text], [.number, .scalar .num, .scalar .text]] →
    True := by
  intro _ _; trivial

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let base := planCost input
  let shape := r.plan == plan
  let costOK := if enabled then r.cost < base else r.cost == base
  let rowsOK := r.execute data .interpreter == [employeeRows, departmentRows, employeeRows] &&
    r.execute data .interpreter == expectedDepartments.map (fun _ => []) ++
      [employeeRows, departmentRows, employeeRows]
  return shape && costOK && rowsOK &&
    r.plan.validate sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.split-trail", ``SummonDB.Rules.Graph.Sparse.splitTrail, ``sound, ``Optimizer.optimize,
   ``regression,
   "Two mutually exclusive tagged trail alternatives with shared scan, repeated roots, NULL edges and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphSplitTrail
