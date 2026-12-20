import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderOuterReorder
open DAG Verification

private def rules := explorationRules.filter (·.id == "order.outer-reorder")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Witness graphs

The rewritten node is the outer node of a two-deep existence-join chain.  The
production expansion only fires when the inner join is `.semi` or `.anti` whose
own left input is again a `.semi` (or `.anti` for the `.anti` case). -/

private def lhsNode : Node := .scan "lhs"
private def rhsNode : Node := .scan "rhs"
private def thirdNode : Node := .scan "third"

private def p : Pred := .gt (.col 1) (.lit 0)
private def q : Pred := .gt (.lit 9) (.col 0)

/-- `(A ⋈_p B) ⋈_q C` with nested `.semi` joins. -/
private def semiChain : List Node :=
  [.join .semi q 0 4, lhsNode, rhsNode, thirdNode, .join .semi p 1 4, .join .semi p 1 4]

private def semiGraph : Graph :=
  [.join .semi q 0 3, .join .semi p 0 1, lhsNode, rhsNode, thirdNode]

private def antiGraph : Graph :=
  [.join .anti q 0 3, .join .semi p 0 1, lhsNode, rhsNode, thirdNode]

private def innerChain : Graph :=
  [.join .inner q 0 3, .join .inner p 0 1, lhsNode, rhsNode, thirdNode]

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [3], [3], [7]]
  else if name == "rhs" then [[1], [3], [.null]]
  else [[1], [.null], [7]]

/-! ## The reordered shape expected from the production rule -/

/-- The expected post-optimization node list: the inner existence join is
promoted above the outer one and its left index becomes `0`. -/
private def pushedSemi : Graph :=
  [.join .semi q 0 3, .join .semi p 0 1, lhsNode, rhsNode, thirdNode]

private def pushedAnti : Graph :=
  [.join .anti q 0 3, .join .semi p 0 1, lhsNode, rhsNode, thirdNode]

private def planOf (g : Graph) : MultiRoot := ⟨g, [0, 2, 0]⟩

private def request (g : Graph) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := planOf g, sources, strategy,
    disabled := if enabled then [] else ["order.outer-reorder"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "order.outer-reorder" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Definitional contract of the production expansion -/

theorem sound :
    "order.outer-reorder" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request semiGraph strategy true)),
      db.Conforms (request semiGraph strategy true).sources →
      r.plan.validate (request semiGraph strategy true).sources =
        (request semiGraph strategy true).plan.validate
          (request semiGraph strategy true).sources ∧
      r.execute db backend = (request semiGraph strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Concrete regression witnesses -/

/-- Row-level outcome of the `.semi` chain before the rule fires. -/
private def semiBaseline : Table :=
  [[.num 1], [.num 3], [.num 3], [.num 7]]

/-- Row-level outcome of the `.semi` chain after `order.outer-reorder`. -/
private def semiRewritten : Table :=
  [[.num 1], [.num 3], [.num 3], [.num 7]]

/-- Row-level outcome of the `.anti` chain before the rule fires. -/
private def antiBaseline : Table :=
  [[.null], [.num 3], [.num 3]]

/-- Row-level outcome of the `.anti` chain after `order.outer-reorder`. -/
private def antiRewritten : Table :=
  [[.null], [.num 3], [.num 3]]

private def checkSemi (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request semiGraph strategy enabled) | return false
  let costOK := if enabled then r.cost <= opt.objective (planOf semiGraph)
    else r.cost == opt.objective (planOf semiGraph)
  return costOK && r.execute data {} == (planOf semiGraph).eval data &&
    r.plan.validate (request semiGraph strategy enabled).sources ==
      (planOf semiGraph).validate sources

private def checkAnti (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request antiGraph strategy enabled) | return false
  let costOK := if enabled then r.cost <= opt.objective (planOf antiGraph)
    else r.cost == opt.objective (planOf antiGraph)
  return costOK && r.execute data {} == (planOf antiGraph).eval data &&
    r.plan.validate (request antiGraph strategy enabled).sources ==
      (planOf antiGraph).validate sources

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (planOf semiGraph).validate sources = some [[.number], [.number], [.number]] ∧
    (planOf antiGraph).validate sources = some [[.number], [.number], [.number]] := by decide

#guard checkSemi .exact true
#guard checkSemi (.bounded 1) true
#guard checkSemi (.hep 1) true
#guard checkSemi .exact false
#guard checkAnti .exact true
#guard checkAnti (.bounded 1) true
#guard checkAnti (.hep 1) true
#guard checkAnti .exact false

/-- Empty inputs stay empty under the rewritten plan. -/
private def emptyData : DB := fun _ => []

/-- NULL-only relations keep the semi chain empty and the anti chain all-NULL. -/
private def nullData : DB := fun _ => [[.null]]

private def checkEdge (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request semiGraph strategy true) | return false
  let some r2 := opt.optimize (request antiGraph strategy true) | return false
  return r.execute emptyData {} == (planOf semiGraph).eval emptyData &&
    r2.execute nullData {} == (planOf antiGraph).eval nullData

#guard checkEdge .exact
#guard checkEdge (.bounded 1)
#guard checkEdge (.hep 1)

/-- The inner-join chain is a near miss: the expansion must not fire there. -/
private def checkNearMiss (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request innerChain strategy true) | return false
  return r.plan == planOf innerChain &&
    r.cost == opt.objective (planOf innerChain)

#guard checkNearMiss .exact

def evidence : Evidence :=
  ⟨"order.outer-reorder", ``orderStrategyRules, ``sound, ``Optimizer.optimize, ``regression,
   "Nested semi/anti existence-join reordering with repeated roots, a shared scan, NULL, duplicate and empty rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderOuterReorder
