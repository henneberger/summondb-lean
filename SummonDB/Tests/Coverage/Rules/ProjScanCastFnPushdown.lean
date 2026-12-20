import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `proj.scan-cast-fn-pushdown` — scan-level type-cast & scalar-function pushdown

-- GAP: `proj.scan-cast-fn-pushdown` is not a registered rule ID in production
-- (`standardRules` contains no such node-local rewrite, and `Node` has no scan-level
-- projection/cast payload). The closest real production primitive for pushing a
-- scalar cast/function expression that only reads one scan column is the certified
-- rule `proj.expr-pushdown` (`PushExprTopicRule` / `pushExprExpansion`), which moves a
-- nontrivial computed expression (`map(fn)`, `cast`) below a join into the operator
-- adjacent to the scan so the raw column is never materialised to the output. This
-- module therefore tests that real rule only, and omits `Evidence` for the
-- unimplemented scan-reader scope.
-/

namespace SummonDB.Tests.Coverage.ProjScanCastFnPushdown
open DAG Verification

/-- The only real registered projection rule that pushes a single-column cast / scalar
function expression down toward the scan. -/
private def rules := standardRegistry.rules.filter
  (fun r => r.id == "proj.expr-pushdown" && r.family == "projection")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Cast of one column: `CAST(col 1 AS number)`. -/
private def castN : Expr := .call (.cast .number) (.col 1) (.lit .null)

/-- Scalar function of one column: `affine(2·col 1 + 3)`. -/
private def fnN : Expr := .call (.affine 2 3) (.col 1) (.lit .null)

/-- A left-only computed expression over a two-column left input. -/
private def projected : MultiRoot :=
  ⟨[.project [.col 0, castN] 0,
    .join .inner (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [], .values [.number, .number] []], [0, 2, 0]⟩

/-- The pushed form: the cast is evaluated by a projection directly above the left scan
input, and the outer projection restores the output slot. -/
private def pushed : MultiRoot :=
  ⟨[.project [.col 0, .col 2] 0,
    .join .inner (.eq (.col 0) (.col 3)) 1 2,
    .project [.col 0, .col 1, castN] 0,
    .values [.number, .number] [], .values [.number, .number] []], [0, 3, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

/-- Left column 1 carries NULLs and duplicates; right rows repeat keys. -/
private def data : DB := fun name =>
  if name == "s" then [[1, 10], [1, 10], [.null, .null], [4, 20], [4, 20], [7, .null]]
  else []

private def expected : Table := [[1, 10], [1, 10], [4, 20], [4, 20]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := projected) :
    OptimizationRequest :=
  { plan := plan, sources, strategy,
    disabled := if enabled then [] else ["proj.expr-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "proj.expr-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registered rule really is the expansion that performs the push, with the exact
descriptor recorded in the catalog. -/
theorem rule_is_pushExpr :
    PushExprTopicRule.id = "proj.expr-pushdown" ∧
    PushExprTopicRule.family = "projection" ∧
    PushExprTopicRule.phases = [.explore] ∧
    PushExprTopicRule.priority = 45 := by decide

theorem sound :
    "proj.expr-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((pushExprExpansion.toPass "proj.expr-pushdown").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (projected.validate (request strategy true).sources) ∧
      r.execute db backend = projected.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (pushExprExpansion.toPass "proj.expr-pushdown").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent expected tables and schemas -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The rewritten plan has the exact pushed shape and a well-typed, unchanged schema. -/
theorem rewritten_shape :
    MultiRoot.step (pushExprExpansion.toPass "proj.expr-pushdown") projected =
        ⟨pushed.graph, projected.roots⟩ ∧
    (MultiRoot.step (pushExprExpansion.toPass "proj.expr-pushdown") projected)
        .validate sources = some [[.number, .number], [.number, .number], [.number, .number]] := by
  decide

/-- Explicit evaluation tables for the plan, the pushed form, and the disabled baseline. -/
theorem explicit_tables :
    projected.eval data =
        [[[1, 10]], [[1, 10]], [[1, 10]], [[4, 20]], [[4, 20]]] ∧
    ⟨pushed.graph, projected.roots⟩.eval data =
        [[[1, 10], [4, 20]], [[1, 10], [4, 20]]] ∧
    (projected.eval data).length = 5 := by decide

/-! ## Guarded optimizer selection across strategies -/

private def table (strategy : Strategy) (enabled : Bool) (plan : MultiRoot)
    (want : MultiRoot) (wantExec : Table) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled plan) | return false
  let shape := if enabled then r.plan == want else r.plan == plan
  let costOK := if enabled then r.cost < opt.objective plan else r.cost == opt.objective plan
  return shape && costOK && r.execute data == wantExec &&
    r.plan.validate (request strategy enabled plan).sources ==
      some [[.number, .number], [.number, .number], [.number, .number]] &&
    r.sound data == true

-- Enabled: the cast is pushed immediately above the left scan input.
#guard table .exact true projected ⟨pushed.graph, projected.roots⟩ [[1, 10], [4, 20]]
#guard table (.bounded 1) true projected ⟨pushed.graph, projected.roots⟩ [[1, 10], [4, 20]]
#guard table (.hep 1) true projected ⟨pushed.graph, projected.roots⟩ [[1, 10], [4, 20]]

-- Disabled: the rule is isolated away and the cast stays above the join, so the
-- un-pushed plan materialises the widened intermediate.
#guard table .exact false projected projected [[1, 10], [1, 10], [4, 20], [4, 20]]

-- The pushed plan is already optimal: no further offer changes it.
#guard table .exact true ⟨pushed.graph, projected.roots⟩ ⟨pushed.graph, projected.roots⟩
    [[1, 10], [4, 20]]

/-! ## Near misses and boundaries -/

-- The cast on column 1 is left-only, but column 0's projection is trivial, so the
-- guard has exactly one nontrivial expression to push.
#guard pushableComputed? 2 [.col 0, castN] = some ([castN], [.col 0, .col 2])

-- Trivial expressions only: nothing to push, so the guard declines.
#guard pushableComputed? 2 [.col 0, .col 1] = none

-- A right-only expression is not left-pushable.
#guard pushableComputed? 2 [.call (.affine 2 3) (.col 3) (.lit .null)] = none

-- An expression that reads past the left width is rejected by the guard.
#guard pushableComputed? 1 [castN] = none

-- A nontrivial expression that reads no column still counts (constant function).
#guard pushableComputed? 2 [fnN] = some ([fnN], [.col 2])

/-- A negative boundary: a plan whose sole cast reads the join's *right* column is not
pushed to the left, so the optimizer leaves the original plan in place. -/
private def rightOnly : MultiRoot :=
  ⟨[.project [.col 0, .call (.affine 2 3) (.col 3) (.lit .null)] 0,
    .join .inner (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [], .values [.number, .number] []], [0, 2, 0]⟩

#guard Id.run do
  let some r := opt.optimize (request .exact true rightOnly) | return false
  return r.plan == rightOnly && r.cost == opt.objective rightOnly

theorem negative_boundary :
    pushableComputed? 2 [.col 1, .call (.affine 2 3) (.col 3) (.lit .null)] = none ∧
    pushableComputed? 2 [.col 0, .col 1] = none := by decide

/-! ## Empty data and schema preservation -/

private def emptyData : DB := fun _ => []

#guard table .exact true projected ⟨pushed.graph, projected.roots⟩ []
  && (projected.eval emptyData).length == 0
  && (⟨pushed.graph, projected.roots⟩.eval emptyData).length == 0

/-- The rule preserves root count and order, including a duplicated root, on an
otherwise empty input relation. -/
private def duplicateRoots : MultiRoot :=
  ⟨[.project [.col 0, castN] 0,
    .join .inner (.eq (.col 0) (.col 2)) 0 1,
    .values [.number, .number] [], .values [.number, .number] []], [0, 0, 2, 0]⟩

#guard Id.run do
  let stepped := MultiRoot.step (pushExprExpansion.toPass "proj.expr-pushdown") duplicateRoots
  return stepped.roots.length == 4 &&
    stepped.roots == duplicateRoots.roots.map fun i =>
      i + (stepped.graph.length - duplicateRoots.graph.length) &&
    stepped.eval data == duplicateRoots.eval data &&
    stepped.eval emptyData == duplicateRoots.eval emptyData

end SummonDB.Tests.Coverage.ProjScanCastFnPushdown
