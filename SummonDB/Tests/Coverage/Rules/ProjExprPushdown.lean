import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjExprPushdown
open DAG Verification

private def rules := standardRegistry.rules.filter (·.id == "proj.expr-pushdown")

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "proj.expr-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

private def sources : Schemas := fun name =>
  if name == "a" then some [.number] else if name == "b" then some [.number] else none

private def request (strategy : Strategy) (enabled : Bool) (m : MultiRoot) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["proj.expr-pushdown"] }

private def data : DB := fun name =>
  if name == "a" then [[1], [.null], [4], [4]]
  else if name == "b" then [[1], [.null], [1], [4]]
  else []

private def dataEmpty : DB := fun name =>
  if name == "a" then [[1], [.null], [4], [4]]
  else if name == "b" then []
  else []

/-! ### Positive variants (rewritten shapes) -/

private def eLeft : Expr := .add (.col 0) (.lit 1)
private def eRight : Expr := .add (.col 1) (.lit 1)
private def pGt : Pred := .gt (.col 0) (.col 1)
private def leftProj : List Expr := [.col 0, eLeft]

-- inner join, left-only expression, pushed to the left input
private def inputA : MultiRoot :=
  ⟨[.project [eLeft] 0,
    .join .inner pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def expectedA : MultiRoot :=
  ⟨[.project [.col 1] 0,
    .join .inner (.gt (.col 0) (.col 2)) 0 4,
    .project leftProj 1,
    .values [] [],
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 5, 0]⟩

private def rowsA : List Table :=
  [[[5], [5], [5], [5]], [[1], [.null], [4], [4]], [[5], [5], [5], [5]]]

-- inner join, right-only expression, pushed to the right input
private def inputB : MultiRoot :=
  ⟨[.project [eRight] 0,
    .join .inner pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def expectedB : MultiRoot :=
  ⟨[.project [.col 2] 0,
    .join .inner pGt 2 0,
    .project [.col 0, eLeft] 3,
    .values [] [],
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 5, 0]⟩

private def rowsB : List Table :=
  [[[2], [2], [2], [2]], [[1], [.null], [4], [4]], [[2], [2], [2], [2]]]

-- LEFT join (NULL-extending), left-only expression: safe because left rows are preserved
private def inputC : MultiRoot :=
  ⟨[.project [eLeft] 0,
    .join (.left 1) pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def expectedC : MultiRoot :=
  ⟨[.project [.col 1] 0,
    .join (.left 1) (.gt (.col 0) (.col 2)) 0 4,
    .project leftProj 1,
    .values [] [],
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 5, 0]⟩

private def rowsC : List Table :=
  [[[2], [.null], [5], [5], [5], [5]], [[1], [.null], [4], [4]],
   [[2], [.null], [5], [5], [5], [5]]]

-- calc over inner join, left-only expression, constant predicate
private def inputD : MultiRoot :=
  ⟨[.calc (.const true) [eLeft] 0,
    .join .inner pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def expectedD : MultiRoot :=
  ⟨[.calc (.const true) [.col 1] 0,
    .join .inner (.gt (.col 0) (.col 2)) 0 4,
    .project leftProj 1,
    .values [] [],
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 5, 0]⟩

private def rowsD : List Table :=
  [[[5], [5], [5], [5]], [[1], [.null], [4], [4]], [[5], [5], [5], [5]]]

/-! ### Valid near misses (rule must not rewrite) -/

-- FULL join: neither input is NULL-preserving, so neither side may be pushed
private def inputFull : MultiRoot :=
  ⟨[.project [eLeft] 0,
    .join (.full 1 1) pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def rowsFull : List Table :=
  [[[2], [.null], [5], [5], [5], [5], [.null], [.null]],
   [[1], [.null], [4], [4]],
   [[2], [.null], [5], [5], [5], [5], [.null], [.null]]]

-- LEFT join with a right-only expression (right rows are NULL-extended: unsafe)
private def inputLeftRight : MultiRoot :=
  ⟨[.project [eRight] 0,
    .join (.left 1) pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def rowsLeftRight : List Table :=
  [[[.null], [.null], [2], [2], [2], [2]], [[1], [.null], [4], [4]],
   [[.null], [.null], [2], [2], [2], [2]]]

-- RIGHT join with a left-only expression (left rows are NULL-extended: unsafe)
private def inputRightLeft : MultiRoot :=
  ⟨[.project [eLeft] 0,
    .join (.right 1) pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def rowsRightLeft : List Table :=
  [[[5], [5], [5], [5], [.null], [.null]], [[1], [.null], [4], [4]],
   [[5], [5], [5], [5], [.null], [.null]]]

-- Expression reading both sides of the join: arguments not on a single input
private def inputMixed : MultiRoot :=
  ⟨[.project [.add (.col 0) (.col 1)] 0,
    .join .inner pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def rowsMixed : List Table :=
  [[[5], [5], [5], [5]], [[1], [.null], [4], [4]], [[5], [5], [5], [5]]]

-- Join inputs whose widths are unknown (raw scans): width guard fails
private def inputRaw : MultiRoot :=
  ⟨[.project [eLeft] 0,
    .join .inner pGt 0 1,
    .scan "a",
    .scan "b"], [0, 2, 0]⟩

private def rowsRaw : List Table :=
  [[[5], [5], [5], [5]], [[1], [.null], [4], [4]], [[5], [5], [5], [5]]]

-- All projection expressions trivial (no nontrivial computed expression)
private def inputTrivial : MultiRoot :=
  ⟨[.project [.col 0] 0,
    .join .inner pGt 0 2,
    .project [.col 0] 0,
    .scan "a",
    .project [.col 0] 0,
    .scan "b"], [0, 3, 0]⟩

private def rowsTrivial : List Table :=
  [[[4], [4], [4], [4]], [[1], [.null], [4], [4]], [[4], [4], [4], [4]]]

private def expectedSchemas : Option (List Schema) := some [[.number], [.number], [.number]]

/-! ### Verification obligations -/

theorem sound :
    "proj.expr-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((pushExprExpansion.toPass "proj.expr-pushdown").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true inputA)),
      db.Conforms (request strategy true inputA).sources →
      r.plan.validate (request strategy true inputA).sources =
          inputA.validate (request strategy true inputA).sources ∧
      r.execute db backend = inputA.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db =>
    (pushExprExpansion.toPass "proj.expr-pushdown").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem regression :
    MultiRoot.step (pushExprExpansion.toPass "proj.expr-pushdown") inputA = expectedA ∧
    expectedA.validate sources = expectedSchemas ∧
    MultiRoot.step (pushExprExpansion.toPass "proj.expr-pushdown") inputB = expectedB ∧
    expectedB.validate sources = expectedSchemas ∧
    MultiRoot.step (pushExprExpansion.toPass "proj.expr-pushdown") inputC = expectedC ∧
    expectedC.validate sources = expectedSchemas ∧
    MultiRoot.step (pushExprExpansion.toPass "proj.expr-pushdown") inputD = expectedD ∧
    expectedD.validate sources = expectedSchemas := by decide

/-! ### Executable checks: selection, cost, rows, schemas -/

private def checkPushed (strategy : Strategy) (m expected : MultiRoot) (db : DB)
    (rows : List Table) : Bool := Id.run do
  let some r := opt.optimize (request strategy true m) | return false
  return r.plan == expected &&
    r.cost < opt.objective m &&
    r.execute db == rows &&
    r.plan.validate sources == expectedSchemas &&
    m.validate sources == expectedSchemas

private def checkUnchanged (strategy : Strategy) (enabled : Bool) (m : MultiRoot) (db : DB)
    (rows : List Table) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled m) | return false
  return r.plan == m &&
    r.cost == opt.objective m &&
    r.execute db == rows &&
    r.plan.validate sources == expectedSchemas &&
    m.validate sources == expectedSchemas

#guard checkPushed .exact inputA expectedA data rowsA
#guard checkPushed (.bounded 1) inputA expectedA data rowsA
#guard checkPushed (.hep 1) inputA expectedA data rowsA
#guard checkUnchanged .exact false inputA data rowsA
#guard checkPushed .exact inputA expectedA dataEmpty ([[], [[1], [.null], [4], [4]], []] : List Table)

#guard checkPushed .exact inputB expectedB data rowsB
#guard checkPushed .exact inputB expectedB dataEmpty ([[], [[1], [.null], [4], [4]], []] : List Table)
#guard checkPushed (.bounded 1) inputB expectedB data rowsB
#guard checkPushed (.hep 1) inputB expectedB data rowsB
#guard checkUnchanged .exact false inputB data rowsB

#guard checkPushed .exact inputC expectedC data rowsC
#guard checkPushed (.bounded 1) inputC expectedC data rowsC
#guard checkPushed (.hep 1) inputC expectedC data rowsC
#guard checkUnchanged .exact false inputC data rowsC
#guard checkPushed .exact inputC expectedC dataEmpty ([[[2], [.null], [5], [5]], [[1], [.null], [4], [4]], [[2], [.null], [5], [5]]] : List Table)

#guard checkPushed .exact inputD expectedD data rowsD
#guard checkPushed (.bounded 1) inputD expectedD data rowsD
#guard checkPushed (.hep 1) inputD expectedD data rowsD
#guard checkUnchanged .exact false inputD data rowsD

-- Valid near misses: optimizer succeeds, rule does not fire, plan and cost unchanged.
#guard checkUnchanged .exact true inputFull data rowsFull
#guard checkUnchanged (.bounded 1) true inputFull data rowsFull
#guard checkUnchanged (.hep 1) true inputFull data rowsFull

#guard checkUnchanged .exact true inputLeftRight data rowsLeftRight
#guard checkUnchanged (.bounded 1) true inputLeftRight data rowsLeftRight
#guard checkUnchanged (.hep 1) true inputLeftRight data rowsLeftRight

#guard checkUnchanged .exact true inputRightLeft data rowsRightLeft
#guard checkUnchanged (.bounded 1) true inputRightLeft data rowsRightLeft
#guard checkUnchanged (.hep 1) true inputRightLeft data rowsRightLeft

#guard checkUnchanged .exact true inputMixed data rowsMixed
#guard checkUnchanged (.bounded 1) true inputMixed data rowsMixed
#guard checkUnchanged (.hep 1) true inputMixed data rowsMixed

#guard checkUnchanged .exact true inputRaw data rowsRaw
#guard checkUnchanged (.bounded 1) true inputRaw data rowsRaw
#guard checkUnchanged (.hep 1) true inputRaw data rowsRaw

#guard checkUnchanged .exact true inputTrivial data rowsTrivial
#guard checkUnchanged (.bounded 1) true inputTrivial data rowsTrivial
#guard checkUnchanged (.hep 1) true inputTrivial data rowsTrivial

def evidence : Evidence :=
  ⟨"proj.expr-pushdown", ``pushExprExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Nontrivial computed expressions pushed to the preserved join input (left for inner/left/semi/anti, right for inner/right), NULL-extension safe, with repeated roots, shared scan, NULL/duplicate/empty rows and valid near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjExprPushdown
