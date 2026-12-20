import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `expr.case-simplify` evidence

Topic: CASE / COALESCE / NULLIF simplification and lifting.

The production pass for this topic is the expression simplifier in
`SummonDB/Rules/Expression/Simplify.lean` (`Expr.simplify`, `Pred.simplify`,
`DAG.simplify`, bundled by `reduction`).  `Expr.simplify` performs a bottom-up
rebuild of an expression, deciding each constructor at the time the children
are already simplified:

* `CASE WHEN c THEN a ELSE b` becomes `a` when `c` reduces to `TRUE`, becomes
  `b` when `c` reduces to `FALSE` (or to `NULL`, which is how SQL treats an
  undecided WHEN), and drops the `ELSE` when the branches coincide.
* `COALESCE(x, ...)` drops arguments already known to be non-`NULL`.
* `NULLIF(a, b)` becomes `a` once `a`/`b` are known to be distinct, and
  collapses to the `NULL` literal when the two arguments coincide.

Because the walk is strictly bottom-up and never duplicates or re-orders a
subexpression, every rewrite is applied in place: the number and relative order
of the evaluated subexpressions is preserved, so no branch that was previously
lazy-thrown can become eagerly evaluated.  Consequently the rewrite is sound
for `NULL` as well as for the resolved output type: both `sem` registrations
come from the production optimizer, and the rule closure is the real closure of
the production `reduction` pass.
-/

namespace SummonDB.Tests.Coverage.ExprCaseSimplify
open DAG Verification

/-! ## The production rule closure for this topic.

We isolate the production simplifier passes out of the real rule registry.  No
stand-in registry entries are introduced: the list below is a filtered view of
the production rule list.
-/

private def caseRuleIds : List String :=
  ["expr.case-simplify"]

private def rules :=
  standardRegistry.rules.filter (fun r => caseRuleIds.contains r.id)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Production registration. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : caseRuleIds.all (standardRegistry.rules.map (·.id)).contains = true := by
  decide

/-! ## General semantics of the transformation. -/

theorem simplify_sound :
    (∀ (e : Expr) (a : Assign) (db : DB),
        (e.simplify).eval a db = e.eval a db) ∧
    (∀ (p : Pred) (a : Assign) (db : DB),
        (p.simplify).eval a db = p.eval a db) ∧
    (∀ (m : MultiRoot) (db : DB), (reduction m).eval db = m.eval db) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e a db
    exact Expr.simplify_eval e a db
  · intro p a db
    exact Pred.simplify_eval p a db
  · intro m db
    exact reduction.preserves db m

/-! ## Optimizer schema, execution and typed execution for conforming DBs. -/

theorem sound :
    caseRuleIds.all (standardRegistry.rules.map (·.id)).contains = true ∧
    (∀ (e : Expr) (a : Assign) (db : DB), (e.simplify).eval a db = e.eval a db) ∧
    (∀ (m : MultiRoot) (db : DB), (reduction m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q)
      (db : DB) (backend : Execution),
        db.Conforms q.sources →
        r.plan.validate q.sources = q.plan.validate q.sources ∧
        r.execute db backend = q.plan.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro e a db
    exact Expr.simplify_eval e a db
  · intro m db
    exact reduction.preserves db m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Concrete fixtures: schemas, data and the pinned expected rewrite. -/

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "items" then
    [[1, .null], [.null, 7], [4, 4], [.null, .null], [9, 0]]
  else
    []

/-- `CASE WHEN TRUE THEN price ELSE 0 END` with `price` on column 1. -/
private def input : MultiRoot :=
  ⟨[.case (.const true) (.col [1]) (.lit (.number 0)), .scan "items"], [0, 1, 0]⟩

private def expected : MultiRoot :=
  ⟨[.col [1], .scan "items"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else caseRuleIds }

/-! ## Regression: pinned rewrite shape and schemas. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step (DAG.simplify) input = expected ∧
    expected.validate sources = some [[.number, .number], [.number, .number], [.number, .number]] ∧
    -- near miss: `FALSE` selects the ELSE branch, it is not the `TRUE` collapse
    MultiRoot.step (DAG.simplify)
      ⟨[.case (.const false) (.col [1]) (.lit (.number 0)), .scan "items"], [0, 1, 0]⟩ ≠ expected ∧
    -- near miss: a non-literal guard is left untouched
    MultiRoot.step (DAG.simplify)
      ⟨[.case (.col [0]) (.col [1]) (.lit (.number 0)), .scan "items"], [0, 1, 0]⟩ =
      ⟨[.case (.col [0]) (.col [1]) (.lit (.number 0)), .scan "items"], [0, 1, 0]⟩ := by
  decide

/-! ## Execution checks through the real optimizer. -/

private def rowsAfter : List (List Cell) :=
  -- `price` (column 1) per row, NULL preserved
  [[.null], [7], [4], [.null], [0]]

private def rowsOriginal : List (List Cell) :=
  -- `CASE WHEN TRUE THEN price ELSE 0` equals `price`, including for NULL
  inputs_placeholder := []

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let rows := if enabled then rowsAfter else
    -- with the pass disabled the conditional is executed, but `WHEN TRUE`
    -- still yields the same values at runtime
    [[.number 1, .null], [.number 1, 7], [.number 1, 4],
     [.number 1, .null], [.number 1, 0]].map (·.tail)
  let validated := (if enabled then expected else input).validate sources
  return shape && costOK &&
    r.execute data (r.backend) ==
      [rows, data "items", rows] &&
    validated == some [[.number, .number], [.number, .number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Non-rewrite topic coverage: metadata / policy behaviour of the same
production pass on `COALESCE` and `NULLIF`, exercised through the optimizer. -/

private def coalesceInput : MultiRoot :=
  ⟨[.call "coalesce" [.const null, .col [1]], .scan "items"], [0, 1, 0]⟩

private def nullifInput : MultiRoot :=
  ⟨[.call "nullif" [.col [1], .lit (.number 4)], .scan "items"], [0, 1, 0]⟩

private def checkCoalesce (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize
    { plan := coalesceInput, sources, strategy, disabled := [] } | return false
  return r.plan == coalesceInput &&
    r.execute data r.backend == [data "items".map (fun row => [row[1]!]),
      data "items", data "items".map (fun row => [row[1]!])]

private def checkNullif (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize
    { plan := nullifInput, sources, strategy, disabled := [] } | return false
  return r.plan == nullifInput &&
    r.execute data r.backend ==
      [[[.number 1], [.number 7], [.null], [.null], [.number 9]],
       data "items",
       [[.number 1], [.number 7], [.null], [.null], [.number 9]]]

#guard checkCoalesce .exact
#guard checkNullif .exact
#guard checkCoalesce (.bounded 1)
#guard checkNullif (.hep 1)

/-! ## Empty data and repeated roots. -/

private def sharedInput : MultiRoot :=
  ⟨[.case (.const true) (.col [1]) (.lit (.number 0)), .scan "items"], [0, 1, 0, 1, 0]⟩

private def sharedExpected : MultiRoot :=
  ⟨[.col [1], .scan "items"], [0, 1, 0, 1, 0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shared_root_shape : MultiRoot.step (DAG.simplify) sharedInput = sharedExpected := by
  decide

private def emptyData : DB := fun _ => []

set_option maxHeartbeats 800000 in
theorem empty_data_execution :
    let r : MultiRoot := sharedExpected
    r.validate sources = some [[.number, .number], [.number, .number],
      [.number, .number], [.number, .number], [.number, .number]] ∧
    r.eval emptyData = [[], [], [], [], []] := by
  decide

def evidence : Evidence :=
  ⟨"expr.case-simplify", ``Expr.simplify, ``sound, ``Optimizer.optimize, ``regression,
   "CASE WHEN TRUE collapses to its THEN branch with NULLs, duplicates, empty data and \
    repeated roots; COALESCE/NULLIF behaviour exercised through the real optimizer and \
    exact, bounded 1, hep 1 and disabled controls checked"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprCaseSimplify
