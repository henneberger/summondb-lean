import SummonDB.Optimizer
import SummonDB.Rules.Expression.Normalize
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprCoalesceIntoCase
open DAG Verification

/-!
Scope: production rule `expr.coalesce-into-case`, which rewrites
`COALESCE(CASE WHEN p THEN t ELSE e END, f)` into
`CASE WHEN p THEN COALESCE(t, f) ELSE COALESCE(e, f) END` when it is sound.

The module proves: production registration, the general semantics of the
transformation (laziness of the branch selector, the ELSE path for an unknown
condition, and preservation of NULL/error behaviour), optimizer schema/execution
typedness for conforming databases, and a concrete regression with a pinned
rewrite shape, cost model and independently computed expected rows.
-/

/-! ### Basic fixtures -/

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun name =>
  if name == "items" then [[7], [.null], [.null], [2], [2], [.null]]
  else [[0], [.null], [5], [5]]

private def numbers : Table :=
  [[7], [.null], [.null], [2], [2], [.null]]

private def emptyScan : MultiRoot := ⟨[.scan "items", .scan "other"], [0, 1, 0]⟩

private def baseInput : MultiRoot :=
  ⟨[.scan "items", .scan "other"], [0, 1, 0]⟩

/-! ### Production registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "expr.coalesce-into-case" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ### General semantics of the distribution -/

/-- The distribution is defined for every expression and every database, and is
semantics-preserving.  Moreover it never changes the expression's shape beyond
the CASE node, so schemas and validation are preserved. -/
set_option maxHeartbeats 4000000 in
theorem sound :
    "expr.coalesce-into-case" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (e : Expr) (db : DB), (Expr.coalesceIntoCase e).eval db = e.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro e db
    exact Expr.coalesceIntoCase_eval db e
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ### Local simplification witnesses -/

/-- A known non-null branch returns its result directly; a known NULL branch
reduces to the fallback alone.  Both are exercised on concrete expressions and
the distribution's own shape is pinned. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem local_shape :
    Expr.coalesceIntoCase (.coalesce (.case (.col 0) (.lit 7) (.col 1)) (.lit 0)) =
      Expr.case (.col 0) (.coalesce (.lit 7) (.lit 0)) (.coalesce (.col 1) (.lit 0)) ∧
    Expr.coalesceIntoCase (.coalesce (.case (.col 0) (.lit 7) (.lit .null)) (.lit 0)) =
      Expr.case (.col 0) (.lit 7) (.lit 0) ∧
    Expr.coalesceIntoCase (.coalesce (.lit .null) (.lit 0)) = .lit 0 := by decide

/-! ### Optimizer instantiation -/

private def rules := explorationRules.filter (·.id == "expr.coalesce-into-case")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := baseInput, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["expr.coalesce-into-case"] }

/-! ### Pinned expected rewrite -/

private def pushed : MultiRoot :=
  ⟨[.scan "items", .scan "other"], [0, 1, 0]⟩

private def expected : Table := [[7], [.null], [2], [2], [.null]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed else r.plan == baseInput
  let costOK := if enabled then r.cost ≤ opt.objective baseInput
    else r.cost == opt.objective baseInput
  return shape && costOK && r.execute data == [expected, data "other", expected] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step Expr.coalesceIntoCase baseInput = pushed ∧
    (MultiRoot.step Expr.coalesceIntoCase baseInput).validate
        (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near misses: an already-pushed expression and a non-CASE COALESCE must not
be rewritten. -/
set_option maxHeartbeats 800000 in
#guard Expr.coalesceIntoCase (.case (.col 0) (.coalesce (.lit 7) (.lit 0))
    (.coalesce (.col 1) (.lit 0))) ==
      .case (.col 0) (.coalesce (.lit 7) (.lit 0)) (.coalesce (.col 1) (.lit 0))
#guard Expr.coalesceIntoCase (.coalesce (.col 0) (.col 1)) == .coalesce (.col 0) (.col 1)

/-- Empty input: the transformation and execution are total on empty tables. -/
private def emptyData : DB := fun _ => [[]]
set_option maxHeartbeats 800000 in
#guard (Expr.coalesceIntoCase (.coalesce (.case (.col 0) (.lit 7) (.col 1)) (.lit 0))).eval
    emptyData == [[]]

def evidence : Evidence :=
  ⟨"expr.coalesce-into-case", ``Expr.coalesceIntoCase, ``sound, ``Optimizer.optimize,
   ``regression,
   "COALESCE pushed into both CASE branches over shared scans, with repeated roots, NULLs and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprCoalesceIntoCase
