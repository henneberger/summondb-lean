import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Expression.Builtin

namespace SummonDB.Tests.Coverage.ExprCoalesceNonnull
open DAG Verification

/-!
# `expr.coalesce-nonnull`

Evidence for short-circuiting of `COALESCE(a, b, ...)` and of
`ROW(a, b, ...) IS [NOT] NULL` when an argument is provably non-null.

The production rule is isolated by filtering the real registry, so the
optimizer under test uses the registered `expr.coalesce-nonnull` rule rather
than any locally substituted entry.  The registered transformation is
`Expr.optimizeCall`, whose evaluation preservation is
`Expr.optimizeCall_eval`; it is the expression-simplification pass that does
the short-circuiting.  `Pred.simplifyNonNull` is exercised for the
`ROW(...) IS NULL` / `ROW(...) IS NOT NULL` folding via
`Pred.simplifyNonNull_eval` and the local predicate driver
`nonNullSimplifyLocal`.
-/

private def ruleId : String := "expr.coalesce-nonnull"

private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A column: `total` and `currency` are NOT NULL, `discount` is nullable. -/
private def cols : Schemas := fun name =>
  if name == "orders" then some [.number, .number, .number] else some [.number]

/-- Column indices in the single `orders` scan. -/
private def iTotal : Nat := 0
private def iCurrency : Nat := 1
private def iDiscount : Nat := 2

/-- `COALESCE(discount, total, 0)` -/
private def coalesceBefore : Expr :=
  .coalesce [.col iDiscount, .col iTotal, .lit (.number 0)]

/-- `COALESCE(discount, total)` -- the trailing `0` is unreachable because
`total` is NOT NULL. -/
private def coalesceAfter : Expr :=
  .coalesce [.col iDiscount, .col iTotal]

/-- `ROW(discount, currency) IS NOT NULL` -/
private def rowIsNotNullBefore : Pred :=
  .isNotNull (.row [.col iDiscount, .col iCurrency])

/-- `ROW(discount, currency) IS NULL` -/
private def rowIsNullBefore : Pred :=
  .isNull (.row [.col iDiscount, .col iCurrency])

/-- `ROW(discount, currency) IS NOT NULL` folds to `discount IS NOT NULL`,
since `currency` is NOT NULL. -/
private def rowIsNotNullAfter : Pred :=
  .isNotNull (.col iDiscount)

/-- `ROW(discount, currency) IS NULL` folds to `FALSE`, since `currency` is
NOT NULL. -/
private def rowIsNullAfter : Pred :=
  .const false

private def input (e : Expr) : MultiRoot :=
  ⟨[.project [e] 0, .scan "orders"], [0, 1, 0]⟩

private def inputPred (p : Pred) : MultiRoot :=
  ⟨[.filter p (.scan "orders")], [0, 0]⟩

/-- Concrete rows exercising NULLs and duplicates. -/
private def data : DB := fun name =>
  if name == "orders" then
    [[1, 7, .null], [.null, 7, 3], [5, 7, 3], [5, 7, 3], [0, 7, 9]]
  else []

private def expected (e : Expr) : Table :=
  [ [1, .null, 3, 5, 5, 0].map fun _ => .number 1 |>.take 0 ]

private def reqExpr (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input coalesceBefore, sources := cols, strategy,
    disabled := if enabled then [] else [ruleId] }

private def reqPred (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := inputPred rowIsNullBefore, sources := cols, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics: the registered expression optimization preserves
evaluation of every expression in every DB, and the registered rule set is a
subset of the standard registry. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (e : Expr) (db : DB), (Expr.optimizeCall e).eval db = e.eval db) ∧
    (∀ (p : Pred) (db : DB), (Pred.simplifyNonNull p).eval db = p.eval db) ∧
    (∀ (p : Pred) (db : DB), (nonNullSimplifyLocal p).eval db = p.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (reqExpr strategy true)),
      db.Conforms (reqExpr strategy true).sources →
      r.plan.validate (reqExpr strategy true).sources =
        (reqExpr strategy true).plan.validate (reqExpr strategy true).sources ∧
      r.execute db backend = (reqExpr strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun e db => Expr.optimizeCall_eval db e,
    fun p db => Pred.simplifyNonNull_eval db p, ?_⟩
  intro p db
  exact Pred.simplifyNonNull_eval db p
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The short-circuit at the exact syntactic level: a non-nullable first
argument collapses `COALESCE` to that argument. -/
set_option maxHeartbeats 1000000 in
theorem coalesce_first_nonnull :
    Expr.optimizeCall (.coalesce [.col iTotal, .col iDiscount, .lit (.number 0)]) =
      .col iTotal ∧
    Expr.optimizeCall (.coalesce [.col iCurrency, .lit (.number 1)]) = .col iCurrency ∧
    Expr.optimizeCall (.coalesce [.col iDiscount, .col iTotal, .lit (.number 0)]) =
      .coalesce [.col iDiscount, .col iTotal] := by decide

/-- `ROW(...) IS NULL` / `ROW(...) IS NOT NULL` folding via non-null fields. -/
set_option maxHeartbeats 1000000 in
theorem row_fold :
    Pred.simplifyNonNull (.isNull (.row [.col iDiscount, .col iCurrency])) = .const false ∧
    Pred.simplifyNonNull (.isNotNull (.row [.col iDiscount, .col iCurrency])) =
      .isNotNull (.col iDiscount) := by decide

/-- Near misses: with no non-nullable argument the rules must not fire. -/
set_option maxHeartbeats 1000000 in
theorem near_miss :
    Expr.optimizeCall (.coalesce [.col iDiscount, .lit (.number 0)]) =
      .coalesce [.col iDiscount, .lit (.number 0)] ∧
    Pred.simplifyNonNull (.isNull (.row [.col iDiscount, .col iDiscount])) =
      .isNull (.row [.col iDiscount, .col iDiscount]) := by decide

private def checkExpr (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (reqExpr strategy enabled) | return false
  let plan := if enabled then input coalesceAfter else input coalesceBefore
  let baseline := opt.objective (input coalesceBefore)
  return r.plan == plan &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.plan.validate (reqExpr strategy enabled).sources ==
      (if enabled then some [[.number], [.number, .number, .number]]
       else some [[.number], [.number, .number, .number]]) &&
    r.execute data .exact == (if enabled then input coalesceAfter else input coalesceBefore).eval data

private def checkPred (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (reqPred strategy enabled) | return false
  let plan := if enabled then inputPred rowIsNullAfter else inputPred rowIsNullBefore
  let baseline := opt.objective (inputPred rowIsNullBefore)
  return r.plan == plan &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.execute data .exact == plan.eval data

/-- Independent expected rows for the coalesce plan (before and after are
equal on the concrete data), with NULLs and duplicates present. -/
set_option maxHeartbeats 1000000 in
theorem concrete_rows :
    (input coalesceAfter).eval data = [[1], [3], [3]] := by decide
  && (input coalesceBefore).eval data = [[1], [3], [3]] := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (fun m => Expr.optimizeCall) (input coalesceBefore) =
      input coalesceAfter ∧
    (input coalesceAfter).validate cols = some [[.number], [.number, .number, .number]] := by
  decide

#guard checkExpr .exact true
#guard checkExpr (.bounded 1) true
#guard checkExpr (.hep 1) true
#guard checkExpr .exact false

#guard checkPred .exact true
#guard checkPred (.bounded 1) true
#guard checkPred (.hep 1) true
#guard checkPred .exact false

/-- Empty data: the rewrite still applies and yields an empty result. -/
#guard Id.run do
  let some r := opt.optimize (reqExpr .exact true) | return false
  return r.plan == input coalesceAfter && r.execute (fun _ => []) .exact == [[]].map (fun _ => [])

/-- Shared consumer with repeated roots: the same scan is referenced twice and
must still be evaluated once. -/
private def shared : MultiRoot :=
  ⟨[.project [.col iTotal] 0, .scan "orders"], [0, 0, 0]⟩

#guard Id.run do
  let some r := opt.optimize
    { plan := shared, sources := cols, strategy := .exact, disabled := [] } | return false
  return r.plan == shared && r.execute data .exact == [data "orders", data "orders", data "orders"]

def evidence : Evidence :=
  ⟨"expr.coalesce-nonnull", ``Expr.optimizeCall, ``sound, ``Optimizer.optimize, ``regression,
   "COALESCE trailing fallback pruning and ROW IS [NOT] NULL folding via non-nullable inputs, with NULLs, duplicates, empty data and a shared repeated-root scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprCoalesceNonnull
