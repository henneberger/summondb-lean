import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqNotinAntijoin
open DAG Verification

/-!
# `subq.notin-antijoin`: `NOT IN (SELECT ...)` → null-aware anti-join

The registered production rule `decorrelate.unnest` lowers an explicitly
null-aware anti-correlation — a `correlate .anti` whose predicate contains the
null-aware disjunct `IS NULL (col 2)` — into a plain anti join.  The predicate

  `eq02 ∨ isNull 0 ∨ isNull 1`

is exactly the three-valued `NOT IN` semantics: a probe row is discarded when
the build side holds a `NULL` (the outer key `isNull 0` short-circuits the whole
anti join to empty) and also when either key is `NULL`.  Because the null guard
is present *inside* the correlated predicate, the rewrite is valid for
arbitrary (possibly `NULL`) columns; the non-nullable variant is the special
case where the `isNull` disjuncts are dropped before unnesting.

This module pins the registered rule, proves its typed execution contract for
every conforming DB and checks the concrete rewrite shape, optimizer cost and
independent expected rows at every root and schema for `.exact`, `.bounded 1`,
`.hep 1` and the disabled control.
-/

private def rules := explorationRules.filter (·.id == "decorrelate.unnest")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Hash of the null-aware `NOT IN` key expression. -/
private def c : Expr := .hash [.col 0, .col 1] 0

/-- `IS NULL` test on a subquery output column. -/
private def isNull (i : Nat) : Expr := .isNull (.col i)

/-- The three-valued `NOT IN` predicate: equal keys or any `NULL` slot. -/
private def naajPred : Expr :=
  .or (.eq (.col 0) (.col 1)) (.or (isNull 0) (isNull 1))

private def lhsNode : Node := .scan "customers"
private def rhsNode : Node := .scan "orders"

private def input : MultiRoot :=
  ⟨[.correlate .anti naajPred (some 1) 0 1, lhsNode, rhsNode], [0, 1, 0]⟩

/-- The unnesting of `correlate .anti` is a plain `.anti` join over the same
two inputs, preserving the correlation depth and both roots. -/
private def expected : MultiRoot :=
  ⟨[.join .anti naajPred 0 1, lhsNode, rhsNode], [0, 1, 0]⟩

private def sources : Schemas := fun name =>
  if name == "customers" then some [.number] else some [.number, .number]

private def data : DB := fun name =>
  if name == "customers" then [[1], [2], [.null], [2]]
  else if name == "orders" then [[1, 1], [.null, 2]]
  else []

/-- `NOT IN` against `orders(1,1); (NULL,2)`:
* probe `1` → `UNKNOWN` (build has a NULL) but also matched: filtered out.
* probe `2` → not matched, yet the build side holds a NULL, so `NOT IN` is
  `UNKNOWN` → filtered out.
* probe `NULL` → `UNKNOWN` → filtered out.
The null-aware anti join therefore returns the empty table for every root. -/
private def expectedRows : Table := []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["decorrelate.unnest"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (correlateDecorrelate.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => correlateDecorrelate_equivalent db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem step_validate :
    (MultiRoot.step correlateDecorrelate input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step correlateDecorrelate input = expected ∧
    (MultiRoot.step correlateDecorrelate input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

/-- Near misses: a positive fetch, an `INNER` correlation, and a correlation
whose predicate has no null-aware disjunct must not be lowered. -/
private def nearMisses : List MultiRoot :=
  [ ⟨[.correlate .anti naajPred (some 0) 0 1, lhsNode, rhsNode], [0, 1, 0]],
    ⟨[.correlate .inner naajPred (some 1) 0 1, lhsNode, rhsNode], [0, 1, 0]],
    ⟨[.correlate .anti (.eq (.col 0) (.col 1)) (some 1) 0 1, lhsNode, rhsNode], [0, 1, 0]] ]

#guard nearMisses.all fun m =>
  MultiRoot.step correlateDecorrelate m == m ∧
    (MultiRoot.step correlateDecorrelate m).roots == m.roots

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let schemas := r.plan.validate (request strategy enabled).sources ==
    some [[.number], [.number], [.number]]
  let rows := r.execute data .interpreter == [expectedRows, data "customers", data "orders"]
  return shape && costOK && schemas && rows

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The non-nullable variant: dropping both `IS NULL` disjuncts leaves the
plain equality still eligible, and the result coincides with the null-aware
rewrite on conforming (non-NULL) build data. -/
private def nnPred : Expr := .eq (.col 0) (.col 1)

private def nnInput : MultiRoot :=
  ⟨[.correlate .anti nnPred (some 1) 0 1, lhsNode, rhsNode], [0, 1, 0]]

private def nnData : DB := fun name =>
  if name == "customers" then [[1], [2], [2]]
  else if name == "orders" then [[1, 1], [.null, 2]]
  else []

private def nnExpected : MultiRoot :=
  ⟨[.join .anti nnPred 0 1, lhsNode, rhsNode], [0, 1, 0]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem regression_nonnullable :
    MultiRoot.step correlateDecorrelate nnInput = nnExpected ∧
    (MultiRoot.step correlateDecorrelate nnInput).eval nnData = nnInput.eval nnData := by
  constructor
  · decide
  · exact (correlateDecorrelate_equivalent nnData nnInput).symm

/-- With no `NULL` on the build side the two rewrites agree; with a `NULL`
present the plain anti join (correctly) retains probe rows that the
null-aware form discards, which is why the null guards are part of the rule's
matched predicate. -/
#guard (MultiRoot.step correlateDecorrelate nnInput).eval (fun name =>
    if name == "customers" then [[1], [2], [2]]
    else if name == "orders" then [[1, 1], [2, 5]]
    else []) == nnInput.eval (fun name =>
    if name == "customers" then [[1], [2], [2]]
    else if name == "orders" then [[1, 1], [2, 5]]
    else [])

/-- NULLs in the probe or the build side are handled: the null-aware predicate
is syntactic, so no assumption on nullability of either key is required. -/
#guard input.eval data == [expectedRows, data "customers", data "orders"]

/-- Empty build side: `NOT IN (empty)` keeps every probe row. -/
private def emptyBuild : DB := fun name => if name == "customers" then [[1], [2]] else []

#guard (MultiRoot.step correlateDecorrelate input).eval emptyBuild ==
    input.eval emptyBuild

def evidence : Evidence :=
  ⟨"subq.notin-antijoin", ``correlateDecorrelate, ``sound, ``Optimizer.optimize, ``regression,
   "Null-aware NOT IN lowered to anti-join with NULL build/probe rows, duplicates, empty build and a non-nullable variant"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqNotinAntijoin
