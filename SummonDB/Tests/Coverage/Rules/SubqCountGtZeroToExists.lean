import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Decorrelation.Registry

namespace SummonDB.Tests.Coverage.SubqCountGtZeroToExists
open DAG Verification

/-!
# `subq.count-gt-zero-to-exists`

Production rule: `SummonDB.Rules.Decorrelation.countToExists`, registered in
`SummonDB.Rules.Decorrelation.decorrelationRules` under id
`"subq.count-gt-zero-to-exists"` (family `"decorrelation"`, phase `.explore`,
priority 27).

The rule rewrites a semi-join whose predicate tests a `globalGroup [.count]`
aggregate against `> 0` into a semi-join with the constant-true predicate over the
aggregate's *input* relation, dropping the `COUNT(*)` aggregation entirely:

```
.join .semi (.gt (.col w) (.lit 0)) i j   with  j = .aggregate (globalGroup [.count]) b
    ⟶  .join .semi (.const true) i b
```

It is enabled only when `i` has a proven row width `w` (via `rowWidthProperty`), so
the `COUNT(*)` column index is known statically, and when the join predicate is
exactly `col w > lit 0`. Other comparisons (`>= 1`, `<> 0`, negations), grouped
aggregates, non-count aggregates, and non-`COUNT(*)`-column tests are left alone.

The semantics proof is `SummonDB.Rules.Decorrelation.countExists`: over an ungrouped
`COUNT(*)` relation `[[Cell.num r.length]]`, testing the count column against `0`
with `>` is equivalent to testing `¬r.isEmpty`, hence to a `.const true` semi-join
with the base relation.
-/

/-! ## Isolated optimizer over exactly the registered rule -/

private def rules := Rules.Decorrelation.decorrelationRules.filter
  (·.id == "subq.count-gt-zero-to-exists")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Concrete regression fixture

Bottom-up graph (index 0 = oldest node):

```
0: .scan "orders"
1: .aggregate (globalGroup [.count]) 0        -- COUNT(*) over orders
2: .values [.number, .number] left            -- outer candidates
3: .join .semi (.gt (.col 2) (.lit 0)) 2 1    -- cnt > 0
root: 3
```

The left input has two number columns, so the count column produced by the join
predicate `col 2` is the third column supplied by the scalar subquery value.
-/

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number] else none

private def data : DB := fun name =>
  if name == "orders" then [[1, 5], [1, 7], [2, .null], [.null, 3]] else []

private def left : Table := [[1, 9], [2, 8], [3, 7]]

private def input : MultiRoot :=
  ⟨[.scan "orders",
    .aggregate (globalGroup [.count]) 0,
    .values [.number, .number] left,
    .join .semi (.gt (.col 2) (.lit 0)) 2 1], [3]⟩

/-- Expected shape after the rewrite: the aggregation node is bypassed and the
semi-join predicate becomes constant-true over the aggregate's input `.scan`. -/
private def expected : MultiRoot :=
  ⟨[.scan "orders", .values [.number, .number] left, .join .semi (.const true) 1 0], [2]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.count-gt-zero-to-exists"] }

/-! ## Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "subq.count-gt-zero-to-exists" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Preservation, typed execution and optimizer validation -/

set_option maxHeartbeats 1000000 in
theorem sound :
    "subq.count-gt-zero-to-exists" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Rules.Decorrelation.countToExists).toPass "subq.count-gt-zero-to-exists").run m |>.eval db
        = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact Rules.Decorrelation.countToExists.toPass "subq.count-gt-zero-to-exists" |>.preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## Rule-level semantics of the underlying expansion -/

set_option maxHeartbeats 2000000 in
theorem countToExists_semantics :
    ∀ (m : MultiRoot) (db : DB),
      (Rules.Decorrelation.countToExists.toPass "subq.count-gt-zero-to-exists").run m |>.eval db
        = m.eval db := by
  intro m db
  exact Rules.Decorrelation.countToExists.toPass "subq.count-gt-zero-to-exists" |>.preserves db m

/-! ## Independent concrete regression

Pins the expected rewritten graph shape (dropped aggregate, `const true` semi-join
against the scan) and the output schema, independent of the production proof. -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (Rules.Decorrelation.countToExists.toPass "subq.count-gt-zero-to-exists").run input
        |>.trim.prune = expected ∧
    input.validate sources = some [some [.number, .number]] ∧
    expected.validate sources = some [some [.number, .number]] := by decide

/-! ## Optimizer-level checks: exact, bounded 1, hep 1, disabled -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let schemaOK := r.plan.validate sources == some [some [.number, .number]]
  let rowsOK := r.execute data == expected.eval data
  return r.plan == plan && costOK && schemaOK && rowsOK &&
    r.cost ≤ baseline

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Evidence -/

def evidence : Evidence :=
  ⟨"subq.count-gt-zero-to-exists", ``Rules.Decorrelation.countToExists, ``sound,
   ``Optimizer.optimize, ``regression,
   "COUNT(*) > 0 semi-join over an ungrouped global count aggregate rewritten to a const-true semi-join over the aggregate's input; exact, bounded 1, hep 1 and disabled"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqCountGtZeroToExists
