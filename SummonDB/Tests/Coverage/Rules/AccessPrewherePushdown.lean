import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# Coverage: `access.prewhere-pushdown` (`access.prewhere-split`)

The certified production rewrite is `DAG.prewhereSplitRule`, registered as
`"access.prewhere-split"` in `DAG.accessRules` by
`Rule.ofExpansion ⟨"access.prewhere-split", "access", [.explore], 38, ...⟩`:

```
filter (and p q) (scan t)   --(p is a non-NULL point equality, `isPrewhereLead`)-->
filter q (filter p (scan t))
```

It stages the selective single-column point equality `p` as a column-first PREWHERE
pre-filter and leaves the residual `q` as the second filter, preserving the exact row
order (and duplicate/NULL behavior) of the original conjunctive filter.

Scope of the production rule, all exercised below:

* applies only when `p` is `.eq (.col _) (.lit v)` / `.eq (.lit v) (.col _)` with
  `v ≠ .null` (`isPrewhereLead`); it does not reorder operands, so `q` must be the
  residual and `p` the leading equality (an already-staged or swapped filter is a fixed
  point);
* applies only when the filtered child is a `.scan`;
* every root is preserved in place, including repeated roots and the shared consumer of
  the rewritten scan.
-/

namespace SummonDB.Tests.Coverage.AccessPrewherePushdown
open DAG Verification

private def rules := accessRules.filter (·.id == "access.prewhere-split")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

-- A non-NULL point equality (column 0) is the staged PREWHERE lead; `residual` is the rest.
private def lead : Pred := .eq (.col 0) (.lit 4)
private def residual : Pred := .gt (.col 1) (.lit 10)

/-- Columns: `(status, latency_ms)`. The staged pre-filter reads only column 0. -/
private def sources : Schemas := fun _ => some [.number, .number]

private def rows : Table :=
  [[4, 20], [1, 30], [4, 5], [.null, 20], [4, 20], [4, .null], [7, 12]]

private def data : DB := fun _ => rows

private def input : MultiRoot :=
  ⟨[.filter (.and lead residual) 0, .scan "logs"], [0, 1, 0]⟩

/-- `prewhereSplitRule.apply` on the head node: `And p q` over a scan with a valid lead
    `p` becomes `filter q (filter p (scan t))`. The residual keeps its own column. -/
private def staged : MultiRoot :=
  ⟨[.filter residual 0, .filter lead 0, .scan "logs"], [0, 2, 0]⟩

-- One explicit expected table per root: staged filter, raw scan, repeated staged filter.
private def expected : List Table :=
  [[[4, 20], [4, 20]], rows, [[4, 20], [4, 20]]]

private def expectedSchemas : List Schema := [[.number, .number], [.number, .number], [.number, .number]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else ["access.prewhere-split"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "access.prewhere-split" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxHeartbeats 2000000 in
theorem sound :
    "access.prewhere-split" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), ((prewhereSplitRule.toPass "access.prewhere-split").run m).eval db =
      m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct prewhereSplitRule _ db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

-- The rule is an expansion `filter (and p q) (scan t) → filter q (filter p (scan t))`: the
-- lead must be a non-NULL equality (`isPrewhereLead`) and the child must be a concrete
-- `scan`, and the filter must be a conjunction at the head of the graph.
set_option maxHeartbeats 1000000 in
private theorem matchWitness :
    isPrewhereLead lead = true ∧
    isPrewhereLead (.eq (.col 0) (.lit .null)) = false ∧
    isPrewhereLead (.gt (.col 0) (.lit 4)) = false ∧
    isPrewhereLead (.eq (.col 0) (.col 1)) = false ∧
    (prewhereSplitRule.apply [.scan "logs"] (.filter (.and lead residual) 0)).nodes =
      [.filter residual 0, .filter lead 0] ∧
    (prewhereSplitRule.apply [.values [.number, .number] rows] (.filter (.and lead residual) 0)).nodes =
      [.filter (.and lead residual) 0] := by
  decide

/-- Concrete guards for the expansion's applicability boundary, checked by evaluation. -/
private theorem applicability :
    (prewhereSplitRule.apply [.scan "logs"] (.filter (.and lead residual) 0)).nodes =
      [.filter residual 0, .filter lead 0] ∧
    (prewhereSplitRule.apply [.scan "logs"] (.filter (.and (.eq (.col 0) (.lit .null)) residual) 0)).nodes =
      [.filter (.and (.eq (.col 0) (.lit .null)) residual) 0] ∧
    (prewhereSplitRule.apply [.scan "logs"] (.filter (.and (.gt (.col 0) (.lit 4)) residual) 0)).nodes =
      [.filter (.and (.gt (.col 0) (.lit 4)) residual) 0] ∧
    (prewhereSplitRule.apply [.scan "logs"] (.filter residual 0)).nodes =
      [.filter residual 0] ∧
    (prewhereSplitRule.apply [.values [.number, .number] rows] (.filter (.and lead residual) 0)).nodes =
      [.filter (.and lead residual) 0] ∧
    (prewhereSplitRule.apply [.scan "logs"] (.filter (.and residual lead) 0)).nodes =
      [.filter (.and residual lead) 0] ∧
    (prewhereSplitRule.apply [.scan "logs"] (.scan "logs")).nodes = [.scan "logs"] := by
  decide

-- The single-step `MultiRoot.step` on the witness graph: same root offsets, staged filters.
set_option maxHeartbeats 1000000 in
theorem regression : MultiRoot.step (prewhereSplitRule.toPass "access.prewhere-split") input = staged ∧
    staged.validate sources = some expectedSchemas ∧
    input.validate sources = some expectedSchemas ∧
    (MultiRoot.step (prewhereSplitRule.toPass "access.prewhere-split") input).eval data = expected := by
  decide

/-- Exercise the real optimizer selection: the staged plan is chosen (not the baseline) at
    every strategy, and disabled leaves the plan untouched. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then staged else input
  let base := opt.objective input
  return r.plan == plan &&
    r.execute data == expected &&
    r.plan.validate sources == some expectedSchemas &&
    r.execute data == input.eval data &&
    (if enabled then r.cost < base else r.cost == base)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- #guards for the existential boundary: a NULL-equality lead is not staged, so the plan is
    the identity and the disabled path is identical to the enabled one. -/
private def nullLeadInput : MultiRoot :=
  ⟨[.filter (.and (.eq (.col 0) (.lit .null)) residual) 0, .scan "logs"], [0, 1, 0]⟩

#guard Id.run do
  let some r := opt.optimize (request .exact true nullLeadInput) | return false
  let some r' := opt.optimize (request .exact false nullLeadInput) | return false
  return r.plan == nullLeadInput && r'.plan == nullLeadInput &&
    r.execute data == nullLeadInput.eval data && r.execute data == r.execute data

-- #guard for the already-staged (fixed point) and swapped operand cases: the rule is a no-op,
-- so the enabled plan equals the baseline and the cost is not reduced.
#guard Id.run do
  let some r := opt.optimize (request .exact true staged) | return false
  return r.plan == staged && r.cost == opt.objective staged

#guard Id.run do
  let swapped : MultiRoot := ⟨[.filter (.and residual lead) 0, .scan "logs"], [0, 1, 0]⟩
  let some r := opt.optimize (request .exact true swapped) | return false
  return r.plan == swapped

-- #guard for the empty-data boundary: the staged filter is still selected and returns [],
-- and the scan root keeps its rows.
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == staged && r.execute empty == [[], [], []]

-- #guard for NULL rows surviving the staged filter: `col0 = 4 AND col1 > 10` evaluates to
-- UNKNOWN for NULL cells, and the staged filters keep the same surviving rows.
#guard Id.run do
  let nulls : DB := fun _ => [[.null, 20], [4, .null], [4, 20], [4, 30], [.null, .null]]
  let some r := opt.optimize (request .exact true) | return false
  return r.execute nulls == [[[4, 20], [4, 30]], nulls "logs", [[4, 20], [4, 30]]] &&
    r.execute nulls == input.eval nulls

def evidence : Evidence :=
  ⟨"access.prewhere-pushdown", ``prewhereSplitRule, ``sound, ``Optimizer.optimize, ``regression,
   "Staged column-first PREWHERE split of a conjunctive scan filter: non-NULL point-equality lead, residual kept, repeated and shared roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessPrewherePushdown
