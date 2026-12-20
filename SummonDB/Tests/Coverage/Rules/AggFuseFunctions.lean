import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-! ## `agg.fuse-functions` — aggregate function family fusion

No `Rule` in `SummonDB.DAG.standardRules` carries the literal id `agg.fuse-functions`.
The behaviour the topic describes — one aggregate state serving several aggregate calls
over the same expression instead of one state per call — is implemented by two *registered*
production rules:

* `agg.state-class-split` → `DAG.stateSplitRule`. Peels the additive family
  (`COUNT`, `COUNT(expr)`, `SUM`, `AVG`, not `distinct`) out of a mixed call list into a
  second `aggregate` node and recombines both with an inner join, so the additive family
  keeps one shared state.
* `agg.scalar-aggregate-merge` → `DAG.scalarMergeRule`. Fuses two keyless (scalar)
  aggregate nodes reached by one inner join into a single aggregate node carrying the
  concatenated call list — `SUM(x)` + `COUNT(x)` + `AVG(x)` become one state.

Both are certified node-local expansions (`Expansion.sound`), which is the production proof
obligation exercised here together with `Optimizer.optimize` selection, the cost comparison
against the baseline, and the real `execute` / `execute_typed` pipeline.
-/

namespace SummonDB.Tests.Coverage.AggFuseFunctions

open DAG Verification

private def ids : List String := ["agg.state-class-split", "agg.scalar-aggregate-merge"]

private def rules : List Rule := aggregateFamily.filter (fun r => ids.contains r.id)

/-- Rules that must stay out of the local registry: any of them could change the plan and
    hide which rule was selected. -/
private def decoys : List String :=
  ["aggregate.call-simplify", "aggregate.reduce", "aggregate.reuse", "agg.merge-stacked",
   "agg.groupby-elim", "agg.minmax-index", "agg.two-phase"]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 64 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- NULL, duplicates, a non-numeric cell and a zero: any rule that silently drops, reorders
    or re-types a value changes the fused state and shows up in the expected rows. -/
private def data : DB := fun name =>
  if name == "probe" then
    [[1], [.null], [8], [8], [.scalar (.text "x")], [0], [.null]]
  else []

private def x : Expr := .col 0
private def onlyBig : Pred := .gt (.col 0) (.lit 5)

private def sumX : AggCall := { fn := .sum x }
private def countExprX : AggCall := { fn := .countExpr x }
private def countStar : AggCall := { fn := .count }
private def avgX : AggCall := { fn := .avg x }
private def maxX : AggCall := { fn := .max x }
private def sumFiltered : AggCall := { fn := .sum x, filter := onlyBig }
private def sumDistinct : AggCall := { fn := .sum x, distinct := true }

/-! ### Witness 1 — additive family split out of one mixed aggregate node -/

private def splitPlan : MultiRoot :=
  ⟨[ .aggregate { keys := [], calls := [avgX, sumX, countExprX, countStar] } 0
   , .scan "probe" ], [0, 0] ⟩

/-- Same aggregate calls in another order: a distinct node, so a rule that fires is visible. -/
private def splitPlanReordered : MultiRoot :=
  ⟨[ .aggregate { keys := [], calls := [avgX, sumX, countStar, countExprX] } 0
   , .scan "probe" ], [0, 0] ⟩

/-! ### Witness 2 — scalar aggregate fusion across a join -/

private def mergePlan : MultiRoot :=
  ⟨[ .join .inner (.const true) 0 1
   , .aggregate { keys := [], calls := [sumX, countStar] } 0
   , .aggregate { keys := [], calls := [avgX, maxX] } 0
   , .scan "probe" ], [0, 2, 0] ⟩

/-- Hand-computed from the production aggregate kernels over
`[[1],[null],[8],[8],[text "x"],[0],[null]]`: `SUM(x) = 17` (1+8+8+0),
`AVG(x) = 17/4` (four numeric values), `COUNT(*) = 7`, `COUNT(x) = 5` (non-null, text
included), `MAX(x) = 8`. -/
private def splitRows : List Table :=
  [[[.num (17 / 4), .num 17, .num 5, .num 7]],
   [[.num 1]],
   [[.num (17 / 4), .num 17, .num 5, .num 7]]]

private def mergeRows : List Table :=
  [[[.num 17, .num 7, .num (17 / 4), .num 8]]]

private def splitSchema : Schema := [.number, .number, .number, .number]

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy,
    disabled := if enabled then [] else ids ++ decoys }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    ids.all (standardRegistry.rules.map (·.id)).contains = true ∧ rules.length = 2 := by
  decide

set_option maxRecDepth 4096 in
theorem registry_scope :
    rules.all (fun r => !decoys.contains r.id) = true ∧ (rules.map (·.id)).length = 2 := by
  decide

/-- **Production soundness.** Registration in the standard registry, the `Expansion.sound`
    obligation of each rule for *every* plan and database, plus the full optimizer
    contract: validation is schema-identical to the original plan, execution reproduces the
    baseline evaluation, and the result tables conform to the validated schemas. -/
theorem sound :
    ids.all (standardRegistry.rules.map (·.id)).contains = true ∧
    (∀ (m : MultiRoot) (db : DB), MultiRoot.eval db (MultiRoot.step split m) = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), MultiRoot.eval db (MultiRoot.step merge m) = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution) (plan : MultiRoot)
      (r : OptimizationResult opt (request plan strategy true)),
      db.Conforms (request plan strategy true).sources →
      r.plan.validate (request plan strategy true).sources =
          (request plan strategy true).plan.validate (request plan strategy true).sources ∧
        r.execute db backend = (request plan strategy true).plan.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, ?_, ?_, ?_⟩
  · intro m db; exact multiRootStep_sound split m db
  · intro m db; exact multiRootStep_sound merge m db
  · intro strategy db backend plan r hd
    exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-- **Independent regression.** `MultiRoot.step` on the two witnesses yields the split and
    fused shapes node-for-node while preserving root count, root order and duplicates, and
    the validated schemas are pinned to explicit expected tables. Every near miss is
    rejected by the same rule. -/
theorem regression :
    MultiRoot.step split splitPlan =
      ⟨[ .join .inner (.const true) 0 1
       , .aggregate { keys := [], calls := [avgX] } 1
       , .aggregate { keys := [], calls := [sumX, countExprX, countStar] } 0
       , .scan "probe" ], [0, 2, 0] ⟩ ∧
    MultiRoot.step merge mergePlan =
      ⟨[ .aggregate { keys := [], calls := [sumX, countStar, avgX, maxX] } 0
       , .scan "probe" ], [0] ⟩ ∧
    (MultiRoot.step split splitPlan).roots = [0, 2, 0] ∧
    (MultiRoot.step split splitPlan).validate sources =
      some [splitSchema, splitSchema, splitSchema] ∧
    (MultiRoot.step merge mergePlan).validate sources =
      some [[.number, .number, .number, .number]] ∧
    (MultiRoot.step split splitPlan).graph ≠ splitPlan.graph ∧
    (MultiRoot.step split splitPlanReordered).graph ≠ (MultiRoot.step split splitPlan).graph ∧
    -- empty data: a global group over no rows
    MultiRoot.eval (fun _ => []) (MultiRoot.step split splitPlan) =
      [[[.null, .null, .num 0, .num 0]], [[.null]], [[.null, .null, .num 0, .num 0]]] ∧
    -- near miss: a single additive call is not split
    MultiRoot.step split ⟨[.aggregate { keys := [], calls := [sumX] } 0, .scan "probe"], [0, 0]⟩ =
      ⟨[.aggregate { keys := [], calls := [sumX] } 0, .scan "probe"], [0, 0]⟩ ∧
    -- near miss: distinct / filtered additive calls are outside the additive family
    MultiRoot.step split
      ⟨[.aggregate { keys := [], calls := [maxX, sumDistinct, sumFiltered] } 0, .scan "probe"],
        [0, 0]⟩ =
      ⟨[.aggregate { keys := [], calls := [maxX, sumDistinct, sumFiltered] } 0, .scan "probe"],
        [0, 0]⟩ ∧
    -- near miss: a keyed aggregate is not a scalar merge target
    MultiRoot.step merge
      ⟨[.join .inner (.const true) 0 1,
        .aggregate { keys := [x], calls := [sumX] } 0,
        .aggregate { keys := [], calls := [avgX] } 0, .scan "probe"], [0, 2, 0]⟩ =
      ⟨[.join .inner (.const true) 0 1,
        .aggregate { keys := [x], calls := [sumX] } 0,
        .aggregate { keys := [], calls := [avgX] } 0, .scan "probe"], [0, 2, 0]⟩ ∧
    -- near miss: a non-trivial join predicate blocks the scalar merge
    MultiRoot.step merge
      ⟨[.join .inner (.gt x (.lit 5)) 0 1,
        .aggregate { keys := [], calls := [sumX] } 0,
        .aggregate { keys := [], calls := [avgX] } 0, .scan "probe"], [0, 2, 0]⟩ =
      ⟨[.join .inner (.gt x (.lit 5)) 0 1,
        .aggregate { keys := [], calls := [sumX] } 0,
        .aggregate { keys := [], calls := [avgX] } 0, .scan "probe"], [0, 2, 0]⟩ := by
  decide

/-- The witnesses evaluate to the pinned expectation tables on the conformance-worthy
    database. This is the expected-value anchor the optimizer checks repeat. -/
theorem witness_tables :
    splitPlan.eval data = splitRows ∧ mergePlan.eval data = mergeRows ∧
    (request splitPlan .exact true).plan.eval data = splitRows ∧
    (request mergePlan .exact true).plan.eval data = mergeRows := by
  decide

/-- End-to-end checks through the real optimizer for a given plan. -/
private def check (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let q := request plan strategy enabled
  let some r := opt.optimize q | return false
  return r.plan.validate q.sources == plan.validate q.sources &&
    r.execute data == plan.eval data &&
    (if enabled then r.cost ≤ opt.objective plan else r.cost == opt.objective plan)

/-- The rules must actually change the plan, or the checks above would be vacuous. -/
private def changed (plan : MultiRoot) (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy true) | return false
  let some r0 := opt.optimize (request plan strategy false) | return false
  return r0.plan == plan && r.plan != plan

#guard changed splitPlan .exact
#guard changed mergePlan .exact
#guard check splitPlan .exact true
#guard check splitPlan (.bounded 1) true
#guard check splitPlan (.hep 1) true
#guard check splitPlan .exact false
#guard check mergePlan .exact true
#guard check mergePlan (.bounded 1) true
#guard check mergePlan (.hep 1) true
#guard check mergePlan .exact false

/-- `-- GAP:` No rule in production is literally registered as `agg.fuse-functions`, and no
    production rule fuses `quantile(p)` sketches into one quantiles sketch; the quantified
    "family fusion" surface is the two rules above, and the evidence below covers exactly
    that scope (family split of one mixed aggregate node, and scalar aggregate fusion
    across a join). -/
def evidence : Evidence :=
  ⟨"agg.fuse-functions", ``SummonDB.DAG.stateSplitRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "State-class split and scalar aggregate fusion: selected by Optimizer.optimize, schema-identical, cost no worse than baseline, exact evaluation on shared roots with NULL, duplicates, non-numeric and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggFuseFunctions
