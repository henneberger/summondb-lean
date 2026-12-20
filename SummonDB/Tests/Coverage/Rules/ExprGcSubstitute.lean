import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# expr.gc-substitute (generated-column substitution)

Independent concrete regression, optimizer integration and validation proof for the
production projection rule `SummonDB.DAG.Generated.expansion` / `DAG.Generated.rule`.

A generated column is represented by a projection node; the rewrite replaces an expression
that structurally matches one of that projection's expressions with a reference to the
projected column, inside the projection's consumers (a `filter` predicate or an outer
`project` expression list).  The optimizer must select exactly this variant through
`Optimizer.optimize`, with a strictly better cost than the baseline.

All node references below are relative offsets from the next node (a node at absolute offset
`i` reading its sibling at `i+1` stores `0`); roots are absolute offsets in `graph`.
-/

namespace SummonDB.Tests.Coverage.ExprGcSubstitute
open DAG Verification

/-! ## Real production registry, filtered by id (no synthetic entries) -/

private def rules := standardRules.filter (·.id == "expr.gc-substitute")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.gc-substitute" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## Fixture 1: filter consumer

```
4: scan "t"                          -- absolute offset 4, no references
3: project [a+1]    0  (reads 4)     -- second consumer of the projection
2: project [a+1, a] 0  (reads 3)     -- generated-column projection
1: filter (a+1=5)   0  (reads 2)     -- in-tree consumer of the projection
0: values [] []                      -- dead sink
```

Roots `[1, 0, 1]` repeat root 1 in root order; both consumers share the scan at offset 4.
-/

/-- Expression matching generated column 0 of `gcBase`. -/
private def gc0 : Expr := .add (.col 0) (.lit 1)

/-- The generated-column projection; stored reference `0` reads the next node (offset 3). -/
private def gcBase : Node := .project [gc0, .col 0] 0

/-- Baseline graph. -/
private def base : Graph :=
  [.values [],
   .filter (.eq gc0 (.lit 5)) 0,
   gcBase,
   .project [gc0] 0,
   .scan "t"]

/-- Rewritten graph: both consumers name the generated column by index. -/
private def gcPlan : Graph :=
  [.values [],
   .filter (.eq (.col 0) (.lit 5)) 0,
   gcBase,
   .project [.col 0] 0,
   .scan "t"]

private def input : MultiRoot := ⟨base, [1, 0, 1]⟩
private def expectedPlan : MultiRoot := ⟨gcPlan, [1, 0, 1]⟩

private def sources : Schemas := fun name =>
  if name == "t" then some [.scalar .number] else none

/-- Concrete rows: a matching value, NULL (SQL three-valued: filtered out), a duplicate
row and a second duplicate, plus a non-matching value. -/
private def data : DB := fun name =>
  if name == "t" then
    [[.num 4], [.null], [.num 2], [.num 4], [.num 4], [.num 9]]
  else []

/-- Independent expected output per root, in root order with the repeated root repeated.

Root 1 (`filter (a+1 = 5)`, i.e. `a = 4`): the two duplicate `[4]` rows, NULL dropped.
Root 0 (`project [a+1]`): the derived column `a+1` of every base row; NULL stays NULL. -/
private def expectedTables : List Table :=
  [[[.num 4], [.num 4]],
   [[.num 5], [.null], [.num 3], [.num 5], [.num 5], [.num 10]],
   [[.num 4], [.num 4]]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["expr.gc-substitute"] }

/-! ## Whole-pass preservation for every database -/

theorem expansion_sound :
    ∀ (m : MultiRoot) (db : DB),
      ((expansion.toPass "expr.gc-substitute").run m).eval db = m.eval db :=
  fun m db => (expansion.toPass "expr.gc-substitute").preserves db m

theorem gc_sound :
    "expr.gc-substitute" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((expansion.toPass "expr.gc-substitute").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, expansion_sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Independent concrete regression: pinned shape, schemas and rows -/

/-- Check the exact offer selected by the optimizer: plan, cost relation, schemas and rows.
Enabled runs must select the pinned rewritten plan at a strictly lower cost than the baseline
under `.exact`, `.bounded 1` and `.hep 1`; the disabled run must keep the baseline plan and
baseline cost with identical rows and schemas. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan else r.plan == input
  -- Enabled: the generated-column variant is priced strictly below the baseline.
  -- Disabled: the rule is absent from the schedule, so the plan and cost are the baseline.
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let schemas := r.plan.validate (request strategy enabled).sources
  return shape && costOK &&
    schemas == some [[.scalar .number], [.scalar .number], [.scalar .number]] &&
    r.execute data == expectedTables

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    ((expansion.toPass "expr.gc-substitute").run input) == expectedPlan ∧
    expectedPlan.validate sources ==
      some [[.scalar .number], [.scalar .number], [.scalar .number]] ∧
    expectedPlan.eval data == expectedTables := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Second positive variant: compound expression matched in an outer `project`

```
4: scan "t"
3: project [a*2]      0  (reads 4)   -- outer consumer, expression matches generated column 1
2: project [a+1, a*2] 0  (reads 3)   -- generated-column projection
1: filter (a = 4)     0  (reads 2)   -- plain column filter, untouched
0: values [] []                      -- dead sink
```

Roots `[1, 3, 1]`.  After the rewrite node 3 becomes `project [.col 1]` reading the scan. -/

private def gcB : Expr := .mul (.col 0) (.lit 2)

private def branchA : Node := .project [gc0, gcB] 0

private def branchGraph : Graph :=
  [.values [],
   .filter (.eq (.col 0) (.lit 4)) 0,
   branchA,
   .project [gcB] 0,
   .scan "t"]

private def branchPlan : Graph :=
  [.values [],
   .filter (.eq (.col 0) (.lit 4)) 0,
   branchA,
   .project [.col 1] 0,
   .scan "t"]

private def branchInput : MultiRoot := ⟨branchGraph, [1, 3, 1]⟩
private def branchExpected : MultiRoot := ⟨branchPlan, [1, 3, 1]⟩

/-- Root 1 (`filter (a = 4)`): the two `[4]` rows.
Root 3 (`project [col 1]` = `a*2`): derived values for every base row; NULL stays NULL. -/
private def branchRows : List Table :=
  [[[.num 4], [.num 4]],
   [[.num 8], [.null], [.num 4], [.num 8], [.num 8], [.num 18]],
   [[.num 4], [.num 4]]]

private def checkBranch (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize
    { plan := branchInput, sources, strategy, disabled := [] } | return false
  return r.plan == branchExpected && r.cost < opt.objective branchInput &&
    r.execute data == branchRows &&
    r.plan.validate sources == some [[.scalar .number], [.scalar .number], [.scalar .number]]

#guard checkBranch .exact
#guard checkBranch (.bounded 1)

/-! ## Valid negative control: a near miss leaves plan and rows unchanged

A filter on `a+2` matches no generated column (`a+1` or `a`), so no substitution applies.
The optimizer must keep the baseline plan with baseline cost and untouched rows.

```
2: scan "t"
1: project [a+1, a] 0  (reads 2)
0: filter (a+2 = 5) 0  (reads 1)
```
Roots `[0, 2, 0]`. -/

private def nearMissGraph : Graph :=
  [.filter (.eq (.add (.col 0) (.lit 2)) (.lit 5)) 0,
   .project [gc0, .col 0] 0,
   .scan "t"]

private def nearMissInput : MultiRoot := ⟨nearMissGraph, [0, 2, 0]⟩

/-- Root 0 is the empty filter table, root 2 is the scan, root 0 repeats. -/
private def nearMissRows : List Table :=
  [[], [[.num 4], [.null], [.num 2], [.num 4], [.num 4], [.num 9]], []]

private def checkNearMiss (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize
    { plan := nearMissInput, sources, strategy, disabled := [] } | return false
  return r.plan == nearMissInput && r.cost == opt.objective nearMissInput &&
    r.execute data == nearMissRows &&
    r.plan.validate sources == some [[.scalar .number], [.scalar .number], [.scalar .number]]

#guard checkNearMiss .exact
#guard checkNearMiss (.bounded 1)

/-! ## Empty-table boundary -/

private def dataEmpty : DB := fun name => if name == "t" then [] else []

private def checkEmpty (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  return r.plan == expectedPlan && r.cost < opt.objective input &&
    r.execute dataEmpty == [[], [], []]

#guard checkEmpty .exact
#guard checkEmpty (.bounded 1)

/-! ## Evidence and partial report

Implemented and integrated here: the production rule is registered, whole-pass soundness is
proved for all databases, and the optimizer selects exactly `expectedPlan` (and the compound
variant `branchExpected`) with a strictly lower cost under `.exact` and `.bounded 1`; `.hep 1`
selects the same plan and disabled / near-miss runs keep the baseline.

Scope gaps (partial): the production rule's notion of an indexed generated column is a
projection node directly below a consumer, and it only rewrites `filter` predicates and
`project` expression lists.  It does not add index metadata or statistics (pricing uses row
counts only), does not cover `calc` / `join` / `aggregate` / `sort` consumers, and does not
cover an indexed expression that is not already a column of that adjacent projection node. -/

def evidence : Evidence :=
  ⟨"expr.gc-substitute", ``expansion, ``gc_sound, ``Optimizer.optimize, ``regression,
   "Generated-column substitution in filter and outer-project consumers over a shared scan, with repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprGcSubstitute
