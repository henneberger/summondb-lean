import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecCycleElide
open DAG Verification

/-! ## Production rule (real registered rule, isolated by ID) -/

private def ruleId : String := "rec.cycle-elide"

private def rules := standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

/-! ## Fixture

`edges = [[1], [2], [null]]`.  Step: `inner join (const true) delta edges`,
then `col 0 + 1` (`null + 1 = null` in this IR, so null is a fixed point).

**Set semantics** (`all := false`, limit 3):
  init  = `eraseDups edges` = E = `[[1],[2],[null]]`
  next(E) = add1(E) join edges = `[[2],[3],[null]]` ∩ edges = `[[2],[null]]`
  fresh = `eraseDups next` filtered by `!acc.contains`: both `[2]` and `[null]` are
          already in `acc`, so fresh = `[]` and the loop is done.
  result = E, 3 rows.

**Bag semantics** (`all := true`, limit 3):
  init = E
  step 0: delta = E -> next = `[[2],[null]]`, acc = E ++ `[[2],[null]]`
  step 1: delta = `[[2],[null]]` -> add1 = `[[3],[null]]` join edges = `[[null]]`,
          acc = 5 + 1 = 6 rows
  step 2: delta = `[[null]]` -> next = `[[null]]`, acc = 7 rows
  result = `[[1],[2],[null],[2],[null],[null],[null]]`.
-/

private def edges : DB := fun _ => [[1], [2], [.null]]

private def specSet : Iteration :=
  { condition := .const true,
    project := [.add (.col 0) (.lit (.num 1))],
    all := false, limit := 3 }

private def specBag : Iteration := { specSet with all := true }

private def graphOf (op : Iteration) (spec : Iteration) : Graph :=
  [ .repeatUnion spec 0 0,   -- 0
    .repeatUnion op 0 0,     -- 1
    .scan "edges",           -- 2
    .project [.col 0] 1,     -- 3
    .project [.col 0] 2 ]    -- 4

/-- Roots: node 0 (in position 0, 2 and 4), the scan (node 2), and node 3 (a consumer of
    node 1, the *other* repeat union, so it must also be elided). -/
private def input : MultiRoot := ⟨graphOf specSet specSet, [0, 2, 0, 3, 0]⟩

/-- The rewrite changes only the two guarded repeat unions to bag semantics. -/
private def expectedPlan : MultiRoot := ⟨graphOf specBag specBag, [0, 2, 0, 3, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def bagTable : Table := [[1], [2], [.null], [2], [.null], [.null], [.null]]

/-- Rows for every root, in root order `[0, 2, 0, 3, 0]`; root 0 and root 3 both read a
    bag repeat union, root 2 reads the shared scan. -/
private def bagRows : List Table :=
  [ bagTable,                     -- 0
    [[1], [2], [.null]],          -- 2
    bagTable,                     -- 0 again
    bagTable,                     -- 3 (project of node 1)
    bagTable ]                    -- 0 again

private def setRows : List Table :=
  [ [[1], [2], [.null]], [[1], [2], [.null]], [[1], [2], [.null]],
    [[1], [2], [.null]], [[1], [2], [.null]] ]

private def expectedSchemas : List Schema :=
  [[.number], [.number], [.number], [.number], [.number]]

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy }

private def baselineRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled := [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (cycleElideRule.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy)),
      db.Conforms (request strategy).sources →
      r.plan.validate (request strategy).sources =
        input.validate (request strategy).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => cycleElideRule.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The rewrite in isolation: only the two guarded repeat unions change (to bag). -/
private theorem step_shape :
    MultiRoot.step cycleElide input = expectedPlan := by decide

private theorem step_schema :
    (MultiRoot.step cycleElide input).validate sources = some expectedSchemas := by decide

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let some b := opt.optimize (baselineRequest strategy) | return false
  return r.plan == expectedPlan && b.plan == input &&
    r.cost < opt.objective input && b.cost == opt.objective input &&
    r.execute edges == bagRows && b.execute edges == setRows &&
    r.plan.validate sources == some expectedSchemas

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-! ## Negative controls through the optimizer: rule not applicable, plan and rows unchanged -/

private def ncLimitZero : MultiRoot :=
  ⟨[.repeatUnion { specSet with limit := 0 } 0 0, .scan "edges"], [0, 1, 0]⟩

private def ncBag : MultiRoot :=
  ⟨[.repeatUnion specBag 0 0, .scan "edges"], [0, 1, 0]⟩

/-- Seed is a non-`values` node (projection over the shared scan) and the step is not the
    clock fragment (`col 0` copy, not `lit d + lit 1`), so neither branch applies. -/
private def ncNearMiss : MultiRoot :=
  ⟨[.repeatUnion { specSet with limit := 3 } 1 0,
    .project [.col 0] 2,
    .scan "edges"], [0, 1]⟩

private def negCheck (m : MultiRoot) : Bool := Id.run do
  let q : OptimizationRequest := { plan := m, sources, strategy := .exact }
  let some r := opt.optimize q | return false
  return r.plan == m && r.plan.validate sources == some [[.number]]

#guard negCheck ncLimitZero
#guard negCheck ncBag
#guard negCheck ncNearMiss

def evidence : Evidence :=
  ⟨"rec.cycle-elide", ``cycleElideRule, ``sound, ``Optimizer.optimize, ``step_shape,
   "Cycle elision on bounded set-semantics repeatUnion with a shared edges scan and repeated roots: exact, bounded 1 and hep 1 selection; negative controls for zero limit, bag semantics and a non-clock seed"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecCycleElide
