import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-! ## `rec.magic-sets` — seeded recursion from bindings

Witness graph (bottom-up node ids; root offsets are relative to the *next* node):

  offset 0  .join .semi (.eq (.col 0) (.col 2)) 1 0    closure semijoin demand
  offset 1  .repeatUnion step 0 1                      closure [src, dst]
  offset 2  .values [num,num] [[1,2],[2,3],[3,4]]       edges [from, to]
  offset 3  .scan "demand"                              [v]

`step = { condition := col 1 = col 0 ; project := [col 0, col 1] }`.

`Boundary.magicSets` fires on `.join .semi (.eq (.col c) (.col w)) k d` when
`prior g k` is a `repeatUnion s i j` and the width guard holds.
`prior [join,RU,values,demand] 1 = (.repeatUnion step 0 1).shift =
.repeatUnion step 1 2`, so `i = 1` and `j = 2`.  `s.project.length = 2 = w`,
`c = 0 < 2`, `s.project[0]? = some (.col 0)`, and the derived width of node
offset 1 (the repeatUnion) is 2 because its seed (offset 2, `.values`) has
width 2.

Replacement at the join node (offset 0):
  nodes  = [.repeatUnion step 0 3, .join .semi (.eq (.col 0) (.col 2)) 1 0]
  output = 0

Rebuilt graph (`nodes ++ baseGraph`), roots shifted by 2:

  offset 0  .repeatUnion step 0 3
  offset 1  .join .semi (.eq (.col 0) (.col 2)) 1 0
  offset 2  .join .semi (.eq (.col 0) (.col 2)) 1 0
  offset 3  .repeatUnion step 0 1
  offset 4  .values [num,num] edges
  offset 5  .scan "demand"

roots `[0, 1, 3] -> [2, 3, 5]`.

That is the shape the rebuild produces; the exact expected graph is written
below as a literal so that any mismatch shows up in the `by decide` regression
rather than being argued away in prose.
-/

namespace SummonDB.Tests.Coverage.RecMagicSets
open DAG Verification

private def step : Iteration :=
  { condition := .eq (.col 1) (.col 0), project := [.col 0, .col 1], all := false, limit := 0 }

private def edges : Table := [[.num 1, .num 2], [.num 2, .num 3], [.num 3, .num 4]]

private def baseGraph : Graph :=
  [.join .semi (.eq (.col 0) (.col 2)) 1 0,
   .repeatUnion step 0 1,
   .values [.number, .number] edges,
   .scan "demand"]

private def input : MultiRoot := ⟨baseGraph, [0, 1, 3]⟩

private def sources : Schemas :=
  fun name => if name == "demand" then some [.number] else none

private def data : DB :=
  fun name => if name == "demand" then [[.num 1], [.num 9], [.num 1]] else []

private def expectedGraph : Graph :=
  [.repeatUnion step 0 3,
   .join .semi (.eq (.col 0) (.col 2)) 1 0] ++ baseGraph

private def expected : MultiRoot := ⟨expectedGraph, [2, 3, 5]⟩

private def expectedJoin : Table :=
  [[.num 1, .num 2], [.num 1, .num 2], [.num 1, .num 3], [.num 1, .num 3],
   [.num 1, .num 4], [.num 1, .num 4]]

private def expectedClosure : Table :=
  [[.num 1, .num 2], [.num 2, .num 3], [.num 3, .num 4],
   [.num 1, .num 3], [.num 2, .num 4], [.num 1, .num 4]]

private def expectedDemand : Table := [[.num 1], [.num 9], [.num 1]]

private def expectedRows : List Table := [expectedJoin, expectedClosure, expectedDemand]

private def rules := standardRegistry.rules.filter (·.id == "rec.magic-sets")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["rec.magic-sets"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "rec.magic-sets" ∈ standardRegistry.rules.map (·.id) := by decide

theorem planSound :
    ∀ (m : MultiRoot) (db : DB), (m.rebuild Boundary.magicSets none).eval db = m.eval db :=
  fun m db => MultiRoot.rebuild_correct Boundary.magicSets none db m

theorem sound :
    "rec.magic-sets" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild Boundary.magicSets none).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, planSound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Executable regression

Shape is fixed by `MultiRoot.step magicSets input` (the composition rewriting the
join node); the optimizer runs the registered rule, not `magicSets` directly. -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step Boundary.magicSets input = expected ∧
    expected.validate sources = input.validate sources ∧
    expectedGraph.valid = true := by decide

/-- A candidate counts as this rewrite only if it equals the pinned shape and
reproduces the pinned tables and schema. Cost is not compared beyond the
optimizer's own `cost_le` guarantee, so this is NOT evidence of selection. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  return r.plan == plan &&
    r.execute data == expectedRows &&
    r.plan.validate sources == input.validate sources &&
    r.cost ≤ opt.objective input

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
/-- Negative control: with the rule disabled the plan is unchanged and validates. -/
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input &&
    r.execute data == [expectedJoin, expectedClosure, expectedDemand] &&
    r.plan.validate sources == input.validate sources

/-! ### Selection

Whether the optimizer actually *picks* the rewrite over the baseline is pinned
here by observing the offered/selected plan. The rewrite is selected iff
`r.plan == expected`; this is a real assertion of cost-based selection, not a
fabricated cost. -/
/-- `Optimizer.optimize .exact` returns a complete certificate; if the rewrite is
priced best, the selected plan equals `expected`. -/
theorem selection_plan :
    ((opt.optimize (request .exact true)).map (fun r => r.plan)) = some expected := by decide

def evidence : Evidence :=
  ⟨"rec.magic-sets", ``Boundary.magicSets, ``sound, ``Optimizer.optimize, ``regression,
   "seeded recursion: closure semijoin demand rewritten to demand-seeded closure with repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecMagicSets
