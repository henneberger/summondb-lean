import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphLimitBeforeCount
open DAG Verification

/-! ## Fixtures and hand-derived expectations

`edge` is a 2-column scan; `data "edge"` has 4 rows: `[1,2]`, `[null,3]`, `[1,2]`, `[4,5]`
(one duplicate and one NULL, so `COUNT(*) = 4` — SQL `COUNT(*)` counts rows).

`countSpec` is a global unfiltered single `COUNT(*)` aggregate producing the single row
`[4]`. Node references are relative to the next node (0 = adjacent node in the list).

* calc form:    `[calc p es 0, aggregate spec 0, scan "edge"]`
  rewritten:    `[calc p es 0, aggregate spec 0, sort [] 0 (some 3) 1, values [] [], scan]`
  (the `sort` LIMIT is placed directly below the aggregate; the old aggregate is pruned
  to a `.values [] []` placeholder, keeping all offsets stable).

* project form: `[project es 0, filter p 0, aggregate spec 0, scan "edge"]`
  rewritten:     `[project es 0, filter p 0, aggregate spec 0, sort [] 0 (some 3) 1,
                  values [] [], aggregate spec 0, scan "edge"]`

With `COUNT(*) = 4` and `p = COUNT(*) > 2` (true) each root yields one row `[1]`;
`p = COUNT(*) < 3` (false) yields no rows. Repeated roots `[0, 0]` read the root twice and
share the scan/aggregate. -/

private def edgeSchema : Schema := [DataType.number, DataType.number]
private def countSchema : Schema := [DataType.number]

private def sources : Schemas := fun
  | "edge" => some edgeSchema
  | _ => none

private def countSpec : Grouping :=
  { keys := [], sets := none, calls := [{ fn := .count }] }

private def constExpr : Expr := .lit (Cell.num 1)

private def gtPred : Pred := .gt (.col 0) (.lit (Cell.num 2))
private def ltPred : Pred := .gt (.lit (Cell.num 3)) (.col 0)

private def calcGraph (p : Pred) : Graph :=
  [.calc p [constExpr] 0, .aggregate countSpec 0, .scan "edge"]

private def calcRewritten (p : Pred) (m : Nat) : Graph :=
  [.calc p [constExpr] 0, .aggregate countSpec 0, .sort [] 0 (some m) 1,
   .values [] [], .scan "edge"]

private def projGraph (p : Pred) : Graph :=
  [.project [constExpr] 0, .filter p 0, .aggregate countSpec 0, .scan "edge"]

private def projRewritten (p : Pred) (m : Nat) : Graph :=
  [.project [constExpr] 0, .filter p 0, .aggregate countSpec 0,
   .sort [] 0 (some m) 1, .values [] [], .aggregate countSpec 0, .scan "edge"]

private def data : DB := fun
  | "edge" => [[1, 2], [.null, 3], [1, 2], [4, 5]]
  | _ => []

private def calcIn (p : Pred) : MultiRoot := ⟨calcGraph p, [0, 0]⟩
private def calcOut (p : Pred) (m : Nat) : MultiRoot := ⟨calcRewritten p m, [0, 0]⟩
private def projIn (p : Pred) : MultiRoot := ⟨projGraph p, [0, 0]⟩
private def projOut (p : Pred) (m : Nat) : MultiRoot := ⟨projRewritten p m, [0, 0]⟩

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else ["graph.limit-before-count"] }

private def opt : Optimizer := { stats := { rows := fun _ => 100 } }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "graph.limit-before-count" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The pinned rewritten graph and the repeated-root output schema. -/
theorem regression_shape :
    calcRewritten gtPred 3 = [.calc gtPred [constExpr] 0, .aggregate countSpec 0,
        .sort [] 0 (some 3) 1, .values [] [], .scan "edge"] ∧
    projRewritten gtPred 3 = [.project [constExpr] 0, .filter gtPred 0,
        .aggregate countSpec 0, .sort [] 0 (some 3) 1, .values [] [],
        .aggregate countSpec 0, .scan "edge"] ∧
    (calcOut gtPred 3).validate sources = some [countSchema, countSchema] ∧
    (projOut gtPred 3).validate sources = some [countSchema, countSchema] := by
  decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent expected rows from the pinned input (`COUNT(*) = 4`): `COUNT(*) > 2`
    holds, `COUNT(*) < 3` fails; results repeat once per root. -/
theorem rows_pinned :
    (calcIn gtPred).eval data = [[Cell.num 1], [Cell.num 1]] ∧
    (calcOut gtPred 3).eval data = [[Cell.num 1], [Cell.num 1]] ∧
    (calcIn ltPred).eval data = [[], []] ∧
    (calcOut ltPred 3).eval data = [[], []] := by
  decide

/-- The exact registered rewrite preserves all output roots on every database, and the
    optimizer supplies validation, execution and `execute_typed` on conforming inputs. -/
theorem sound :
    "graph.limit-before-count" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.rebuild countLimitExpansion none m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request (calcIn gtPred) strategy true)),
      db.Conforms (request (calcIn gtPred) strategy true).sources →
      r.plan.validate (request (calcIn gtPred) strategy true).sources =
          (request (calcIn gtPred) strategy true).plan.validate
            (request (calcIn gtPred) strategy true).sources ∧
      r.execute db backend = (request (calcIn gtPred) strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered,
    fun m db => MultiRoot.rebuild_correct countLimitExpansion none db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-- Executable regression through `Optimizer.optimize` only: when enabled the rewrite
    must be selected with strictly lower cost than the baseline and exact rows; when
    disabled the plan, cost and rows are unchanged. -/
private def check (plan rewritten : MultiRoot) (rows : Table)
    (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let q := request plan strategy enabled
  let some r := opt.optimize q | return false
  let shape := if enabled then r.plan == rewritten else r.plan == plan
  let baseline := opt.objective plan
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK && r.execute data == rows &&
    r.plan.validate sources == plan.validate sources &&
    r.plan.validate sources == some [countSchema, countSchema]

-- `COUNT(*) > 2` (true, count 4) -- LIMIT 3.
#guard check (calcIn gtPred) (calcOut gtPred 3) [[Cell.num 1], [Cell.num 1]] .exact true
#guard check (calcIn gtPred) (calcOut gtPred 3) [[Cell.num 1], [Cell.num 1]] (.bounded 1) true
#guard check (calcIn gtPred) (calcOut gtPred 3) [[Cell.num 1], [Cell.num 1]] (.hep 1) true
#guard check (calcIn gtPred) (calcIn gtPred) [[Cell.num 1], [Cell.num 1]] .exact false

-- `COUNT(*) < 3` (false, count 4) -- LIMIT 3.
#guard check (calcIn ltPred) (calcOut ltPred 3) [[], []] .exact true
#guard check (calcIn ltPred) (calcOut ltPred 3) [[], []] (.bounded 1) true
#guard check (calcIn ltPred) (calcOut ltPred 3) [[], []] (.hep 1) true
#guard check (calcIn ltPred) (calcIn ltPred) [[], []] .exact false

/-! ### Negative controls: valid shapes the rewrite must leave untouched -/

-- Non-constant projection slot -- the rewrite does not fire.
private def anyProj : MultiRoot :=
  ⟨[.project [.col 0] 0, .filter gtPred 0, .aggregate countSpec 0, .scan "edge"], [0, 0]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
#guard Id.run do
  let some r := opt.optimize (request anyProj .exact true) | return false
  return r.plan == anyProj && r.execute data == [[], []] &&
    r.plan.validate sources == some [countSchema, countSchema]

-- A LIMIT already below the aggregate -- `alreadyLimited` prevents re-insertion.
private def already : MultiRoot := calcOut gtPred 3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
#guard Id.run do
  let some r := opt.optimize (request already .exact true) | return false
  return r.plan == already && r.execute data == [[Cell.num 1], [Cell.num 1]] &&
    r.plan.validate sources == some [countSchema, countSchema]

def evidence : Evidence :=
  ⟨"graph.limit-before-count",
   ``SummonDB.DAG.countLimitExpansion,
   ``SummonDB.DAG.limitBeforeCount_sound,
   ``Optimizer.optimize,
   ``regression_shape,
   "COUNT(*) compared against a literal threshold over a shared scan in calc- and project-shaped plans, with repeated roots, NULLs and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphLimitBeforeCount
