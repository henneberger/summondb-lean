import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Coverage.ProjCostedPlacement
open DAG Verification Optimizer

/-! ## Production rule, isolated registry and optimizer

`proj.costed-placement` is `placementRule` (in `projectionFamily`, part of the production
`standardRegistry`).  We filter the real registry by id only, so `Optimizer.optimize` runs
the production `placeBeforeSpool` expansion while every unrelated rule id is disabled. -/

private def rules := standardRegistry.rules.filter (·.id == "proj.costed-placement")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-! ## Graph convention

`Graph` is head-first.  For a graph `g` a node at absolute offset `i` uses refs relative
to the *next* node (`ref k` reaches absolute offset `i + 1 + k`), and `MultiRoot.roots`
are absolute offsets.  In `Expansion.rebuild` the head node is translated into the tail
graph `g` (its refs index `g` directly) and the rule inspects `prior g i`; a replacement
block is prepended and roots are translated.  All indices below are derived by hand. -/

private def sources : Schemas := fun name =>
  if name == "items" then some [.number, .number, .number] else none

/-- Shared scan rows: numeric triples, a duplicate row and a NULL first cell. -/
private def itemsRows : Table := [[1, 2, 3], [4, 5, 6], [1, 2, 3], [.null, 8, 9]]

private def data : DB := fun name => if name == "items" then itemsRows else []

private def base : List Expr := [.col 0, .col 1, .col 2]
private def narrow : List Expr := [.col 0]
private def selPred : Pred := .gt (.col 1) (.lit 2)

/-! ## Fixtures shared by the positive variants

The width carrier `.project base 0` is a 3-column identity over the scan, so the spooled
input has certified width 3.  `narrow` has one column and AST size 1; `es.length < 3` and
`exprListSize es = 1 ≤ 6` pass the guard. -/

private def gCalc : Graph :=
  [ .calc selPred narrow 0
  , .tableSpool 0
  , .project base 0
  , .scan "items" ]

/-- Roots `[0, 3, 0]`: the head output twice plus the shared scan. -/
private def inputCalc : MultiRoot := ⟨gCalc, [0, 3, 0]⟩

/-- Raw `Expansion.rebuild` of `gCalc`: block `[.tableSpool 0, .calc selPred narrow 1]`
is prepended, tail `[.tableSpool 0, .project base 0, .scan "items"]` shifts by 2, and the
root list becomes `[0, 4, 0]` (old root 3 -> 4). -/
private def rebuiltCalc : MultiRoot :=
  ⟨[ .tableSpool 0, .calc selPred narrow 1, .tableSpool 0, .project base 0, .scan "items" ],
   [0, 4, 0]⟩

/-- Post `trim.prune` shape: the old spool (now unreachable) becomes `.values [] []`. -/
private def stepCalc : MultiRoot :=
  ⟨[ .tableSpool 0, .calc selPred narrow 1, .values [] [], .project base 0, .scan "items" ],
   [0, 4, 0]⟩

private def gProj : Graph :=
  [ .project narrow 0
  , .tableSpool 0
  , .project base 0
  , .scan "items" ]

private def inputProj : MultiRoot := ⟨gProj, [0, 3, 0]⟩

private def rebuiltProj : MultiRoot :=
  ⟨[ .tableSpool 0, .project narrow 1, .tableSpool 0, .project base 0, .scan "items" ],
   [0, 4, 0]⟩

private def stepProj : MultiRoot :=
  ⟨[ .tableSpool 0, .project narrow 1, .values [] [], .project base 0, .scan "items" ],
   [0, 4, 0]⟩

/-! ## Independently specified output tables -/

private def keptRows : Table := [[4], [.null]]            -- filter selPred, project narrow
private def col0Rows : Table := [[1], [4], [1], [.null]]  -- project narrow over items
private def filteredRows : Table := [[4, 5, 6], [.null, 8, 9]]

/-! ## Positive boundary: expression cost exactly `2 * width = 6`

`bigExpr.size = 1 + 1 + (1 + 1 + (1 + 1)) = 6`, so `exprListSize [bigExpr] = 6 ≤ 6`
while `[bigExpr].length = 1 < 3`.  The guard still holds at the boundary. -/

private def bigExpr : Expr := .add (.col 0) (.add (.col 1) (.abs (.col 2)))

private def gBound : Graph :=
  [ .project [bigExpr] 0, .tableSpool 0, .project base 0, .scan "items" ]

private def inputBound : MultiRoot := ⟨gBound, [0]⟩

private def stepBound : MultiRoot :=
  ⟨[ .tableSpool 0, .project [bigExpr] 1, .values [] [], .project base 0, .scan "items" ],
   [0]⟩

private def bigRows : Table := [[6], [15], [6], [.null]]

/-! ## Valid negative controls (same sources, valid graphs, guard fails) -/

/-- N1: spooled input is a bare scan, so `rowWidthProperty` is `none`. -/
private def gNoWidth : Graph := [ .project narrow 0, .tableSpool 0, .scan "items" ]
private def inputNoWidth : MultiRoot := ⟨gNoWidth, [0]⟩

/-- N2: projection is not strictly narrower than the spooled input (`3 = 3`). -/
private def gEqual : Graph :=
  [ .project base 0, .tableSpool 0, .project base 0, .scan "items" ]
private def inputEqual : MultiRoot := ⟨gEqual, [0]⟩

/-- N2b: widening projection (`4 > 3`). -/
private def gWiden : Graph :=
  [ .project [.col 0, .col 0, .col 0, .col 0] 0
  , .tableSpool 0, .project base 0, .scan "items" ]
private def inputWiden : MultiRoot := ⟨gWiden, [0]⟩

/-- N3: `exprListSize 7 > 2 * width = 6` (`wideExpr.size = 1 + 3 + 3 = 7`). -/
private def wideExpr : Expr := .mul (.add (.col 0) (.lit 1)) (.add (.col 0) (.lit 2))private def gCost : Graph :=
  [ .project [wideExpr] 0, .tableSpool 0, .project base 0, .scan "items" ]
private def inputCost : MultiRoot := ⟨gCost, [0]⟩

/-- N4: `.project`-over-`.project`, no spool between. -/
private def gNoSpool : Graph := [ .project narrow 0, .project base 0, .scan "items" ]
private def inputNoSpool : MultiRoot := ⟨gNoSpool, [0]⟩

/-- N5: `.calc` whose child is a projection, not a spool. -/
private def gCalcNoSpool : Graph :=
  [ .calc selPred narrow 0, .project base 0, .scan "items" ]
private def inputCalcNoSpool : MultiRoot := ⟨gCalcNoSpool, [0]⟩

/-- N6: `.calc` over a spool over a bare scan: unknown spooled width. -/
private def gCalcNoWidth : Graph :=
  [ .calc selPred narrow 0, .tableSpool 0, .scan "items" ]
private def inputCalcNoWidth : MultiRoot := ⟨gCalcNoWidth, [0]⟩

/-- N7: `.calc` over a spool with equal width (`3 = 3`). -/
private def gCalcEqual : Graph :=
  [ .calc selPred base 0, .tableSpool 0, .project base 0, .scan "items" ]
private def inputCalcEqual : MultiRoot := ⟨gCalcEqual, [0]⟩

/-- N8: `.calc` over a spool whose projected expression list is too large. -/
private def gCalcCost : Graph :=
  [ .calc selPred [wideExpr] 0, .tableSpool 0, .project base 0, .scan "items" ]
private def inputCalcCost : MultiRoot := ⟨gCalcCost, [0]⟩

private def wideRows : Table := [[6], [30], [6], [.null]]
private def calcWideRows : Table := [[30], [.null]]

private def widenRows : Table :=
  [[1, 1, 1, 1], [4, 4, 4, 4], [1, 1, 1, 1], [.null, .null, .null, .null]]

/-! ## Registered -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "proj.costed-placement" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## All-database preservation for this exact pass and the optimizer contract -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := inputCalc, sources, strategy,
    disabled := if enabled then [] else ["proj.costed-placement"] }

private def req (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["proj.costed-placement"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "proj.costed-placement" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (placeBeforeSpool.toPass "proj.costed-placement").run m |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        inputCalc.validate (request strategy true).sources ∧
      r.execute db backend = inputCalc.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact (placeBeforeSpool.toPass "proj.costed-placement").preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- `OptimizationResult.execute_typed` directly, for conforming inputs. -/
theorem executed_typed (strategy : Strategy) (db : DB) (backend : Execution)
    (r : OptimizationResult opt (request strategy true))
    (hd : db.Conforms (request strategy true).sources) :
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas :=
  r.execute_typed (db := db) hd backend

/-! ## Executable optimizer regressions: actual selection (calc branch) -/

private def checkCalc (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective inputCalc
  let plan := if enabled then stepCalc else inputCalc
  return r.plan == plan &&
    r.execute data == [keptRows, itemsRows, keptRows] &&
    r.plan.validate sources ==
      some [[.number], [.number, .number, .number], [.number]] &&
    (if enabled then r.cost == 950 && baseline == 1000 && r.cost < baseline
     else r.cost == baseline && baseline == 1000)

/-- Actual selection: with the production rule enabled, the `.calc` rewrite is strictly
cheaper (950 < 1000) and `Optimizer.optimize` returns it. -/
#guard checkCalc .exact true
#guard checkCalc (.bounded 1) true
#guard checkCalc (.hep 1) true
#guard checkCalc .exact false

/-- The optimizer enumerates the rewrite and `selected` is that candidate. -/
#guard Id.run do
  let q := request .exact true
  let some r := opt.optimize q | return false
  let xs := enumerate (Candidate.steps opt q r.input) (Candidate.initial opt q r.input)
  let offered := xs.filter fun x => x.logical.output.dag == stepCalc
  return !offered.isEmpty &&
    r.selected.logical.output.dag == stepCalc &&
    xs.contains r.selected &&
    xs.all fun x => r.cost ≤ x.price &&
    offered.all fun x => x.price == 950 &&
    r.plan == stepCalc && r.cost == 950

/-- Empty input table (same graph): the plan is still selected, output empty. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == stepCalc && r.execute (fun _ => []) == [[], [], []] && r.cost == 950

/-! ## Executable optimizer regressions: `.project` branch (offer only, cost tie) -/

private def checkProj (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputProj strategy enabled) | return false
  let baseline := opt.objective inputProj
  return r.plan == inputProj &&
    r.execute data == [col0Rows, itemsRows, col0Rows] &&
    r.plan.validate sources ==
      some [[.number], [.number, .number, .number], [.number]] &&
    r.cost == baseline && baseline == 800

#guard checkProj .exact true
#guard checkProj (.bounded 1) true
#guard checkProj (.hep 1) true
#guard checkProj .exact false

/-- Pin the exact offered plan and the actual winner for the tie case: the strict-narrowing
`.project` rewrite is offered (in the enumeration) at equal price, and the input wins. -/
#guard Id.run do
  let q := req inputProj .exact true
  let some r := opt.optimize q | return false
  let xs := enumerate (Candidate.steps opt q r.input) (Candidate.initial opt q r.input)
  let offered := xs.filter fun x => x.logical.output.dag == stepProj
  return !offered.isEmpty &&
    offered.all fun x => x.price == 800 &&
    offered.all fun x => r.cost ≤ x.price &&
    r.selected.logical.output.dag == inputProj &&
    r.plan == inputProj && r.cost == 800 &&
    r.execute data == [col0Rows, itemsRows, col0Rows]

/-! ## Executable optimizer regressions: boundary positive (`exprListSize = 2 * width`) -/

private def checkBound (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputBound strategy enabled) | return false
  let baseline := opt.objective inputBound
  return r.plan == inputBound &&
    r.execute data == [bigRows] &&
    r.plan.validate sources == some [[.number]] &&
    baseline == 1300 && r.cost == baseline

#guard checkBound .exact true
#guard checkBound (.bounded 1) true
#guard checkBound (.hep 1) true
#guard checkBound .exact false

#guard Id.run do
  let q := req inputBound .exact true
  let some r := opt.optimize q | return false
  let xs := enumerate (Candidate.steps opt q r.input) (Candidate.initial opt q r.input)
  return xs.any (fun x => x.logical.output.dag == stepBound && x.price == 1300) &&
    r.plan == inputBound && r.cost == 1300

/-! ## Executable negative controls: validation succeeds, unchanged plan and rows -/

private def checkNoWidth (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputNoWidth strategy enabled) | return false
  let baseline := opt.objective inputNoWidth
  return r.plan == inputNoWidth && r.execute data == [col0Rows] &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == baseline && baseline == 400

#guard checkNoWidth .exact true
#guard checkNoWidth (.bounded 1) true
#guard checkNoWidth (.hep 1) true
#guard checkNoWidth .exact false

private def checkEqual (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputEqual strategy enabled) | return false
  let baseline := opt.objective inputEqual
  return r.plan == inputEqual && r.execute data == [itemsRows] &&
    r.plan.validate sources == some [[.number, .number, .number]] &&
    r.cost == baseline && baseline == 1000

#guard checkEqual .exact true
#guard checkEqual (.bounded 1) true
#guard checkEqual (.hep 1) true
#guard checkEqual .exact false

private def checkWiden (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputWiden strategy enabled) | return false
  let baseline := opt.objective inputWiden
  return r.plan == inputWiden && r.execute data == [widenRows] &&
    r.plan.validate sources == some [[.number, .number, .number, .number]] &&
    r.cost == baseline && baseline == 1100

#guard checkWiden .exact true
#guard checkWiden (.bounded 1) true
#guard checkWiden (.hep 1) true
#guard checkWiden .exact false

private def checkCost (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputCost strategy enabled) | return false
  let baseline := opt.objective inputCost
  return r.plan == inputCost && r.execute data == [wideRows] &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == baseline && baseline == 1400

#guard checkCost .exact true
#guard checkCost (.bounded 1) true
#guard checkCost (.hep 1) true
#guard checkCost .exact false

private def checkNoSpool (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputNoSpool strategy enabled) | return false
  let baseline := opt.objective inputNoSpool
  return r.plan == inputNoSpool && r.execute data == [col0Rows] &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == baseline && baseline == 700

#guard checkNoSpool .exact true
#guard checkNoSpool (.bounded 1) true
#guard checkNoSpool (.hep 1) true
#guard checkNoSpool .exact false

private def checkCalcNoSpool (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputCalcNoSpool strategy enabled) | return false
  let baseline := opt.objective inputCalcNoSpool
  return r.plan == inputCalcNoSpool && r.execute data == [keptRows] &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == baseline && baseline == 900

#guard checkCalcNoSpool .exact true
#guard checkCalcNoSpool (.bounded 1) true
#guard checkCalcNoSpool (.hep 1) true
#guard checkCalcNoSpool .exact false

private def checkCalcNoWidth (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputCalcNoWidth strategy enabled) | return false
  let baseline := opt.objective inputCalcNoWidth
  return r.plan == inputCalcNoWidth && r.execute data == [keptRows] &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == baseline && baseline == 600

#guard checkCalcNoWidth .exact true
#guard checkCalcNoWidth (.bounded 1) true
#guard checkCalcNoWidth (.hep 1) true
#guard checkCalcNoWidth .exact false

private def checkCalcEqual (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputCalcEqual strategy enabled) | return false
  let baseline := opt.objective inputCalcEqual
  return r.plan == inputCalcEqual && r.execute data == [filteredRows] &&
    r.plan.validate sources == some [[.number, .number, .number]] &&
    r.cost == baseline && baseline == 1100

#guard checkCalcEqual .exact true
#guard checkCalcEqual (.bounded 1) true
#guard checkCalcEqual (.hep 1) true
#guard checkCalcEqual .exact false

private def checkCalcCost (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (req inputCalcCost strategy enabled) | return false
  let baseline := opt.objective inputCalcCost
  return r.plan == inputCalcCost && r.execute data == [calcWideRows] &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == baseline && baseline == 1300

#guard checkCalcCost .exact true
#guard checkCalcCost (.bounded 1) true
#guard checkCalcCost (.hep 1) true
#guard checkCalcCost .exact false

/-! ## Empty root list boundary -/

#guard Id.run do
  let q := req ⟨gCalc, []⟩ .exact true
  let some r := opt.optimize q | return false
  return r.execute data == []

/-! ## Hand-derived rewrite shapes (checked by `decide`, the authority on numbering) -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shapeCalc :
    (placeBeforeSpool.toPass "proj.costed-placement").run inputCalc = rebuiltCalc ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputCalc = stepCalc := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shapeProj :
    (placeBeforeSpool.toPass "proj.costed-placement").run inputProj = rebuiltProj ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputProj = stepProj := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem nearMissShapes :
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputNoWidth = inputNoWidth ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputEqual = inputEqual ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputWiden = inputWiden ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputCost = inputCost ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputNoSpool = inputNoSpool ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputCalcNoSpool = inputCalcNoSpool ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputCalcNoWidth = inputCalcNoWidth ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputCalcEqual = inputCalcEqual ∧
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputCalcCost = inputCalcCost := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem negativesValid :
    inputNoWidth.validate sources = some [[.number]] ∧
    inputEqual.validate sources = some [[.number, .number, .number]] ∧
    inputWiden.validate sources = some [[.number, .number, .number, .number]] ∧
    inputCost.validate sources = some [[.number]] ∧
    inputNoSpool.validate sources = some [[.number]] ∧
    inputCalcNoSpool.validate sources = some [[.number]] ∧
    inputCalcNoWidth.validate sources = some [[.number]] ∧
    inputCalcEqual.validate sources = some [[.number, .number, .number]] ∧
    inputCalcCost.validate sources = some [[.number]] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    MultiRoot.step (placeBeforeSpool.toPass "proj.costed-placement") inputCalc = stepCalc ∧
    stepCalc.validate sources = some [[.number], [.number, .number, .number], [.number]] ∧
    inputCalc.validate sources = some [[.number], [.number, .number, .number], [.number]] ∧
    stepProj.validate sources = some [[.number], [.number, .number, .number], [.number]] ∧
    (placeBeforeSpool.toPass "proj.costed-placement").run inputCalc = rebuiltCalc := by
  decide

def evidence : Evidence :=
  ⟨"proj.costed-placement", ``placeBeforeSpool, ``sound, ``Optimizer.optimize, ``regression,
   "Width- and AST-cost-guided push of a narrowing project/calc below a tableSpool over a shared scan; repeated roots, NULL, duplicates, empty table, exact exprListSize boundary, near-miss guards; partial scope: spool-boundary placement only (no join/filter placement in this rule)"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjCostedPlacement
