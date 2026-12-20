import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinRowPatternOptimize
open DAG Verification

/-! ## Registered rule, isolated from `standardRegistry` -/

/-! The production registry keeps only the rule under test: the filtered list is the real
    `standardRules` entry, never a rebuilt substitute. -/

private def rules : List Rule :=
  standardRules.filter (·.id == "win.row-pattern-optimize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-! ## Fixture: single-row pattern roots over a shared scan -/

private def p : Pred := .gt (.col 0) (.lit 2)
private def q : Pred := .lt (.col 0) (.lit 4)

/-- Two independent pattern roots, a repeated single-row root and a shared scan. -/
private def input : MultiRoot :=
  ⟨[.matchRows [p] 0, .scan "txn", .matchRows [q] 1], [0, 2, 0]⟩

/-- The rewrite turns each single-row pattern into a filter, keeping every index and root. -/
private def expected : MultiRoot :=
  ⟨[.filter p 0, .scan "txn", .filter q 1], [0, 2, 0]⟩

private def data : DB := fun _ => [[1], [.null], [3], [3], [5]]

/-- Independently specified rows: root order and repeated roots preserved. -/
private def expectedRows : List Table :=
  [[[3], [3], [5]], [[1], [3], [3], [5]], [[3], [3], [5]]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["win.row-pattern-optimize"] }

/-! ## Registered and sound -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "win.row-pattern-optimize" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem preserves : ∀ (m : MultiRoot) (db : DB),
    (m.rebuild rowPatternShape none).eval db = m.eval db :=
  fun m db => m.rebuild_correct rowPatternShape none db

theorem pass_sound : ∀ (m : MultiRoot) (db : DB),
    (singleRowPatternPass.run m).eval db = m.eval db := by
  intro m db
  exact preserves m db

theorem sound :
    "win.row-pattern-optimize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (singleRowPatternPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, pass_sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Concrete regression on this exact rewrite -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step singleRowPatternPass input = expected ∧
    expected.eval data = expectedRows ∧
    expected.validate sources = some [[.number], [.number], [.number]] := by
  decide

/-! ## Optimizer-level checks (real registry filtered by ID, `Optimizer.optimize` only) -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Valid negative controls: patterns the rule must not touch -/

/-- Multi-row pattern: no single-row reduction applies, plan and rows unchanged. -/
private def wideInput : MultiRoot :=
  ⟨[.matchRows [p, q] 0, .scan "txn"], [0]⟩

/-- Independent expected rows of the multi-row pattern over `data`: pairs `(x, y)` with
    `x > 2` and `y < 4`, which is the empty table here. -/
#guard Id.run do
  let req : OptimizationRequest := ⟨wideInput, sources, .exact, []⟩
  let some r := opt.optimize req | return false
  return r.plan == wideInput && r.cost == opt.objective wideInput &&
    r.execute data == [[]] &&
    r.plan.validate sources == some [[.number]]

/-- Zero-row pattern: `matchSequence []` is empty, and the rule does not rewrite it. -/
private def emptyPatternInput : MultiRoot :=
  ⟨[.matchRows [] 0, .scan "txn"], [0]⟩

#guard Id.run do
  let req : OptimizationRequest := ⟨emptyPatternInput, sources, .exact, []⟩
  let some r := opt.optimize req | return false
  return r.plan == emptyPatternInput && r.cost == opt.objective emptyPatternInput &&
    r.execute data == [[]] &&
    r.plan.validate sources == some [[.number]]

/-- A graph without any pattern node is left alone as well. -/
private def plainInput : MultiRoot := ⟨[.filter p 0, .scan "txn"], [0]⟩

#guard Id.run do
  let req : OptimizationRequest := ⟨plainInput, sources, .exact, []⟩
  let some r := opt.optimize req | return false
  return r.plan == plainInput && r.cost == opt.objective plainInput &&
    r.execute data == [[[3], [3], [5]]]

/-! ## Boundary rows, empty roots and a second positive variant -/

/-- Explicit acceptance of the boundary literal (strict `>`) and NULL. -/
theorem boundary :
    (test p [2], test p [3], test p [.null], test p [5]) =
      (false, true, false, true) := by decide

/-- The single-row pattern result on the boundary rows, by evaluation of the original plan. -/
theorem boundary_original :
    matchSequence [p] [[2], [3], [.null], [5]] = [[3], [5]] := by decide

/-- Empty database: the rewrite is still chosen, and every root is empty. -/
#guard Id.run do
  let db : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.execute db == [[], [], []] &&
    r.cost < opt.objective input

/-- All-filtered database: every root is empty. -/
#guard Id.run do
  let db : DB := fun _ => [[0], [1], [2]]
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.execute db == [[], [], []]

/-- Duplicate and NULL rows pass through the rewrite unchanged. -/
#guard Id.run do
  let db : DB := fun _ => [[3], [3], [.null], [.null], [2], [2]]
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == expected && r.execute db ==
    [[[3], [3]], [[3], [3]], [[3], [3]]]

/-- Positive variant: only a single pattern root, still selected by the real optimizer. -/
private def loneInput : MultiRoot := ⟨[.matchRows [p] 0, .scan "txn"], [0]⟩
private def loneExpected : MultiRoot := ⟨[.filter p 0, .scan "txn"], [0]⟩

#guard Id.run do
  let req : OptimizationRequest := ⟨loneInput, sources, .exact, []⟩
  let some r := opt.optimize req | return false
  return r.plan == loneExpected && r.cost < opt.objective loneInput &&
    r.execute data == [[[3], [3], [5]]] &&
    r.plan.validate sources == some [[.number]]

def evidence : Evidence :=
  ⟨"win.row-pattern-optimize", ``singleRowPattern, ``sound, ``Optimizer.optimize, ``regression,
   "Single-row MATCH_RECOGNIZE pattern (`matchRows [p]`) reduced to row-wise `filter` over a shared scan with repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinRowPatternOptimize
