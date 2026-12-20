import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinFrameOptimize
open DAG Verification

/-! ## `win.frame-optimize`

`windowFrameOptimizeRule` optimizes a `.window` node. This file pins an
independent concrete regression for a `RANGE ... CURRENT ROW` frame on a
`COUNT(*)`-style aggregate and exercises the registered rule through
`Optimizer.optimize` only. -/

private def kind : String := "window.frame-optimize"

private def rules : List Rule := windowCandidateRules.filter (·.id == kind)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-- A single-key `ORDER BY` window with a peer-sensitive `RANGE` frame. -/
private def win : Window :=
  { partitionBy := [],
    order := [{ col := 0, descending := false, nullsFirst := false }],
    functions :=
      [.aggregate { fn := .count, distinct := false, filter := .const true, order := [] }
        (.range none (some 0))] }

/-- The expected simplified window: the frame becomes a `ROWS` frame. -/
private def expectedWin : Window :=
  { win with
    functions :=
      [.aggregate { fn := .count, distinct := false, filter := .const true, order := [] }
        (.rows none (some 0))] }

private def node : Node := .window win 0
private def expectedNode : Node := .window expectedWin 0

private def input : MultiRoot := ⟨[.scan "t", node], [1, 1]⟩
private def expectedPlan : MultiRoot := ⟨[.scan "t", expectedNode], [1, 1]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun _ => [[1], [.null], [1], [1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [kind] }

/-! ### Registered -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : kind ∈ standardRegistry.rules.map (·.id) := by decide

/-! ### Rewrite shape and independent regression rows -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rewrite_shape :
    (windowFrameOptimizeRule.apply [node] node).nodes = [expectedNode] ∧
    (windowFrameOptimizeRule.apply [node] node).output = 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rewrite_eval :
    input.eval data = expectedPlan.eval data := by decide

/-! ### Preservation for every database -/

theorem rule_sound :
    ∀ (db : DB) (g : Graph) (n : Node),
      (windowFrameOptimizeRule.apply g n).result db g = n.exec db (read (tables db g)) :=
  windowFrameOptimizeRule.sound

theorem pass_preserves :
    ∀ (m : MultiRoot) (db : DB),
      ((windowFrameOptimizeRule.toPass kind).run m).eval db = m.eval db :=
  fun m db => (windowFrameOptimizeRule.toPass kind).preserves db m

/-- Every alternative produced by the registered rule preserves semantics. -/
theorem alternatives_preserve :
    ∀ {s : Schemas} (p : CertifiedPlan s) (a : Alternative p),
      a ∈ rules.flatMap (·.generate p) → a.output.dag.Equivalent p.dag := by
  intro s p a _; exact a.preserves

/-! ### Optimizer validation, execution and typed execution -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem optimizer_sound :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Concrete regressions through `Optimizer.optimize` -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan else r.plan == input
  let costOK :=
    if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == expectedPlan.eval data &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Negative: an already-`ROWS` frame is not rewritten again. -/
private def rowsWin : Window :=
  { win with
    functions :=
      [.aggregate { fn := .count, distinct := false, filter := .const true, order := [] }
        (.rows none (some 0))] }

#guard (windowFrameOptimizeRule.apply [.window rowsWin 0] (.window rowsWin 0)).nodes ==
  [.window rowsWin 0]

/-- Negative: a keyless ranking window is untouched by frame simplification. -/
private def rankWin : Window :=
  { partitionBy := [], order := [], functions := [.rank] }

#guard (windowFrameOptimizeRule.apply [.window rankWin 0] (.window rankWin 0)).nodes ==
  [.window rankWin 0]

def evidence : Evidence :=
  ⟨kind, ``windowFrameOptimizeRule, ``rule_sound, ``Optimizer.optimize, ``rewrite_shape,
   "Peer-sensitive RANGE frame on a frame-insensitive window aggregate simplified to equivalent ROWS frame"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinFrameOptimize
