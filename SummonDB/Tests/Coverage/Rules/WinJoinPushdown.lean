import SummonDB.Optimizer
import SummonDB.Rules.Window.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinJoinPushdown
open DAG Verification

private def rules := windowFamily.filter (·.id == "win.join-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- A left side of two rows; the right side is a single-row existence witness. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null]]
  else if name == "rhs" then [[4]]
  else []

private def win : Window :=
  { functions := [.rowNumber] }

/-- Join over the window input, then a second window: repeated root 0 exercises sharing. -/
private def input : MultiRoot :=
  ⟨[.join .semi (.const true) 0 1, .window win 0, .scan "lhs", .scan "rhs"],
   [0, 2, 0]⟩

private def pushed : DAG.DAG :=
  [.window win 0, .join .semi (.const true) 0 1, .scan "lhs", .scan "rhs"]

private def expected : MultiRoot := ⟨pushed, [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["win.join-pushdown"] }

theorem registered : "win.join-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "win.join-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (windowGuard.toPass "win.join-pushdown").run m = m) ∧
    (∀ (m : MultiRoot) (db : DB) (g : Graph), g.valid → windowGuard.sound db g) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, fun m db g hg => windowGuard.sound db g, ?_⟩
  · exact windowGuard.preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The rewrite fires only on a semi-join whose local input is a window node. -/
theorem firing_shape :
    windowGuard.apply (DAG.Graph.single (.join .semi (.const true) 0 1))
      ⟨[.window win 0, .scan "lhs"], 0⟩ =
      ⟨[.window win 0, .join .semi (.const true) 0 1, .scan "lhs"], 0⟩ ∧
    windowGuard.apply (DAG.Graph.single (.scan "lhs")) ⟨[.scan "lhs"], 0⟩ =
      ⟨[.scan "lhs"], 0⟩ := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem window_guard_step :
    (let g := input.toGraph
     let p := (g, 0)
     (windowGuard.apply g p.2) = (expected.toGraph, 0)) =
    true := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [data "lhs", data "lhs", data "lhs"] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step windowGuard input = expected ∧
    expected.validate (request .exact true).sources = some [[.number], [.number], [.number]] := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Near miss: an inner join (not semi) is not a window-guard candidate. -/
#guard (windowGuard.apply (DAG.Graph.single (.join .inner (.const true) 0 1))
    ⟨[.window win 0, .scan "lhs"], 0⟩) == ⟨[.window win 0, .scan "lhs"], 0⟩

/-- Empty right-hand side: the existence guard empties the whole output. -/
#guard (MultiRoot.step windowGuard input).eval (fun name => if name == "rhs" then [] else data name) =
  []

def evidence : Evidence :=
  ⟨"win.join-pushdown", ``windowGuard, ``sound, ``Optimizer.optimize, ``regression,
   "Semi-join existence guard pushed below an order-sensitive window when the partition key determines the join key"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinJoinPushdown
