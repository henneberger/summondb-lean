import SummonDB.Rules.Window.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinJoinPushdown
open DAG Verification

private def rules := windowFamily.filter (·.id == "win.join-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null]]
  else if name == "rhs" then [[4]]
  else []

private def win : Window :=
  { functions := [.rowNumber] }

/-- Semi-join existence guard over a window on `lhs`, with a shared scan of `lhs` and repeated root. -/
private def input : MultiRoot :=
  ⟨[.join .semi (.const true) 0 2, .window win 0, .scan "lhs", .scan "rhs"],
   [0, 2, 0]⟩

private def pushed : MultiRoot :=
  ⟨[.window win 0, .join .semi (.const true) 1 2, .window win 0, .scan "lhs", .scan "rhs"],
   [0, 3, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["win.join-pushdown"] }

theorem registered : "win.join-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "win.join-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((windowGuard.toPass "win.join-pushdown").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (windowGuard.toPass "win.join-pushdown").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The rewrite fires only on a semi-join whose left input is a window node. -/
theorem regression :
    (windowGuard.apply [.window win 0, .scan "lhs", .scan "rhs"]
      (.join .semi (.const true) 0 2)) =
      ⟨[.window win 0, .join .semi (.const true) 1 2], 0⟩ ∧
    (windowGuard.apply [.scan "lhs", .scan "rhs"]
      (.join .inner (.const true) 0 1)) =
      .keep (.join .inner (.const true) 0 1) := by
  refine ⟨rfl, rfl⟩

private def expectedRows : List Table :=
  [[[1, 1], [.null, 2]], [[1], [.null]], [[1, 1], [.null, 2]]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return costOK &&
    r.execute data == expectedRows &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Empty right-hand side: the existence guard empties the joined output while preserving bare scan.
#guard input.eval (fun name => if name == "rhs" then [] else data name) ==
  [[], [[1], [.null]], []]

def evidence : Evidence :=
  ⟨"win.join-pushdown", ``windowGuard, ``sound, ``Optimizer.optimize, ``regression,
   "Semi-join existence guard pushed below an order-sensitive window"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinJoinPushdown
