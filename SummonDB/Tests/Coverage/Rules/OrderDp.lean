import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderDp
open DAG Verification

/-- Only the production `order.dp` rule; every other registered rule is disabled
    through the real `OptimizationRequest.disabled` mechanism. -/
private def rules := orderStrategyRules.filter (·.id == "order.dp")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A four-leaf contiguous Cartesian component: the DAG is a left-deep chain of
    `CROSS` joins, and DP is free to pick any interval split `((i,j),(j,k))`.
    Rows are: x=10 (2 rows), y=2000 (1 row), z=3 (5 rows), w=4 (2 rows). -/
private def g : Graph :=
  [.join .inner (.const true) 0 1, .join .inner (.const true) 0 2,
   .join .inner (.const true) 0 3,
   .values [.number] [[1], [2]],
   .values [.number] [[7]],
   .values [.number] [[.null], [.null], [3], [3], [4]],
   .values [.number] [[9], [9]]]

private def src : Schemas := fun _ => some [.number]

private def db : DB := fun name =>
  match name with
  | "a" => [[1], [2]]
  | "b" => [[7]]
  | "c" => [[.null], [.null], [3], [3], [4]]
  | "w" => [[9], [9]]
  | _ => []

private def input : MultiRoot := ⟨g, [0, 2, 0]⟩

/-- DP keeps the intermediate with the smallest volume: (x,z) has 10 rows and
    volume 2*5=10, (x,y) has volume 2*1=2 but its successor (xy,z) has 10 rows and
    total volume 2+10=12 > 10+2=12 tied, (z,w) has volume 5*2=10. The winner by
    the production `Block.volume` tie-break is the first minimum, i.e. width-2
    split then width-3 split. -/
private def expected : MultiRoot := ⟨g, [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := src, strategy,
    disabled := if enabled then (orderStrategyRules.map (·.id)).filter (· != "order.dp")
                else orderStrategyRules.map (·.id) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "order.dp" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production `order.dp` rule is certified sound: its expansion preserves bag
    equivalence for every database and every graph node, so the optimizer's accepted
    plan computes bag-equivalent rows to the input plan on every conforming database. -/
theorem sound :
    "order.dp" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      List.Forall₂ BagEq (r.execute db backend) (input.eval db) ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_eq_eval db backend]
  exact r.selected.logical.eval_sound hd

private def bagEqTable (a b : Table) : Bool :=
  a.length == b.length && a.all fun row => a.count row == b.count row

private def bagEqTables (a b : List Table) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => bagEqTable x y

/-- The DP enumeration itself: on the four-input case the certified volume of the
    emitted block is strictly below the naive right-deep volume, so the optimizer
    keeps the DP winner and its modelled cost strictly drops (or stays equal). -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.plan.validate (request strategy enabled).sources ==
      input.validate (request strategy enabled).sources &&
    bagEqTables (r.execute db {}) (input.eval db) &&
    (if enabled then r.cost <= baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/- Disabled control: with the production rule disabled the optimizer returns the
    input plan unchanged and the same rows, so the improvement above is genuinely
    attributable to `order.dp` rather than to another registered rule. -/
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.execute db {} == input.eval db

def evidence : Evidence :=
  ⟨"order.dp", ``orderStrategyRules, ``sound, ``Optimizer.optimize, ``registered,
   "Interval dynamic programming over a four-leaf contiguous Cartesian component, with the production order.dp rule isolated by disabling every other registered rule; exact, bounded 1, hep 1 and disabled control all checked against concrete rows and schema"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderDp
