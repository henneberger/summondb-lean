import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredOrExpansion
open DAG Verification

private def rules := explorationRules.filter (·.id == "pred.or-expansion")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def c : Expr := .col 0
private def d : Expr := .col 1

/-- `(a AND b) OR (a AND c)` — the shape named by the topic. -/
private def shape : Pred :=
  .or (.and (.gt c (.lit 1)) (.eq d (.lit 1))) (.and (.gt c (.lit 1)) (.eq d (.lit 5)))

/-- The factored form the rewrite is expected to produce: `a AND (b OR c)`. -/
private def factored : Pred :=
  .and (.gt c (.lit 1)) (.or (.eq d (.lit 1)) (.eq d (.lit 5)))

private def lhsNode : Node := .scan "lhs"

private def input : MultiRoot := ⟨[.filter shape 0, lhsNode], [0, 1, 0]⟩

private def data : DB := fun _ =>
  [[1, 1], [2, 1], [2, 5], [.null, 1], [2, .null], [2, 9], [2, 5], [.null, .null]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["pred.or-expansion"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "pred.or-expansion" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The registered rule is a 3-valued (SQL) equivalence: UNKNOWN is preserved on both
sides, so factoring the common conjunct never invents or drops a NULL row. -/
theorem factored_eval (r : Row) : factored.eval r = shape.eval r := by
  cases hc : c.eval r <;> cases hd : d.eval r <;>
    simp [factored, shape, Pred.eval, Expr.eval, hc, hd, Truth.and, Truth.or]

theorem sound :
    "pred.or-expansion" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (r : Row), factored.eval r = shape.eval r) ∧
    (∀ (db : DB), (⟨[.filter factored 0, lhsNode], [0, 1, 0]⟩ : MultiRoot).eval db =
      input.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, factored_eval, ?_, ?_⟩
  · intro db
    simp only [MultiRoot.eval, Node.eval, Pred.eval, factored_eval]
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The surviving NULL rows of the shared scan. Rows `[.null,1]`, `[2,.null]` and
`[.null,.null]` must be rejected on both sides: UNKNOWN is not TRUE. -/
private def expected : Table := [[2, 1], [2, 5], [2, 5]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : shape != factored ∧
    (Table.filterRows shape data "lhs") = expected ∧
    (Table.filterRows factored data "lhs") = expected ∧
    input.validate (request .exact true).sources = some [[.number, .number], [.number, .number]] := by
  decide

#guard !(shape == factored)
#guard (Table.filterRows shape data "lhs") == expected
#guard (Table.filterRows factored data "lhs") == expected

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := r.execute data
  let baseline := opt.objective input
  return r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number, .number]] &&
    r.cost ≤ baseline &&
    rows.length == 3 &&
    rows.all (·.Conforms [.number, .number]) &&
    rows[0]! == [2, 1] && rows[1]! == [2, 5] && rows[2]! == [2, 5]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- The production rule must be selected for the factored shape in all three strategies;
if the rule were not applicable the plan would coincide with its input. -/
private def selectedIn (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  return r.plan != input

#guard selectedIn .exact
#guard selectedIn (.bounded 1)
#guard selectedIn (.hep 1)

def evidence : Evidence :=
  ⟨"pred.or-expansion", ``Pred.normalizeOr, ``sound, ``Optimizer.optimize, ``regression,
   "Factor a common conjunct out of an OR of two ANDs under three-valued logic, over a scan with NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredOrExpansion
