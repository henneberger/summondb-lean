import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprOrToSaop
open DAG Verification

private def ruleId : String := "expr.or-to-saop"

private def rules := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "orders" then [[1], [1], [.null], [2], [3], [3], [5]] else []

private def eqOr (x y : Int) : Pred :=
  .or (.eq (.col 0) (.lit (.number x))) (.eq (.col 0) (.lit (.number y)))

private def input (p : Pred) : MultiRoot :=
  ⟨[.filter p 0, .scan "orders"], [0, 1, 0]⟩

private def rewritten (xs : List Int) : MultiRoot :=
  ⟨[.filter (.in (.col 0) (.list (xs.map fun x => .number x))) 0, .scan "orders"], [0, 1, 0]⟩

private def request (p : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def orderSchema : Schema := [.number]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
        (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def probe : Pred := eqOr 1 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression : MultiRoot.step (explorationRules.find? (·.id == ruleId) |>.get (by decide)).run
      (input probe) = rewritten [1, 2] ∧
    (rewritten [1, 2]).validate sources = some [orderSchema, orderSchema, orderSchema] ∧
    (input probe).validate sources = some [orderSchema, orderSchema, orderSchema] ∧
    (rewritten [1, 2]).eval data = (input probe).eval data := by decide

private def check (strategy : Strategy) (enabled : Bool) (xs : List Int) : Bool := Id.run do
  let p := xs.foldr (fun x acc => .or (.eq (.col 0) (.lit (.number x))) acc) (.const false)
  let p :=
    match xs with
    | [] => .const false
    | [a] => .eq (.col 0) (.lit (.number a))
    | a :: b :: rest =>
      rest.foldl (fun acc z => .or acc (.eq (.col 0) (.lit (.number z))))
        (.or (.eq (.col 0) (.lit (.number a))) (.eq (.col 0) (.lit (.number b))))
  let some r := opt.optimize (request p strategy enabled) | return false
  let shape := if enabled then r.plan == rewritten xs else r.plan == input p
  let costOK := if enabled then r.cost < opt.objective (input p) || xs.length < 2
    else r.cost == opt.objective (input p)
  return shape && costOK && r.execute data == (input p).eval data &&
    r.plan.validate sources == some [orderSchema, orderSchema, orderSchema]

#guard check .exact true [1, 2]
#guard check .exact true [1, 2, 3]
#guard check .exact true [1, 2, 3, 5]
#guard check (.bounded 1) true [1, 2]
#guard check (.bounded 1) true [1, 2, 3, 5]
#guard check (.hep 1) true [1, 2]
#guard check (.hep 1) true [1, 2, 3, 5]
#guard check .exact false [1, 2]
#guard check .exact false [1, 2, 3, 5]

#guard Id.run do
  let p := eqOr 1 2
  let some r := opt.optimize (request p .exact true) | return false
  return r.plan == rewritten [1, 2] && r.execute data == (input p).eval data

#guard Id.run do
  let p := .or (.eq (.col 0) (.lit (.number 1))) (.eq (.col 1) (.lit (.number 2)))
  let some r := opt.optimize (request p .exact true) | return false
  return r.plan == input p && r.execute data == (input p).eval data

#guard Id.run do
  let p := eqOr 1 1
  let some r := opt.optimize (request p .exact true) | return false
  return r.execute data == (input p).eval data

#guard Id.run do
  let p := .or (.eq (.col 0) (.lit (.number 1))) (.and (.eq (.col 0) (.lit (.number 2)))
      (.eq (.col 0) (.lit (.number 3))))
  let some r := opt.optimize (request p .exact true) | return false
  return r.plan == input p && r.execute data == (input p).eval data

def evidence : Evidence :=
  ⟨ruleId, ``Pred.inListSafe, ``sound, ``Optimizer.optimize, ``regression,
   "OR of single-column equalities collapses to membership against a literal list; repeated roots, shared scan, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprOrToSaop
