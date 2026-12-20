import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Tests.Coverage.Rules

namespace SummonDB.Tests.Coverage.ExprArithSimplify
open DAG Verification

/-- The real production rule under audit, isolated by ID. -/
private def rules := expressionRules.filter (·.id == "expr.arith-simplify")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A conforming source schema: the filtered column is numeric and nullable. -/
private def sources : Schemas := fun _ => some [.number]

private def col : Expr := .col 0
private def lit (n : Int) : Expr := .lit (.number n)

/-- `x + 1 > 5`; the rewrite must expose the lone indexable column `x > 4`. -/
private def arithmeticPred (n : Int) (k : Int) : Pred :=
  .gt (.add col (lit n)) (lit k)

private def input (p : Pred) : MultiRoot :=
  ⟨[.filter p 0, .scan "items"], [0, 1, 0]⟩

/-- NULL, duplicate and boundary values around the tightened bound. -/
private def data : DB := fun _ => [[3], [4], [.null], [4], [5], [6]]

private def expectedRows (k : Int) : Table :=
  data "items".filter fun row =>
    match row with
    | [.number v] => decide (v > k)
    | _ => false

private def request (p : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p, sources, strategy,
    disabled := if enabled then [] else ["expr.arith-simplify"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "expr.arith-simplify" ∈ standardRegistry.rules.map (·.id) := by decide

/--
General semantics: the registered rule's local predicate rewriting preserves evaluation
for every conforming database, and optimizer execution under any strategy agrees with
the original plan while remaining type-correct.
-/
theorem sound :
    "expr.arith-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (db : DB), db.Conforms sources →
      (typedSimplify sources).run (filterPlan p) |>.eval db = filterPlan p |>.eval db) ∧
    ∀ (p : Pred) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request p strategy true)),
      db.Conforms (request p strategy true).sources →
      r.plan.validate (request p strategy true).sources =
        input p |>.validate (request p strategy true).sources ∧
      r.execute db backend = input p |>.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro p db hd
    exact (typedSimplify sources).preserves db hd (filterPlan p)
  · intro p strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Direct soundness of the arithmetic comparison rearrangement at the note level. -/
theorem comparisonRearranged :
    Pred.normalizeArithCmp (.gt (.add col (lit 1)) (lit 5)) = some (.gt col (lit 4)) ∧
    Pred.normalizeArithCmp (.gt (.add col (lit 1)) (lit 3)) = some (.gt col (lit 2)) := by
  decide

theorem comparisonSound :
    ∀ (db : DB), db.Conforms sources →
      (Pred.normalizeArithCmp (.gt (.add col (lit 1)) (lit 5))).map
          (fun p => MultiRoot.evalFilter p db "items") =
        some (data "items".filter fun row =>
          match row with | [.number v] => decide (v > 4) | _ => false) := by
  intro db hd
  exact Pred.normalizeArithCmp_eval hd _ (by decide)

/-- Arithmetic identities must fire as well (add-zero, mul-one, nonnumeric absorption). -/
theorem identities :
    Expr.elimIdentity (.add col (lit 0)) = Expr.simplify (.add col (lit 0)) ∧
    Expr.elimIdentity (.mul col (lit 1)) = Expr.simplify (.mul col (lit 1)) ∧
    Expr.absorbNonNum (.sub (.lit (.string "s")) col) = Expr.simplify (.sub (.lit (.string "s")) col) := by
  decide

/-- Near misses: non-identity constants must not be absorbed, and non-arithmetic
predicates must leave the optimizer untouched. -/
private def nearMisses : List (Expr × Bool) :=
  [(.add col (lit 1), true), (.mul col (lit 2), true), (.sub col (lit 0), true)]

theorem nearMissContract :
    nearMisses.all (fun (e, _) => Expr.simplify e == e) = true ∧
    Expr.simplify (.sub (.lit (.number 3)) (.lit (.number 2))) == .lit (.number 1) := by
  decide

private def expectedPlan (k : Int) : MultiRoot :=
  ⟨[.filter (.gt col (lit k)) 0, .scan "items"], [0, 1, 0]⟩

private def expectedFilter : Pred := .gt col (lit 4)

/-- Pinned nonvacuous regression: exact registered rewrite shape and schema. -/
theorem regression :
    let out := MultiRoot.step (typedSimplify sources) (input (arithmeticPred 1 5))
    out == expectedPlan 4 ∧
    out.validate sources == some [[.number], [.number], [.number]] ∧
    (filterPlan (arithmeticPred 1 5)).validate sources == some [[.number], [.number], [.number]] := by
  decide

/-- A second positive: shift by -3 and tighten into `x > 7`. -/
theorem regressionShifted :
    MultiRoot.step (typedSimplify sources) (input (arithmeticPred (-3) 4)) ==
      expectedPlan 7 ∧
    (filterPlan (arithmeticPred (-3) 4)).validate sources == some [[.number], [.number], [.number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (n k : Int) : Bool := Id.run do
  let some r := opt.optimize (request (arithmeticPred n k) strategy enabled) | return false
  let rewritten := enabled && n != 0
  let target := if rewritten then expectedPlan (k - n) else input (arithmeticPred n k)
  let baseline := opt.objective (input (arithmeticPred n k))
  return r.plan == target &&
    r.execute data == [expectedRows (if rewritten then k - n else k), data "items",
      expectedRows (if rewritten then k - n else k)] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if rewritten then r.cost < baseline else r.cost == baseline)

#guard check .exact true 1 5
#guard check (.bounded 1) true 1 5
#guard check (.hep 1) true 1 5
#guard check .exact false 1 5
#guard check .exact true (-3) 4
#guard check (.bounded 1) true (-3) 4
#guard check (.hep 1) true (-3) 4
#guard check .exact false (-3) 4

/-- NULL-only and empty databases under the rewritten plan. -/
#guard Id.run do
  let some r := opt.optimize (request (arithmeticPred 1 5) .exact true) | return false
  let nulls : DB := fun _ => [[.null], [.null]]
  let empty : DB := fun _ => []
  return r.execute nulls == [[], [[.null], [.null]], []] &&
    r.execute empty == [[], [], []] &&
    r.plan == expectedPlan 4

/-- Repeated roots and a shared consumer: the tightened filter feeds both roots. -/
#guard Id.run do
  let shared : MultiRoot := ⟨[.filter (.gt col (lit 4)) 0, .filter (.gt col (lit 2)) 0,
    .scan "items"], [0, 2, 0, 2]⟩
  let some r := opt.optimize
    ({ plan := shared, sources, strategy := .exact, disabled := [] } :
      OptimizationRequest) | return false
  return r.plan == shared && r.execute data ==
    [expectedRows 4, expectedRows 2, data "items", expectedRows 4, expectedRows 2]

/-- Near-miss DB rows (non-numeric payloads in a mixed source) must not be selected. -/
private def mixed : DB := fun _ => [[.number 4], [.string "4"], [.number 5], [.null]]

#guard Id.run do
  let some r := opt.optimize (request (arithmeticPred 1 5) .exact true) | return false
  return r.execute mixed == [[.number 5], mixed "items", [.number 5]]

def evidence : Evidence :=
  ⟨"expr.arith-simplify", ``Pred.normalizeArithCmp, ``sound, ``Optimizer.optimize, ``regression,
   "Arithmetic identities and comparison rearrangement exposing an indexable column, with NULL, duplicate, empty and mixed-type rows under exact/bounded/hep/disabled strategies"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprArithSimplify
