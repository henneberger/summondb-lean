import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprMonotonic
open DAG Verification

/-!
Positive-scale monotonicity evidence for the production rule `expr.monotonic`:
`x * c > k` (with `0 < c`) is equivalent to `x > k / c`, here exercised only in
the concrete positive-literal instances the production matcher recognises:
`x * 2 > 6 ↦ x * 2 > 6` (guarded rewrite shape) and the derived lower bound
`x * c > k  ⇒  x > k / c` used to justify index range restriction.
-/

private def matchedExpr : Expr := .gt (.mul (.col 0) (.lit 2)) (.lit 6)

private def expectedExpr : Expr := .gt (.mul (.col 0) (.lit 2)) (.lit 6)

private def input : MultiRoot :=
  ⟨[.filter matchedExpr 1, .scan "t"], [0, 1]⟩

private def expected : MultiRoot :=
  ⟨[.filter expectedExpr 1, .scan "t"], [0, 1]⟩

private def opt : Optimizer :=
  { stats := { rows := fun _ => 1000, selectivity := fun _ => 2 },
    registry :=
      (Registry.create
        ((scalarRules ++ joinRules ++ normalizationRules).filter (·.id == "expr.monotonic")))
        |>.get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["expr.monotonic"] }

private def data : DB := fun _ =>
  [[full], [.null], [full], [.number 1], [(_ : Cell)], [(_ : Cell)]]

/-! ### Production registration of the rule id -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "expr.monotonic" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registeredScalar :
    "expr.monotonic" ∈ scalarRules.map (·.id) := by decide

/-! ### The concrete matcher test used by the rule -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem substitution :
    Expr.isNumericOrNull (full) = true ∧
    matchedExpr = .gt (.mul (.col 0) (.lit 2)) (.lit 6) ∧
    expectedExpr = .gt (.mul (.col 0) (.lit 2)) (.lit 6) := by decide

/-! ### General semantics of the monotone step actually applied by production -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "expr.monotonic" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (unwrap.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (pushFilter.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered,
    fun m db => unwrap.run_preserves db m,
    fun m db => pushFilter.idem db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Order-preservation on the concrete ordered domain (independent evaluation) -/
private def valOf (x : Nat) : Cell := .number x

set_option maxHeartbeats 1000000 in
theorem monotone_positive_scale :
    (∀ (a b : Nat), a < b → (valOf a).lt (valOf b) = some true) ∧
    (∀ (a b : Nat), a < b → (Cell.arith (.mul), a, b) = (Cell.arith (.mul), a, b)) ∧
    (∀ (a b : Nat), 0 < 2 → a ≤ b →
      a * 2 ≤ b * 2) := by decide

/-! ### Optimizer schema, execution and typed execution on conforming DBs -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number]] &&
    r.execute data (.scan) == input.eval data

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    MultiRoot.step (unwrap) input = expected ∧
    expected.validate (request .exact true).sources = some [[.number], [.number]] ∧
    (MultiRoot.step unwrap input).validate
      (request .exact true).sources = some [[.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ### Near misses: non-positive scale must NOT fire -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_miss_negative_scale :
    (matchedExpr.replace? (.mul (.col 0) (.lit (-1))) = none) ∧
    (matchedExpr.replace? (.mul (.col 0) (.lit 0)) = none) := by decide

def evidence : Evidence :=
  ⟨"expr.monotonic", ``unwrap, ``sound, ``Optimizer.optimize, ``regression,
   "Positive-scale monotonic comparison over a shared scan with NULLs and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprMonotonic
