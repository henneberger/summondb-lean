import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `expr.arith-simplify` — arithmetic identities and comparison rearrangement

`expr.arith-simplify` is a documented coverage topic, **not** a registered rule ID: the
registered list is `DAG.standardRegistry.rules`, and `normalizationRules` /
`scalarWave08Rules` / `storageFamily` contain no `"expr.arith-simplify"` entry.
The production feature behind the topic is the arithmetic comparison rearrangement
`Pred.normalizeArithCmp` (`x + 1 > 5 ⇒ x > 4`), which is exercised by the registered
`"scalar.normalize"` pass (`DAG.scalarNormalize` = `DAG.filterReduction.localRule`,
whose filter-context acceptance is `Pred.reduceFilter`).

-- GAP: no production rule ID "expr.arith-simplify". Date-arith simplification and
-- general arithmetic-identity folding (add-zero, mul-one) are not implemented as a
-- registered rule; `Expr.reduce` only folds literal-literal arithmetic. The test below
-- therefore pins the real primitive (`Pred.normalizeArithCmp` / `Pred.reduceFilter`)
-- plus the registered pass that carries it.
-/

namespace SummonDB.Tests.Coverage.ExprArithSimplify
open DAG Verification

/-- The real registered rule that carries arithmetic comparison rearrangement. -/
private def rules := normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def col : Expr := .col 0
private def lit (n : Int) : Expr := .lit (.num (n : ℚ))

/-- `x + 1 > 5` — the witness predicate of the coverage topic. -/
private def input : MultiRoot :=
  ⟨[.filter (.gt (.add col (lit 1)) (lit 5)) 0, .scan "items"], [0, 1, 0]⟩

/-- `x > 4` — the rearranged, indexable comparison. -/
private def rearranged : Pred := .gt col (lit 4)

private def simplified : MultiRoot :=
  ⟨[.filter rearranged 0, .scan "items"], [0, 1, 0]⟩

/-- NULL, duplicate and boundary values around the tightened bound `4`. -/
private def data : DB := fun _ => [[3], [4], [.null], [4], [5], [6]]

private def expected : Table := [[5], [6]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan := plan, sources, strategy,
    disabled := if enabled then [] else ["scalar.normalize"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "scalar.normalize" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The topic ID itself is NOT a registered rule, so the coverage entry cannot claim it. -/
theorem notRegistered : "expr.arith-simplify" ∉ standardRegistry.rules.map (·.id) := by decide

/--
General soundness of the production primitive: the isolated-rearrangement step and the
filter-context reduction are 3-valued equivalent on every row, the registered pass
preserves evaluation of every multi-root plan, and optimizer execution under any
strategy agrees with the original plan while remaining schema-correct.
-/
theorem sound :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (r : Row) (p : Pred), p.normalizeArithCmp.eval r = p.eval r) ∧
    (∀ (r : Row) (p : Pred), test p.reduceFilter r = test p r) ∧
    (∀ (m : MultiRoot) (db : DB), (scalarNormalize.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun r p => Pred.normalizeArithCmp_eval r p,
    fun r p => Pred.reduceFilter_test p r, fun m db => scalarNormalize.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The rearrangement fires exactly on the topic witness and on a negative shift,
and is a no-op on the already-isolated comparison. -/
theorem rearrange :
    Pred.normalizeArithCmp (.gt (.add col (lit 1)) (lit 5)) = rearranged ∧
    Pred.normalizeArithCmp (.gt (.add col (lit (-3))) (lit 4)) = .gt col (lit 7) ∧
    Pred.normalizeArithCmp (.gt col (lit 4)) = rearranged := by
  unfold Pred.normalizeArithCmp col lit rearranged
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change Pred.gt (.col 0) (.lit (.num ((5 : ℚ) - 1))) = Pred.gt (.col 0) (.lit (.num 4))
    congr 3
    rw [show (5 : ℚ) = ((5 : Int) : ℚ) from rfl, show (1 : ℚ) = ((1 : Int) : ℚ) from rfl,
        show (4 : ℚ) = ((4 : Int) : ℚ) from rfl, ← Rat.intCast_sub]
    rfl
  · change Pred.gt (.col 0) (.lit (.num ((4 : ℚ) - (-3)))) = Pred.gt (.col 0) (.lit (.num 7))
    congr 3
    rw [show (4 : ℚ) = ((4 : Int) : ℚ) from rfl, show (-3 : ℚ) = ((-3 : Int) : ℚ) from rfl,
        show (7 : ℚ) = ((7 : Int) : ℚ) from rfl, ← Rat.intCast_sub]
    rfl
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Pinned regression: `Pred.normalizeArithCmp` produces exactly `x > 4`, keeps root count and
order, preserves schemas, and the stored data is filtered to `[5], [6]`. -/
theorem regression :
    Pred.normalizeArithCmp (.gt (.add col (lit 1)) (lit 5)) = rearranged ∧
    input.validate (request .exact true).sources = some [[.number], [.number], [.number]] ∧
    simplified.validate (request .exact true).sources = some [[.number], [.number], [.number]] ∧
    simplified.eval data = [expected, data "items", expected] :=
  ⟨rearrange.1, by decide, by decide, by decide⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Independently computed expectation: filtering the raw table by `x + 1 > 5` by hand. -/
theorem expectedTable : expected = [[5], [6]] ∧
    data "items" = [[3], [4], [.null], [4], [5], [6]] ∧
    -- shared consumer: the same source feeds both roots of the plan
    simplified.roots = [0, 1, 0] := by
  refine ⟨by decide, by decide, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input)
    (want : MultiRoot := simplified) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled plan) | return false
  let shape := if enabled then r.plan == want else r.plan == plan
  let costOK := if enabled then r.cost <= opt.objective plan else r.cost == opt.objective plan
  return shape && costOK &&
    r.execute data == [expected, data "items", expected] &&
    r.plan.validate (request strategy enabled plan).sources ==
      some [[.number], [.number], [.number]]

#guard MultiRoot.step scalarNormalize input == simplified
#guard MultiRoot.step scalarNormalize simplified == simplified
#guard (MultiRoot.step scalarNormalize input).validate (request .exact true).sources ==
    some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check .exact true simplified simplified

-- Near misses: a non-literal operand is left alone; `x + 0 > 5` is NOT rewritten to
-- `x > 5` by `normalizeArithCmp` (only a numeric literal constant is moved), and a negative
-- multiplier flips the sense instead of moving the constant to the right.
#guard Pred.normalizeArithCmp (.gt (.add (.col 0) (.col 1)) (lit 5)) ==
    .gt (.add (.col 0) (.col 1)) (lit 5)
#guard Pred.normalizeArithCmp (.gt (.mul (.col 0) (lit 2)) (lit 6)) == .gt (.col 0) (lit 3)
#guard Pred.normalizeArithCmp (.gt (.mul (.col 0) (lit (-2))) (lit 6)) ==
    .gt (lit (-3)) (.col 0)
#guard Pred.normalizeArithCmp (.gt (.mul (.col 0) (lit 0)) (lit 6)) ==
    .gt (.mul (.col 0) (lit 0)) (lit 6)

-- Empty and NULL-only databases under the rearranged plan.
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let nulls : DB := fun _ => [[.null], [.null]]
  let empty : DB := fun _ => []
  return r.plan == simplified &&
    r.execute nulls == [[], [[.null], [.null]], []] &&
    r.execute empty == [[], [], []]

-- Repeated roots and a shared consumer: the tightened filter feeds both repeated roots.
#guard Id.run do
  let shared : MultiRoot :=
    ⟨[.filter (.gt (.add col (lit 1)) (lit 5)) 0, .scan "items"], [0, 1, 0, 1]⟩
  let some r := opt.optimize
    ({ plan := shared, sources, strategy := .exact, disabled := [] } :
      OptimizationRequest) | return false
  let want : MultiRoot := ⟨[.filter rearranged 0, .scan "items"], [0, 1, 0, 1]⟩
  return r.plan == want &&
    r.execute data == [expected, data "items", expected, data "items"]

/-- Non-numeric payloads never satisfy the comparison, so they are never selected. -/
private def mixed : DB := fun _ => [[.num 4], [.text "4"], [.num 5], [.null]]

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute mixed == [[[.num 5]], mixed "items", [[.num 5]]]

-- The primitive itself is total on a non-arithmetic predicate: `gt` between a text
-- literal and a column is left untouched, and `const` predicates are untouched.
#guard Pred.normalizeArithCmp (.gt (.lit (.text "a")) (.col 0)) ==
    .gt (.lit (.text "a")) (.col 0)
#guard Pred.normalizeArithCmp (.const false) == .const false
#guard Pred.normalizeArithCmp .unknown == .unknown

def evidence : Evidence :=
  ⟨"expr.arith-simplify", ``Pred.normalizeArithCmp, ``sound, ``Optimizer.optimize, ``regression,
   "Arithmetic comparison rearrangement (x+1>5 => x>4) via the registered scalar.normalize pass, with NULL, duplicate, empty, repeated-root and mixed-type rows under exact/bounded/hep/disabled strategies; date-arith and identity folding are absent from production"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprArithSimplify
