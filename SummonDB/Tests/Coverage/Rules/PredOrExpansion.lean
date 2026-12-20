import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
## `pred.or-expansion` — contract test on the closest real production rule

There is no registered production rule with id `pred.or-expansion`.
The closest real production rule is `scalar.normalize` (`DAG.scalarNormalize`),
which normalizes `.filter` predicates while preserving exact three-valued
Kleene semantics (`Truth`), so UNKNOWN / NULL rows are preserved.
-/

namespace SummonDB.Tests.Coverage.PredOrExpansion
open DAG Verification

private def rules := normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def c0 : Expr := .col 0
private def c1 : Expr := .col 1

/-- `(a AND b) OR (a AND c)` — the shape named by the topic. -/
private def a : Pred := .gt c0 (.lit 1)
private def b : Pred := .eq c1 (.lit 1)
private def c : Pred := .eq c1 (.lit 5)

private def shape : Pred := .or (.and a b) (.and a c)

/-- The factored form: `a AND (b OR c)`. -/
private def factored : Pred := .and a (.or b c)

/-- Negative control: no shared conjunct. -/
private def nearMiss : Pred := .or a b

private def sources : Schemas := fun _ => some [.number, .number]
private def outSchema : Schema := [.number, .number]

private def input : MultiRoot := ⟨[.filter shape 0, .scan "lhs"], [0, 1, 0]⟩
private def factoredPlan : MultiRoot := ⟨[.filter factored 0, .scan "lhs"], [0, 1, 0]⟩
private def nearMissPlan : MultiRoot := ⟨[.filter nearMiss 0, .scan "lhs"], [0, 1, 0]⟩

private def data : DB := fun _ =>
  [[1, 1], [2, 1], [2, 5], [.null, 1], [2, .null], [2, 9], [2, 5], [.null, .null]]

private def expected : Table := [[2, 1], [2, 5], [2, 5]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else ["scalar.normalize"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "scalar.normalize" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Exact three-valued Kleene equivalence of `a AND (b OR c)` and `(a AND b) OR (a AND c)`
for every row, including NULL/UNKNOWN cases. -/
theorem factored_eval (r : Row) : factored.eval r = shape.eval r := by
  simp only [factored, shape, Pred.eval]
  generalize a.eval r = x; generalize b.eval r = y; generalize c.eval r = z
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> rfl

theorem sound :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (r : Row), factored.eval r = shape.eval r) ∧
    (∀ (m : MultiRoot) (db : DB), (scalarNormalize.run m).eval db = m.eval db) ∧
    (∀ (db : DB), factoredPlan.eval db = input.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, factored_eval, fun m db => scalarNormalize.preserves db m, ?_, ?_⟩
  · intro db
    simp [factoredPlan, input, MultiRoot.eval, evalRoots, DAG.read, tables, tabulate, Node.exec]
    congr 1; funext r; unfold test; rw [factored_eval]
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [outSchema, outSchema, outSchema] ∧
    factoredPlan.validate sources = some [outSchema, outSchema, outSchema] ∧
    nearMissPlan.validate sources = some [outSchema, outSchema, outSchema] ∧
    shape ≠ factored ∧
    shape ≠ nearMiss ∧
    (∀ (r : Row), factored.eval r = shape.eval r) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, factored_eval⟩

private def check (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input)
    (wantRows : Table := expected) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled plan) | return false
  let baseline := opt.objective plan
  let rows := r.execute data
  return r.plan.validate sources == some [outSchema, outSchema, outSchema] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline && r.plan == plan) &&
    rows == [wantRows, data "lhs", wantRows]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Negative control: `nearMiss` (`a OR b`, no shared conjunct) is valid and evaluates
identically under `scalar.normalize`. -/
private def nearMissExpected : Table := [[1, 1], [2, 1], [2, 5], [.null, 1], [2, .null], [2, 9], [2, 5]]
#guard check .exact true nearMissPlan nearMissExpected
#guard check .exact false nearMissPlan nearMissExpected

/- Boundary cases: empty input and single all-NULL row yield no surviving rows. -/
#guard input.eval (fun _ => []) == [[], [], []]
#guard factoredPlan.eval (fun _ => []) == [[], [], []]
#guard input.eval (fun _ => [[.null, .null]]) == [[], [[.null, .null]], []]
#guard factoredPlan.eval (fun _ => [[.null, .null]]) == [[], [[.null, .null]], []]

def evidence : Evidence :=
  ⟨"pred.or-expansion", ``scalarNormalize, ``sound, ``Optimizer.optimize, ``regression,
   "Kleene 3-valued factoring (a AND b) OR (a AND c) = a AND (b OR c) and scalar.normalize over a multi-root filter/scan plan with duplicate roots, NULLs, duplicates, empty and all-NULL inputs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredOrExpansion
