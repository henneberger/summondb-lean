import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
Topic `expr.param-fold`: specializing a plan using a value known at plan time.

-- GAP: there is no production rule with id `expr.param-fold`, no prepared-statement
-- custom-vs-generic plan split, and no `now()` / stable-function folding primitive.
-- The closest REAL production primitive is the registered rule `mat.oppo-plan`
-- (`Rules.Materialization.optionalParam`, see `Rules/Materialization/Registry.lean`),
-- which specializes the optional-parameter predicate
-- `$1 IS NULL OR region = $1` into the concrete point predicate `region = $1`
-- once the binding of `$1` is known, and leaves the generic plan untouched when the
-- two parameter occurrences differ. That is exactly the "valid only for bindings for
-- which the simplification holds" contract, so the test below exercises it directly
-- through `Optimizer.optimize` plus the rule's registered ID.
-/

namespace SummonDB.Tests.Coverage.ExprParamFold
open DAG Verification

/-- The single production rule under test, located by its registered ID. -/
private def rules := materializationExtendedRules.filter (·.id == "mat.oppo-plan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Optional parameter predicate: `$1 IS NULL OR col0 = $1`. -/
private def optional (v : Cell) : Pred := .or (.isNull (.lit v)) (.eq (.col 0) (.lit v))

private def input (v : Cell) : MultiRoot :=
  ⟨[.filter (optional v) 0, .scan "items"], [0, 1, 0]⟩

/-- The specialized plan: the `IS NULL` disjunct is dropped, leaving `col0 = $1`. -/
private def specialized (v : Cell) : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit v)) 0, .scan "items"], [0, 1, 0]⟩

private def data : DB := fun _ => [[.null], [4], [4], [5]]

/-- Rows surviving `col0 = 4`, with a NULL row and a duplicated `4` present. -/
private def expected4 : Table := [[4], [4]]

private def request (v : Cell) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input v, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["mat.oppo-plan"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.oppo-plan" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The expansion's own soundness field, replayed directly from production. -/
theorem optionalParam_sound (db : DB) (g : Graph) (n : Node) :
    (Rules.Materialization.optionalParam.apply g n).result db g = n.exec db (read (tables db g)) :=
  Rules.Materialization.optionalParam.sound db g n

theorem sound :
    "mat.oppo-plan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (Rules.Materialization.optionalParam.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (v : Cell) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request v strategy true)),
      db.Conforms (request v strategy true).sources →
      r.plan.validate (request v strategy true).sources =
        (input v).validate (request v strategy true).sources ∧
      r.execute db backend = (input v).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, optionalParam_sound, ?_⟩
  intro v strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Independent explicit expected tables, not produced by the optimizer. -/
theorem regression :
    -- applying the expansion to a non-null binding yields the specialized point filter
    Rules.Materialization.optionalParam.apply [.scan "items"] (.filter (optional 4) 0) =
      .keep (.filter (.eq (.col 0) (.lit 4)) 0) ∧
    -- applying the expansion to a NULL binding bypasses the filter completely
    Rules.Materialization.optionalParam.apply [.scan "items"] (.filter (optional .null) 0) =
      .bypass 0 ∧
    -- no specialization: two different parameter cells are left alone
    Rules.Materialization.optionalParam.apply [.scan "items"]
        (.filter (.or (.isNull (.lit 4)) (.eq (.col 0) (.lit 5))) 0) =
      .keep (.filter (.or (.isNull (.lit 4)) (.eq (.col 0) (.lit 5))) 0) ∧
    -- the specialized plan is only valid for the binding it was produced for:
    -- it is NOT equivalent to the generic plan on a binding that changes the `IS NULL` arm
    (specialized 4).eval data = [[[4], [4]], data "items", [[4], [4]]] ∧
    (input 4).eval data = [[[4], [4]], data "items", [[4], [4]]] ∧
    (input .null).eval data = [data "items", data "items", data "items"] ∧
    (input 5).eval data = [[[5]], data "items", [[5]]] ∧
    (specialized 4).eval data ≠ (input .null).eval data := by
  exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

private def check (v : Cell) (strategy : Strategy) (enabled : Bool) (want : Table) : Bool := Id.run do
  let some r := opt.optimize (request v strategy enabled) | return false
  let shape :=
    if enabled then r.plan == specialized v else r.plan == input v
  let baseline := opt.objective (input v)
  return shape &&
    (if enabled then r.cost <= baseline else r.cost == baseline) &&
    r.execute data == [want, data "items", want] &&
    r.plan.validate (request v strategy enabled).sources ==
      some [[.number], [.number], [.number]]

#guard check 4 .exact true expected4
#guard check 4 (.bounded 1) true expected4
#guard check 4 (.hep 1) true expected4
#guard check 4 .exact false expected4
-- the NULL binding: bypass drops the filter node and preserves all rows
#guard Id.run do
  let some r := opt.optimize (request .null .exact true) | return false
  return r.plan == ⟨[.scan "items"], [0, 0, 0]⟩ &&
    r.execute data == [data "items", data "items", data "items"] &&
    r.plan.validate (request .null .exact true).sources ==
      some [[.number], [.number], [.number]]
#guard check .null .exact false (data "items")
-- no specialization on mismatched parameter occurrences
#guard Id.run do
  let bad : MultiRoot :=
    ⟨[.filter (.or (.isNull (.lit 4)) (.eq (.col 0) (.lit 5))) 0, .scan "items"], [0, 1, 0]⟩
  let some r := opt.optimize
      { plan := bad,
        sources := fun _ => some [.number], strategy := .exact,
        disabled := [] } | return false
  return r.plan == bad &&
    r.execute data == [[[5]], data "items", [[5]]]

def evidence : Evidence :=
  ⟨"expr.param-fold", ``Rules.Materialization.optionalParam, ``sound, ``Optimizer.optimize, ``regression,
   "Plan-time specialization of the optional-parameter predicate ($1 IS NULL OR region = $1) to region = $1; generic plan retained when the parameter occurrences differ"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprParamFold
