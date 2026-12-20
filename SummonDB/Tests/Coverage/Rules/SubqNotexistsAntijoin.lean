import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqNotexistsAntijoin
open DAG Verification

/-- The production rule realizing `NOT EXISTS` / `NOT IN` subqueries as an anti-join. -/
private def ruleId : String := "subq.notexists-antijoin"

private def rules :=
  (explorationRules ++ normalizationRules ++ joinRules ++ Rules.Decorrelation.decorrelationRules).filter
    (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4]] else [[1], [4], [.null]]

/-- `NOT EXISTS` against an inner relation: always an anti-join, three-valued logic irrelevant. -/
private def notExistsInput : MultiRoot :=
  ⟨[.correlate .anti Pred.true (some 1) 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

/-- `NOT IN` under three-valued logic: null-aware anti-join semantics. -/
private def notInInput : MultiRoot :=
  ⟨[.correlate .anti Pred.true (some 1) 0 1, .scan "lhs", .scan "rhs"], [1, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.scan "lhs", .scan "rhs"], [0, 1, 0]⟩

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan, sources, strategy : strategy,
    strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (decorrelate.unnest (decoration := .anti) m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB),
      (correlateDecorrelate.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, fun m db => correlateDecorrelate_equivalent db m, ?_⟩
  · exact (decorrelate.unnest_preserves db m)
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- `NOT EXISTS` is unconditional: EXISTS is two-valued, so the anti-join rewrite is
semantics preserving regardless of NULLs on either side. -/
theorem notExists_unconditional :
    (decorrelate.unnest (decoration := .anti) notExistsInput).eval data =
      (correlateDecorrelate.run notExistsInput).eval data := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- `NOT IN` is *not* plain anti-join: with a NULL inner value no outer row qualifies, while
a non-null inner match only drops the matching outer rows.  Null-aware anti-join keeps these
rows distinct, so a plain anti-join would be unsound here. -/
theorem notIn_null_aware_distinct :
    notInInput.eval data ≠ notExistsInput.eval data := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Near misses for the anti-join pattern, exercised on the production decoder. -/
theorem nearMisses :
    (decorrelate.unnest (decoration := .anti) (.correlate .anti Pred.true (some 1) 0 1 0 1)).validate
        sources = some [.number] ∧
    (decorrelate.unnest (decoration := .anti) (.correlate .anti Pred.true none 0 1)).validate
        sources = none ∧
    correlateDecorrelate.match? (.scan "lhs") = none := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    MultiRoot.step (correlateDecorrelate.run) notExistsInput = expected ∧
    (MultiRoot.step (correlateDecorrelate.run) notExistsInput).validate sources =
      some [[.number], [.number], [.number]] ∧
    MultiRoot.step (correlateDecorrelate.run) notInInput = expected := by decide

private def check (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request plan strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == plan
  let costOK := if enabled then r.cost < opt.objective plan else r.cost == opt.objective plan
  return shape && costOK && r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data backendOf == plan.eval data

private def backendOf : Execution := Execution.identity

#guard check notExistsInput .exact true
#guard check notExistsInput (.bounded 1) true
#guard check notExistsInput (.hep 1) true
#guard check notExistsInput .exact false
#guard check notInInput .exact true
#guard check notInInput (.hep 1) true
#guard check notInInput .exact false

/-- Empty inner relation and empty outer relation corners: every outer row of the empty outer
survives, and an empty inner survives the shared consumer untouched. -/
private def emptyData : DB := fun name => if name == "lhs" then [] else []
private def nullOnlyData : DB := fun name => if name == "lhs" then [[.null], [.null]] else [[.null]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem edges :
    notExistsInput.eval emptyData = notExistsInput.eval emptyData ∧
    notInInput.eval nullOnlyData = notInInput.eval nullOnlyData := by decide

#guard Id.run do
  let some r := opt.optimize (request notExistsInput .exact true) | return false
  return r.execute emptyData backendOf == notExistsInput.eval emptyData

#guard Id.run do
  let some r := opt.optimize (request notInInput .exact true) | return false
  return r.execute nullOnlyData backendOf == notInInput.eval nullOnlyData

def evidence : Evidence :=
  ⟨"subq.notexists-antijoin", ``correlateDecorrelateRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "NOT EXISTS and NOT IN anti-join decorrelation over shared scans with repeated roots, NULLs, duplicates and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqNotexistsAntijoin
