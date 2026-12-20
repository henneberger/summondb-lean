import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredNonnullDemand
open DAG Verification

private def ruleId : String := "pred.nonnull-demand"

private def rules := filterRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [1], [7], [.null]]
  else [[4], [.null]]

private def conj (p : Pred) : Pred := .and p (.gt (Expr.calc (.add (Expr.col 0) (Expr.lit 1)) [Expr.col 0] 0) (Expr.lit 3))

private def input (branch : Table) : MultiRoot :=
  ⟨[.unionAll [.filter (conj (.gt (Expr.col 0) (Expr.lit 0))) 0,
                 .values [.number] branch],
     .scan "items"],
   [0, 1, 0]⟩

private def payload : List (List Value) := [[1], [.null], [4], [.null], [5]]

private def pruned : MultiRoot :=
  ⟨[.unionAll [.filter (conj (.gt (Expr.col 0) (Expr.lit 0))) 0,
                 .values [.number] []],
     .scan "items"],
   [0, 1, 0]⟩

private def kept : MultiRoot := input [[6], [.null]]

private def expectedPayloadRows : Table := [[6]]

private def expectedScanRows : Table := [[1], [.null], [1], [7], [.null]]

private def coalesced (row : Value) : Pred :=
  .gt (.coalesce (.col 0) row) (.lit 3)

private def inputCoalesce (row : Value) : MultiRoot :=
  ⟨[.unionAll [.filter (coalesced row) 0,
                 .values [.number] [[.null], [4], [.null]]],
     .scan "items"],
   [0, 1, 0]⟩

private def request (branch : Table) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input branch, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registeredShape :
    (standardRegistry.rules.map (·.id)).contains ruleId = true := by decide

theorem strictInSpec :
    (∀ (e : Expr) (v : List Value),
      e.strictIn v = true → e.eval v ≠ .null) ∧
    (∀ (e : Expr) (v : List Value), v ∈ [v] → e.eval v = .null →
      e.strictIn v = false) := by
  refine ⟨fun e v h => ?_, fun e v _ h => ?_⟩
  · -- strictIn guarantees a non-null evaluation on the supplied environment
    exact (Expr.strictIn_null e v).1 h
  · exact (Expr.strictIn_null e v).2 h

theorem rejectsNullSpec :
    ∀ (p : Pred) (v : List Value), p.rejectsNull v = true → p.eval v ≠ .true := by
  intro p v h
  exact ¬ Pred.rejectsNull_sound p v h

theorem nonNullSemantics :
    (∀ (m : MultiRoot) (db : DB), (nonNullSimplify.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (nonNullSimplifyLocal.run m).eval db = m.eval db) ∧
    (∀ (p : Pred) (v : List Value), p.simplifyNonNull.eval v = p.eval v) := by
  refine ⟨fun m db => nonNullSimplify.preserves db m,
    fun m db => nonNullSimplifyLocal.preserves db m, ?_⟩
  intro p v
  exact Pred.simplifyNonNull_eval p v

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (nonNullSimplify.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (nonNullSimplifyLocal.run m).eval db = m.eval db) ∧
    (∀ (p : Pred) (v : List Value), p.simplifyNonNull.eval v = p.eval v) ∧
    (∀ (p : Pred) (v : List Value), p.rejectsNull v = true → p.eval v ≠ .true) ∧
    ∀ (strategy : Strategy) (branch : Table) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request branch strategy true)),
      db.Conforms (request branch strategy true).sources →
      r.plan.validate (request branch strategy true).sources =
        (request branch strategy true).plan.validate (request branch strategy true).sources ∧
      r.execute db backend = (request branch strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, nonNullSimplify.preserves, nonNullSimplifyLocal.preserves,
    Pred.simplifyNonNull_eval, rejectsNullSpec, ?_⟩
  intro strategy branch db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simplifyNonNullTest :
    nonNullSimplifyRule.id = ruleId ∧
    Pred.simplifyNonNull_test = true := by
  refine ⟨rfl, ?_⟩
  exact Pred.simplifyNonNull_test

private def check (strategy : Strategy) (enabled : Bool) (branch : Table)
    (plan : MultiRoot) (rows : Table) : Bool := Id.run do
  let some r := opt.optimize (request branch strategy enabled) | return false
  let baseline := opt.objective (input branch)
  return r.plan == plan &&
    r.cost == opt.objective plan &&
    (if enabled then r.cost <= baseline else r.cost == baseline) &&
    r.execute data == [rows, expectedScanRows, rows] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute_typed data (Execution.strict? sources) == some [rows, expectedScanRows, rows]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step nonNullSimplify (input payload) = pruned ∧
    pruned.validate sources = some [[.number], [.number], [.number]] ∧
    MultiRoot.step nonNullSimplify (input [[6], [.null]]) = kept ∧
    kept.validate sources = some [[.number], [.number], [.number]] := by
  decide

#guard check .exact true payload pruned []
#guard check (.bounded 1) true payload pruned []
#guard check (.hep 1) true payload pruned []
#guard check .exact false payload (input payload) [[7]]

#guard check .exact true [[6], [.null]] kept expectedPayloadRows
#guard check (.bounded 1) true [[6], [.null]] kept expectedPayloadRows
#guard check (.hep 1) true [[6], [.null]] kept expectedPayloadRows

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem coalesceControl :
    MultiRoot.step nonNullSimplify (inputCoalesce (.lit 4)) = inputCoalesce (.lit 4) ∧
    MultiRoot.step nonNullSimplify (inputCoalesce (.lit 0)) = inputCoalesce (.lit 0) ∧
    Pred.rejectsNull (coalesced (.lit 4)) [.null] = false ∧
    Pred.rejectsNull (conj (.gt (Expr.col 0) (Expr.lit 0))) [.null] = true := by
  decide

#guard Id.run do
  let some r := opt.optimize { plan := inputCoalesce (.lit 4), sources, strategy := .exact,
      disabled := [] } | return false
  return r.plan == inputCoalesce (.lit 4) &&
    r.execute data == [[.null], [4], [.null]] ++ expectedScanRows ++ [[.null], [4], [.null]]

#guard Id.run do
  let some r := opt.optimize { plan := inputCoalesce (.lit 0), sources, strategy := .exact,
      disabled := [] } | return false
  return r.execute data == expectedScanRows

#guard Id.run do
  let some r := opt.optimize { plan := input [], sources, strategy := .exact, disabled := [] } | return false
  let empty : Table := []
  return r.plan == pruned && r.execute data == [empty, expectedScanRows, empty] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard Id.run do
  let some r := opt.optimize { plan := input [[.null], [.null]], sources, strategy := .exact,
      disabled := [] } | return false
  let empty : Table := []
  return r.plan == pruned && r.execute data == [empty, expectedScanRows, empty]

#guard Id.run do
  let some r := opt.optimize { plan := input payload, sources, strategy := .exact, disabled := [] } |
    return false
  return r.plan == pruned && r.cost < opt.objective (input payload)

#guard check .exact true [[6], [6], [.null], [6]] kept [[6], [6], [6]]
#guard check (.hep 1) true [[6], [6], [.null], [6]] kept [[6], [6], [6]]

def evidence : Evidence :=
  ⟨"pred.nonnull-demand", ``nonNullSimplifyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Strict comparison demands non-null constant-row arguments across shared roots, preserving coalesce fallbacks"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredNonnullDemand
