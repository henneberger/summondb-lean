import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatResultCache
open DAG Verification

private def rules := materializationExtendedRules.filter (·.id == "mat.result-cache")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def q : Node := .filter (point 4) 2

/-- Duplicate key 4, NULL, and rows matching no key: exercises cache hits and misses. -/
private def data : DB := fun name =>
  if name == "items" then [[4], [.null], [4], [9], [4]] else []

private def input : MultiRoot := ⟨q, [0]⟩

private def cachedPlan : MultiRoot :=
  ⟨[.filter (point 4) 2, .tableSpool 0, .filter (point 4) 0, .filter (point 4) 0], [0]⟩

private def expected : Table := [[4], [4], [4]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.result-cache"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.result-cache" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.result-cache" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Rules.Materialization.resultCache.apply (tables db) m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact Rules.Materialization.resultCache.sound db (tables db) (by
      cases m with
      | mk _ _ => rfl) 0 (by cases m with
      | mk _ _ => rfl)
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The spool node is rewritten to a bypass of a prior identical spool; a bare scan is untouched. -/
theorem substitution :
    (Rules.Materialization.resultCache.apply (tables data) ⟨[.filter (point 4) 2, .tableSpool 0,
        .filter (point 4) 0], [0]⟩).apply 3 = .bypass 0 ∧
    (Rules.Materialization.resultCache.apply (tables data) ⟨[.scan "items"], [0]⟩).apply 0 =
      .keep (.scan "items") := by decide

/-- Non-vacuity: the cached plan evaluates to the pinned expected rows and schema. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step (Rules.Materialization.resultCache.toExpansion) input) = cachedPlan ∧
    cachedPlan.eval data = [expected] ∧
    cachedPlan.validate sources = some [.number] ∧
    input.eval data = [expected] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == cachedPlan else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected] &&
    r.plan.validate sources == some [.number] &&
    r.execute data == input.eval data

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem checker (strategy : Strategy) (enabled : Bool) (h : check strategy enabled = true) :
    ∃ r : OptimizationResult opt (request strategy enabled),
      r.plan = (if enabled then cachedPlan else input) ∧ r.execute data = [expected] := by
  unfold check at h
  cases hr : opt.optimize (request strategy enabled) with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.bind, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨r, ?_, ?_⟩
    · exact h.1.1.1.1.1
    · exact h.1.1.1.1.2.1

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"mat.result-cache", ``Rules.Materialization.resultCache, ``sound, ``Optimizer.optimize,
   ``regression,
   "Bypass of a recomputed filter via an identical prior spool on a shared scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatResultCache
