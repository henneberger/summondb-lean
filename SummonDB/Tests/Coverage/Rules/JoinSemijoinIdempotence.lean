import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinSemijoinIdempotence
open DAG Verification

private def rules := standardRegistry.rules.filter (·.id == "join.semijoin-idempotence")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def eq02 : Pred := .eq (.col 0) (.col 2)

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [5]] else [[1], [4], [4], [.null]]

private def inner (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.join kind p 0 2, .join kind p 1 2, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def reduced (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.join kind p 1 2, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := inner kind p, sources, strategy,
    disabled := if enabled then [] else ["join.semijoin-idempotence"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "join.semijoin-idempotence" ∈ standardRegistry.rules.map (·.id) := by decide

theorem idem :
    (∀ (p : Pred) (l r : Table),
      joinRows .semi p (joinRows .semi p l r none) r none = joinRows .semi p l r none) ∧
    (∀ (p : Pred) (l r : Table),
      joinRows .anti p (joinRows .anti p l r none) r none = joinRows .anti p l r none) := by
  exact ⟨joinRows_semi_idem, joinRows_anti_idem⟩

theorem sound :
    "join.semijoin-idempotence" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (l r : Table),
      joinRows .semi p (joinRows .semi p l r none) r none = joinRows .semi p l r none) ∧
    (∀ (p : Pred) (l r : Table),
      joinRows .anti p (joinRows .anti p l r none) r none = joinRows .anti p l r none) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, joinRows_semi_idem, joinRows_anti_idem, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def positive : List (JoinKind × Pred) :=
  [(.semi, eq02), (.anti, eq02), (.semi, .eq (.col 0) (.lit 4)), (.anti, .eq (.col 0) (.lit 4))]

private def nearMiss : List (JoinKind × Pred) :=
  [(.semi, .eq (.col 0) (.col 1)), (.anti, .eq (.col 0) (.col 1)),
   (.semi, .const true), (.anti, .const true)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    positive.all (fun (k, p) =>
      MultiRoot.step (semijoinIdemExpansion.toPass "join.semijoin-idempotence") (inner k p) == reduced k p) = true := by decide

#guard positive.all (fun (k, p) =>
  (MultiRoot.step (semijoinIdemExpansion.toPass "join.semijoin-idempotence") (inner k p)).validate sources ==
    some [[.number], [.number], [.number]])

#guard nearMiss.all (fun (k, p) =>
  MultiRoot.step (semijoinIdemExpansion.toPass "join.semijoin-idempotence") (inner k p) == inner k p)

#guard (MultiRoot.step (semijoinIdemExpansion.toPass "join.semijoin-idempotence")
  (⟨[.join .semi eq02 0 2, .join .inner eq02 1 2, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩ :
    MultiRoot)).graph.length = 4

private def check (strategy : Strategy) (enabled : Bool) (k : JoinKind) (p : Pred) : Bool :=
  Id.run do
  let some r := opt.optimize (request k p strategy enabled) | return false
  let plan := if enabled then reduced k p else inner k p
  let baseline := opt.objective (inner k p)
  return r.plan == plan &&
    r.execute data == [data "lhs", data "rhs", data "lhs"] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard positive.all fun (k, p) => check .exact true k p
#guard positive.all fun (k, p) => check (.bounded 1) true k p
#guard positive.all fun (k, p) => check (.hep 1) true k p
#guard positive.all fun (k, p) => check .exact false k p
#guard nearMiss.all fun (k, p) => check .exact false k p

#guard Id.run do
  let some r := opt.optimize (request .semi eq02 .exact true) | return false
  return r.execute (fun _ => []) == [[], [], []] &&
    r.plan == reduced .semi eq02

def evidence : Evidence :=
  ⟨"join.semijoin-idempotence", ``semijoinIdemExpansion, ``sound, ``Optimizer.optimize,
   ``regression,
   "Repeated identical semi and anti joins over one shared left key with NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinSemijoinIdempotence
