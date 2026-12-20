import SummonDB.Optimizer
import SummonDB.Rules.Join.CandidateRegistry
import SummonDB.Rules.Join.Existence
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinRedundantDistinct
open DAG Verification

private def rules := joinCandidateRules.filter (·.id == "join.redundant-distinct")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [2], [2], [.null]]
  else if name == "rhs" then [[1], [1], [3], [.null]]
  else []

private def pred : Pred := .eq (.col 0) (.col 0)

private def input (k : JoinKind) : MultiRoot :=
  ⟨[.join k pred 0 1, .union false 1 1, .scan "lhs", .scan "rhs"], [0, 1, 0]⟩

private def output (k : JoinKind) : MultiRoot :=
  ⟨[.join k pred 0 1, .union true 1 1, .scan "lhs", .scan "rhs"], [0, 1, 0]⟩

private def request (k : JoinKind) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input k, sources, strategy,
    disabled := if enabled then [] else ["join.redundant-distinct"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "join.redundant-distinct" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "join.redundant-distinct" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (dropExistenceDistinct.apply g n).exec db g = some (n.exec db g)) ∧
    (∀ (k : JoinKind), k = .semi ∨ k = .anti →
      ∀ (tab lhs rhs : Table),
        joinRows k pred lhs (rhs ++ rhs) = joinRows k pred lhs rhs) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request .semi strategy true)),
      db.Conforms (request .semi strategy true).sources →
      r.plan.validate (request .semi strategy true).sources =
        input .semi |>.validate (request .semi strategy true).sources ∧
      r.execute db backend = (input .semi).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro db g n
    exact dropExistenceDistinct.preserves db g n
  · intro k hk tab lhs rhs
    exact joinRows_distinct_idem k hk pred tab lhs rhs
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def joinDistinct (k : JoinKind) (lhs rhs : Table) : Table :=
  (DAG.joinRows k pred lhs rhs).dedup

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    (input .semi).validate sources = some [[.number], [.number, .number], [.number], [.number]] ∧
    (input .semi).validate sources = some [[.number], [.number, .number], [.number], [.number]] ∧
    (output .semi).validate sources = some [[.number], [.number, .number], [.number], [.number]] ∧
    MultiRoot.step dropExistenceDistinct (input .semi) = output .semi ∧
    MultiRoot.step dropExistenceDistinct (input .semi) = output .semi ∧
    (input .semi).eval data = [(joinDistinct .semi (data "lhs") (data "rhs"))] ++ [[]] ++
      [(data "lhs")] ++ [(data "rhs")] := by decide

private def check (k : JoinKind) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request k strategy enabled) | return false
  let base := opt.objective (input k)
  let shape := if enabled then r.plan == output k else r.plan == input k
  let costOK := if enabled then r.cost < base else r.cost == base
  let expectedRows := (input k).eval data
  return shape && costOK && r.plan.validate sources ==
      some [[.number], [.number, .number], [.number], [.number]] &&
    r.execute data == expectedRows

#guard check .semi .exact true
#guard check .anti .exact true
#guard check .inner .exact true
#guard check .semi (.bounded 1) true
#guard check .anti (.bounded 1) true
#guard check .semi (.hep 1) true
#guard check .anti (.hep 1) true
#guard check .semi .exact false
#guard check .anti .exact false
#guard check .inner .exact false

#guard Id.run do
  let some r := opt.optimize (request .semi .exact true) | return false
  return r.plan == output .semi &&
    (input .semi).validate sources == some [[.number], [.number, .number], [.number], [.number]]

#guard Id.run do
  let some r := opt.optimize (request .semi .exact false) | return false
  return r.plan == input .semi && r.cost == opt.objective (input .semi)

def evidence : Evidence :=
  ⟨"join.redundant-distinct", ``dropExistenceDistinct, ``sound, ``Optimizer.optimize, ``regression,
   "Drop duplicate elimination on semi/anti join right input, with empty, NULL and duplicate rows and shared repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.JoinRedundantDistinct
