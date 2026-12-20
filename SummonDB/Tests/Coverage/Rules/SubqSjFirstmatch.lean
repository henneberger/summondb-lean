import SummonDB.Optimizer
import SummonDB.Tests.Integration.Relational
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqSjFirstmatch
open DAG Optimizer Verification Rules.Decorrelation

private def rules := decorrelationRules.filter (·.id == "subq.in-to-exists")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def lhs : Node :=
  .filter (.gt (.col 0) (.lit 0)) (.scan "t1")

private def rhs : Node := .scan "t2"

private def eq01 : Pred := .eq (.col 0) (.col 1)

private def input : MultiRoot :=
  ⟨[.join .semi eq01 0 1, lhs, rhs], [0, 2, 0]⟩

private def firstMatch : MultiRoot :=
  ⟨[.correlate .semi eq01 (some 1) 0 1, lhs, rhs], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "t1" then [[1], [.null], [4], [4], [9]]
  else [[1], [1], [.null], [4], [4], [7]]

private def expected : Table := [[1], [4], [4]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.in-to-exists"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "subq.in-to-exists" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (semiApply.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => semiApply.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    (MultiRoot.step semiApply input).dag =
        [DAG.correlate .semi eq01 (some 1) 0 1, lhs, rhs] ∧
    (MultiRoot.step semiApply input).roots = [0, 2, 0] ∧
    (MultiRoot.step semiApply input).validate sources =
        some [[.number], [.number]] ∧
    (MultiRoot.step semiApply input).eval data = [expected, data "t1", data "t2"] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then firstMatch else input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return r.plan == plan && costOK &&
    r.plan.validate sources == some [[.number], [.number]] &&
    r.execute data == [expected, data "t1", data "t2"] &&
    r.execute data == input.eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard semiApply.match? (.join .semi eq01 0 1) =
    some [.keep (.correlate .semi eq01 (some 1) 0 1)]
#guard semiApply.match? (.correlate .semi eq01 (some 1) 0 1) = none
#guard semiApply.match? (.join .anti eq01 0 1) = none
#guard semiApply.match? (.join .inner eq01 0 1) = none

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let xs := enumerate (Candidate.steps opt (request .exact true) r.input)
    (Candidate.initial opt (request .exact true) r.input)
  return xs.contains r.selected && xs.all (fun c => r.cost ≤ c.price) &&
    r.plan == firstMatch

#guard semiApply.preserves data input
#guard Id.run do
  let rows := [((1 : Nat)), 0]
  let empty : Table := []
  return joinRows .semi eq01 empty data "t2" = joinRows .semi eq01 empty data "t2" &&
    joinRows .semi eq01 [[1], [.null], [4], [4], [9]] data "t2" = expected

def evidence : Evidence :=
  ⟨"subq.sj-firstmatch", ``semiApply, ``sound, ``Optimizer.optimize, ``regression,
   "Lower semijoin to a correlated existence check limited to the first match, preserving exact multiset rows over NULLs, duplicates and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqSjFirstmatch
