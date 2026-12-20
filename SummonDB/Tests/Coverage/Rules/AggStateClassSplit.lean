import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggStateClassSplit
open DAG Verification

private def rules := aggregateRules ++ aggregateCandidateRules.filter (·.id == "agg.state-class-split")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.aggregate (globalGroup [.count, .max (.col 0)]) 0, .scan "nums"], [0, 1, 0]⟩

private def splitPlan : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
     .aggregate {calls := [.count]} 1,
     .aggregate {calls := [.max (.col 0)]} 0,
     .scan "nums"], [0, 1, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]
private def expected : Table := [[5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["agg.state-class-split"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.state-class-split" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.state-class-split" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (stateSplitRule.apply (tables db) m).run db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    rfl
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem substitution :
    (MultiRoot.step stateSplitRule input) = splitPlan ∧
    (MultiRoot.step stateSplitRule
        ⟨[.aggregate (globalGroup [.count, .sum (.col 0)]) 0, .scan "nums"], [0, 1, 0]⟩) =
      ⟨[.aggregate (globalGroup [.count, .sum (.col 0)]) 0, .scan "nums"], [0, 1, 0]⟩ ∧
    (MultiRoot.step stateSplitRule
        ⟨[.aggregate (globalGroup [.max (.col 0), .count]) 0, .scan "nums"], [0, 1, 0]⟩) =
      ⟨[.aggregate (globalGroup [.max (.col 0), .count]) 0, .scan "nums"], [0, 1, 0]⟩ ∧
    (MultiRoot.step stateSplitRule
        ⟨[.aggregate {keys := [.col 0], calls := [.count, .max (.col 0)]} 0, .scan "nums"],
          [0, 1, 0]⟩) =
      ⟨[.aggregate {keys := [.col 0], calls := [.count, .max (.col 0)]} 0, .scan "nums"],
        [0, 1, 0]⟩ := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == splitPlan else r.plan == input
  let costOK := if enabled then r.cost <= opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected, data "nums", expected] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step stateSplitRule input = splitPlan ∧
    splitPlan.validate (fun _ => some [.number]) == some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute (fun _ => []) == [[.null]]

#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.execute (fun _ => []) == [[.null]]

def evidence : Evidence :=
  ⟨"agg.state-class-split", ``stateSplitRule, ``sound, ``Optimizer.optimize, ``regression,
   "Split a leading additive scalar call from nonadditive calls with a shared input and singleton cross join"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggStateClassSplit
