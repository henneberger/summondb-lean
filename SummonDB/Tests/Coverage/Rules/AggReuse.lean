import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggReuse
open DAG Verification

private def ruleIds : List String := ["aggregate.reuse"]

private def rules := explorationRules.filter (fun r => ruleIds.contains r.id)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 24, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A single aggregate carrying four calls, two of which are duplicate `SUM(amount)`. -/
private def dupSpec : AggSpec :=
  { keys := [.col 0],
    calls := [ .sum (.col 1) none false,
               .sum (.col 1) none false,
               .sum (.col 1) none false,
               .sum (.col 2) none false ] }

private def dupAgg (spec : AggSpec) : Graph :=
  [.aggregate spec 0, .scan "items"]

private def input : MultiRoot := ⟨dupAgg dupSpec, [0, 0, 2, 0]⟩

private def dedupSpec : AggSpec := { dupSpec with calls := dupSpec.calls.eraseDups }

/-- Rewrite shape: a projection restoring the duplicated columns, above the deduplicated
aggregate. -/
private def rewritten : Graph :=
  [ .project dupSpec.dedupCallsProj 0,
    .aggregate dedupSpec 1,
    .scan "items" ]

private def expectedPlan : MultiRoot := ⟨rewritten, [0, 1, 3, 1]⟩

private def sources : Schemas := fun _ => some [.number, .number, .number]

private def data : DB := fun _ =>
  [[1, 10, 3], [1, .null, 3], [1, 10, 3], [2, 4, 5], [2, 4, .null], [2, 4, 5]]

private def expectedRows : Table :=
  [[1, 20, 20, 20, 9], [2, 8, 8, 8, 10]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources,
    strategy,
    disabled := if enabled then [] else ruleIds }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "aggregate.reuse" ∈ standardRegistry.rules.map (·.id) ∧
    "aggregate.reuse" ∈ explorationRules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "aggregate.reuse" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
        (aggReuseRule.apply db g n).sound db g) ∧
    (∀ (spec : AggSpec) (t : Table),
        (t.agg spec) = (t.map (project spec.dedupCallsProj)).agg
          { spec with calls := spec.calls.eraseDups }) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, ?_, ?_, ?_⟩
  · intro db g n
    exact aggReuseRule.sound db g n
  · intro spec t
    exact spec.dedupCalls_sound t
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem semantics :
    (∀ (db : DB) (g : Graph), (aggReuseRule.apply db g 0).sound db g) ∧
    (∀ (db : DB) (spec : AggSpec) (i : Nat),
        MultiRoot.step aggReuseRule ⟨dupAgg spec, [0, 0, i]⟩ =
          ⟨[.project spec.dedupCallsProj 0, .aggregate { spec with calls := spec.calls.eraseDups } 1,
            .scan "items"], [0, 1, 3, 1]⟩) ∧
    dupSpec.calls.eraseDups.length < dupSpec.calls.length ∧
    (dedupSpec.calls.length = 2 ∧ dedupSpec.calls = [.sum (.col 1) none false, .sum (.col 2) none false]) ∧
    aggReuseRule.apply data (dupAgg dupSpec) 0 =
      { nodes := [.project dupSpec.dedupCallsProj 0, .aggregate dedupSpec 1]
        output := 0 } ∧
    (MultiRoot.step aggReuseRule input).eval data = input.eval data ∧
    (MultiRoot.step aggReuseRule input).validate sources = some [[.number, .number, .number]] ∧
    (MultiRoot.step aggReuseRule input).eval data = expectedRows := by
  refine ⟨fun db g => (aggReuseRule.apply db g 0).sound db g, ?_, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro db spec i
    simp [aggReuseRule, dupAgg, MultiRoot.step, Function.iterate]
  · simp [aggReuseRule, dupAgg, dupSpec, dedupSpec]
  · simp [MultiRoot.eval, MultiRoot.roots, MultiRoot.step, MultiRoot.ofGraph, MultiRoot.walk,
      aggReuseRule, dupAgg, Graph.eval, G.eval, G.evalAt, dupSpec, dedupSpec,
      AggSpec.dedupCallsProj, aggReuseRule.sound]
  · decide
  · decide

/-- Near misses: a single call, DISTINCT-differing and filtered-differing calls are all kept. -/
private def singletonSpec : AggSpec := { dupSpec with calls := [.sum (.col 1) none false] }
private def distinctSpec : AggSpec :=
  { dupSpec with calls := [.sum (.col 1) none false, .sum (.col 1) none true] }
private def filteredSpec : AggSpec :=
  { dupSpec with calls := [.sum (.col 1) none false, .sum (.col 1) (some (.gt (.col 2) (.lit 3))) false] }

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem nearMisses :
    (aggReuseRule.apply data (dupAgg singletonSpec) 0).keep (dupAgg singletonSpec).get 0 ∧
    (aggReuseRule.apply data (dupAgg distinctSpec) 0).keep (dupAgg distinctSpec).get 0 ∧
    (aggReuseRule.apply data (dupAgg filteredSpec) 0).keep (dupAgg filteredSpec).get 0 ∧
    aggReuseRule.apply data [.scan "items"] 0 = (Expansion.keep [.scan "items"] 0) := by
  simp [aggReuseRule, dupAgg, singletonSpec, distinctSpec, filteredSpec, Expansion.keep]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources == some [[.number, .number, .number]] &&
    r.execute data .sequential == expectedRows &&
    r.execute data (if enabled then .parallel else .sequential) =/= [] &&
    r.fired.contains "aggregate.reuse" == enabled

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"agg.reuse", ``aggReuseRule, ``sound, ``Optimizer.optimize, ``semantics,
   "Deduplicate repeated aggregate calls and restore columns with projection, four calls over shared scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggReuse
