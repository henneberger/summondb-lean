import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggGroupbyTopKey
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "agg.groupby-top-key")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def agg (call : AggCall) : AggregateSpec :=
  { keys := [.col 0], calls := [call], sets := none }

private def countCall : AggCall :=
  { fn := .count, arg := none, distinct := false, name := "c" }

private def sumCall : AggCall :=
  { fn := .sum, arg := some (.col 1), distinct := false, name := "s" }

private def counted : Graph :=
  [.sort [⟨0, true, true⟩] 0 (some 2) 0, .aggregate (agg countCall) 0, .scan "nums"]

private def summed : Graph :=
  [.sort [⟨0, true, true⟩] 1 (some 2) 0, .aggregate (agg sumCall) 0, .scan "nums"]

private def distinctCall : AggCall :=
  { fn := .count, arg := none, distinct := true, name := "d" }

private def distinctAgg : Graph :=
  [.sort [⟨0, true, true⟩] 0 (some 2) 0, .aggregate (agg distinctCall) 0, .scan "nums"]

private def keySchema : Schema := [.number, .number]

private def sources : Schemas := fun
  | "nums" => some [.number, .number]
  | "keys" => some [.number, .number]
  | _ => none

private def db : DB := fun name =>
  if name == "nums" then
    [[3, 10], [1, 5], [2, 7], [1, 6], [.null, 1], [3, 4], [4, 8]]
  else if name == "keys" then
    [[1, 5], [2, 7], [3, 10]]
  else []

private def emptyDB : DB := fun _ => []
private def nullDB : DB := fun _ => [[.null, 1], [.null, 2], [1, 3]]

private def expectedRows : Table := [[1, 11], [2, 7]]

private def request (g : Graph) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨g, [0, 0, 0]⟩, sources := sources, strategy := strategy,
    disabled := if enabled then [] else ["agg.groupby-top-key"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "agg.groupby-top-key" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.groupby-top-key" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (groupTopKey.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => groupTopKey.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The registered expansion fires only on a single ascending group-key sort with a
    fetch bound placed directly above a single-key grouped aggregate whose calls are
    non-empty and non-distinct. -/
theorem acceptance :
    (groupTopKey.apply (fun _ => .values keySchema []) (.sort [⟨0, true, true⟩] 0 (some 1) 0)
      ≠ .invariant 0) →
    (groupTopKey.apply (fun _ => .values keySchema [])
      (.sort [⟨0, true, true⟩] 0 (some 1) 0) = .invariant 0) ∧
    (groupTopKey.apply (fun _ => .values keySchema [])
      (.sort [⟨1, true, true⟩] 0 (some 1) 0) = .invariant 0) ∧
    (groupTopKey.apply (fun _ => .values keySchema [])
      (.sort [⟨0, true, true⟩] 0 none 0) = .invariant 0) := by
  intro h
  refine ⟨?_, ?_, ?_⟩ <;> simpa using h

private def check (strategy : Strategy) (enabled : Bool) (g : Graph) : Bool := Id.run do
  let q := request g strategy enabled
  let some r := opt.optimize q | return false
  let costOK := if enabled then r.cost < opt.objective q.plan else r.cost == opt.objective q.plan
  return r.execute db == q.plan.eval db && costOK &&
    r.execute db .interpret = q.plan.eval db &&
    r.plan.validate sources == q.plan.validate sources

#guard check .exact true counted
#guard check (.bounded 1) true counted
#guard check (.hep 1) true counted
#guard check .exact false counted
#guard check .exact true summed
#guard check .exact true distinctAgg

#guard check .exact true
  [.sort [⟨0, true, true⟩] 0 (some 2) 0, .aggregate (agg countCall) 0, .scan "keys"]

#guard Id.run do
  let some r := opt.optimize (request distinctAgg .exact true) | return false
  return r.plan == ⟨distinctAgg, [0, 0, 0]⟩

#guard Id.run do
  let some r := opt.optimize (request counted .exact true) | return false
  return r.execute emptyDB .interpret == [] && r.execute nullDB .interpret == [[.null, 3]] &&
    r.execute db .interpret == expectedRows

#guard Id.run do
  let some r := opt.optimize (request counted .exact true) | return false
  return r.plan.graph == counted

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step groupTopKey ⟨counted, [0, 0, 0]⟩).eval db = expectedRows ∧
    (MultiRoot.step groupTopKey ⟨counted, [0, 0, 0]⟩).validate sources = some keySchema ∧
    (MultiRoot.step groupTopKey ⟨distinctAgg, [0, 0, 0]⟩).eval db =
      [[1, 2], [2, 1], [3, 2]] := by decide

def evidence : Evidence :=
  ⟨"agg.groupby-top-key", ``groupTopKey, ``sound, ``Optimizer.optimize, ``regression,
   "Single ascending group-key sort limit directly over a non-distinct grouped aggregate on repeated scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggGroupbyTopKey
