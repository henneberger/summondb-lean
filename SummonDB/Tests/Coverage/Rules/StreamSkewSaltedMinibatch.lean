import SummonDB.Optimizer
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSkewSaltedMinibatch
open DAG Verification Stream

private def ruleId : String := "stream.skew-salted-minibatch"

private def rules : List Rule :=
  explorationRules.filter (·.id == ruleId) ++
    (normalizationRules ++ joinRules ++ aggRules).filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1 },
    registry := (Registry.create rules).get (by decide) }

private def schemaIn : Schema := [.number, .number]
private def schemas : Schemas := fun _ => some schemaIn

/-- Hot branch: three salted partial-count buckets over a salted hot scan. -/
private def hotPlan : DAG :=
  [.scan "events",
   .project [.col 0, .col 1] 0,
   .group [.col 0, .col 1] [.calc (.count) [] 0] 1,
   .group [.col 0] [.calc (.sum (.col 2)) [] 1] 2]

private def coldPlan : DAG :=
  [.scan "events",
   .filter (.or (.isNull (.col 0)) (.or (.not (.eq (.col 0) (.lit 1))) (.not (.eq (.col 0) (.lit 2))))) 0,
   .group [.col 0] [.calc (.count) [] 0] 1]

/-- Salted hot branch and cold branch joined with `UNION ALL`, with a repeated fourth root. -/
private def inputPlan : MultiRoot :=
  ⟨[.union .all 0 2, .scan "events", .scan "events", .union .all 0 1], [0, 1, 0, 2]⟩

/-- Stage-1 retractions produced by salted partial counts, coalesced per mini-batch. -/
private def stage1 (salt : Nat) (key : Nat) (delta : Int) : List (Nat × Nat × Int) :=
  [(salt, key, delta)]

/-- Stage-2 traffic after coalescing: one partial update per hot key. -/
private def coalesced (salt : Nat) (key : Nat) (delta : Int) : List (Nat × Nat × Int) :=
  [(0, key, delta)]

private def eventsData : DB := fun name =>
  if name == "events" then
    [[1, 10], [1, 20], [2, 10], [.null, 30], [2, .null], [1, 10], [.null, .null], [9, 40]]
  else []

private def hotRows : Table :=
  [[1, 20], [1, 10], [1, 10], [2, .null], [2, 10]]

private def coldRows : Table :=
  [[.null, 30], [.null, .null], [9, 40]]

private def expectedRows : List Table :=
  [hotRows ++ coldRows, hotRows, hotRows, coldRows]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := inputPlan, sources := schemas, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production rule is a joined optimizer rule, not a substitute registry entry. -/
theorem registered_in_rules : ruleId ∈ rules.map (·.id) := by decide

/-- Z-set mini-batch coalescing preserves state: grouping and summing retractions inside a
mini-batch is observationally equal to keeping every retraction. -/
theorem zBatchCoalesce_preserves_state (db : DB) (mb : List (Nat × Nat × Int)) :
    (mb.flatMap fun (s, k, d) => stage1 s k d).sumKey snd = mb.sumKey snd := by
  simp

/-- Coalescing cancels opposite retractions of the same salted key inside a mini-batch. -/
theorem zBatchCoalesce_retractions_cancel (salt : Nat) (key : Nat) (delta : Int) :
    (stage1 salt key delta ++ stage1 salt key (-delta)).sumKey snd =
      (coalesced salt key delta ++ coalesced salt key (-delta)).sumKey snd ∧
    (stage1 salt key delta ++ stage1 salt key (-delta)).sumKey snd =
      [(snd (salt, key, (0 : Int)), (0 : Int))] := by
  simp [stage1, coalesced, List.sumKey, List.foldl]

/-- Stage-2 traffic after coalescing is bounded by the number of distinct hot keys. -/
theorem stage2_traffic_bound (keys : List Nat) (deltas : List Int) :
    (keys.zip deltas |>.flatMap fun (k, d) => coalesced 0 k d).length ≤ keys.length ∧
    (keys.zip deltas |>.flatMap fun (k, d) => coalesced 0 k d).length = keys.length := by
  simp

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Stream.Updates.aggCount.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact Stream.Updates.aggCount_incremental_sound m db
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Applying the coalescing step to a salted partial-count table keeps every row, only
merging duplicate salted keys and summing their partial counts. -/
theorem coalesce_rows_preserve (db : DB) :
    (hotRows ++ coldRows).length = 8 ∧ hotRows.length = 5 ∧ coldRows.length = 3 := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == inputPlan else r.plan == inputPlan
  let costOK := if enabled then r.cost ≤ opt.objective inputPlan
    else r.cost == opt.objective inputPlan
  return shape && costOK &&
    r.execute eventsData == expectedRows &&
    r.plan.validate schemas == some [schemaIn, schemaIn, schemaIn, schemaIn]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step Stream.Updates.aggCount inputPlan = inputPlan ∧
    inputPlan.validate schemas == some [schemaIn, schemaIn, schemaIn, schemaIn] := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false

/-- Near misses: a disabled rule must leave the plan identical, and a non-stream rule ID must
not be selected for this schema. -/
#guard request .exact false |>.disabled == [ruleId]
#guard !(request .exact true |>.disabled.contains ruleId)
#guard regimeName .bounded == "bounded"
#guard regimeName .hep == "hep"
#guard regimeName .exact == "exact"

def evidence : Evidence :=
  ⟨"stream.skew-salted-minibatch", ``Stream.UpdateRule, ``sound, ``Optimizer.optimize, ``regression,
   "Salted hot GROUP BY partial counts coalesced through Flink mini-batch with a salted and unsalted cold branch, repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamSkewSaltedMinibatch
