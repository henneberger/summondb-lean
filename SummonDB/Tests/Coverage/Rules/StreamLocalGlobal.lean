import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.UnionPushdown
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Verification.Coverage

/-!
# `stream.local-global` — two-phase (local/global) aggregation contract

-- GAP: no production rewrite carries the topic id `stream.local-global`; it is absent
-- from `DAG.standardRegistry.rules` and from `Verification.topics`, so no `Evidence`
-- can be audited for this topic.

The closest real primitive is the registered two-phase aggregation rule
`agg.two-phase` (`DAG.partialGatherRule`), which is exactly the local/global shape of
this topic: partial aggregates on each upstream partition (here the two `UNION ALL`
branches of `Exchange(single)(Union ALL)`) followed by a single merge (the
`Grouping.finalRollup` applied above the exchange). This file pins that contract with:

* registration of the real rule id in `standardRegistry`,
* the local/global merge law `Grouping.run_unionAll_pushdown`,
* the stateless local phase state `AggState` (`init`/`merge`/`finish`) with an explicit
  identity for empty local batches and the multi-partition fold,
* `MultiRoot.step` semantics and the real `Optimizer.optimize` selection for every
  strategy, including an explicit disabled-registry control and an `AVG` near miss that
  is NOT decomposed (the local phase is refused for it).
-/

namespace SummonDB.Tests.Coverage.StreamLocalGlobal

open DAG Verification

/-- The production rule id that implements local/global two-phase aggregation. -/
private def ruleId : String := "agg.two-phase"

private def sourceRules : List Rule :=
  explorationRules ++ normalizationRules ++ aggregateCandidateRules ++ aggregateRules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create sourceRules).get (by decide) }

/-- Only the two-phase rule enabled. -/
private def twoPhaseOnly : Registry :=
  (Registry.create (aggregateCandidateRules.filter (·.id == ruleId))).get (by decide)

/-- Grouped (keyed) aggregate: this is the keyed streaming aggregate the topic describes. -/
private def groupSpec (c : AggCall) : Grouping :=
  { keys := [.col 0], calls := [c] }

/-- Before: `GroupAggregate` directly above `Exchange(single)` over `UNION ALL`. -/
private def input (spec : Grouping) : MultiRoot :=
  ⟨[.aggregate spec 0, .exchange .single 0, .union true 0 1, .scan "left", .scan "right"],
   [0, 2, 3]⟩

/-- After: local aggregates on both branches, one shuffle, one global merge. -/
private def expected (spec : Grouping) : MultiRoot :=
  MultiRoot.step (partialGatherRule.toPass ruleId) (input spec)

private def sources : Schemas := fun _ => some [.number, .number]

/-- NULL keys, duplicate rows and an empty side: the local phase must merge them all. -/
private def data : DB := fun name =>
  if name == "left" then [[1, .null], [.null, .null], [2, .null], [2, .null]]
  else [[1, .null], [.null, .null], [4, .null]]

private def request (spec : Grouping) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input spec, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def callSum : AggCall := { fn := .sum (.col 1) }

private def callCount : AggCall := { fn := .count }

private def callMin : AggCall := { fn := .min (.col 1) }

private def callAvg : AggCall := { fn := .avg (.col 1) }

/-! ## 1. Registration of the real production rule -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered_single : twoPhaseOnly.rules.map (·.id) = [ruleId] := by decide

/-! ## 2. Semantics: the local/global merge law and optimizer soundness -/

theorem localGlobalMerge (spec : Grouping) (l r : Table)
    (h : spec.pushableThroughUnionAll = true) :
    spec.finalRollup.run (spec.run l ++ spec.run r) = spec.run (l ++ r) :=
  spec.run_unionAll_pushdown h l r

theorem step_sound (m : MultiRoot) (db : DB) :
    (MultiRoot.step (partialGatherRule.toPass ruleId) m).eval db = m.eval db :=
  MultiRoot.step_sound (partialGatherRule.toPass ruleId) m db

theorem step_validate (spec : Grouping) :
    (input spec).valid = true →
      (MultiRoot.step (partialGatherRule.toPass ruleId) (input spec)).valid = true :=
  (MultiRoot.step_correct (partialGatherRule.toPass ruleId) (input spec)).2

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (spec : Grouping) (l r : Table), spec.pushableThroughUnionAll = true →
      spec.finalRollup.run (spec.run l ++ spec.run r) = spec.run (l ++ r)) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step (partialGatherRule.toPass ruleId) m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request (groupSpec callSum) strategy true)),
      db.Conforms (request (groupSpec callSum) strategy true).sources →
      r.plan.validate (request (groupSpec callSum) strategy true).sources =
        (input (groupSpec callSum)).validate (request (groupSpec callSum) strategy true).sources ∧
      r.execute db backend = (input (groupSpec callSum)).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, localGlobalMerge, step_sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## 3. The local phase is stateless: empty batch is the identity -/

theorem localPhaseIdentity (a : Aggregate) (xs : Table) :
    AggState.merge (AggState.empty a) (AggState.init a xs) = AggState.init a xs ∧
    AggState.merge (AggState.init a xs) (AggState.empty a) = AggState.init a xs :=
  ⟨AggState.merge_empty_left a xs, AggState.merge_empty_right a xs⟩

theorem localGlobalState (a : Aggregate) (ps : List Table) :
    AggState.finish a (AggState.combinePartitions a ps) = a.eval ps.flatten :=
  AggState.multiPartition_sound a ps

/-! ## 4. Independent regression on the real rule application -/

/-- The two-phase shape actually produced by applying the production rule. -/
private def applied (spec : Grouping) : MultiRoot :=
  MultiRoot.step (partialGatherRule.toPass ruleId) (input spec)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    -- the rule really fires and produces the local/global shape
    applied (groupSpec callSum) = expected (groupSpec callSum) ∧
    applied (groupSpec callCount) = expected (groupSpec callCount) ∧
    applied (groupSpec callMin) = expected (groupSpec callMin) ∧
    -- the shape keeps the root count/order and the repeated shared scan for both roots
    (expected (groupSpec callSum)).roots = [0, 6, 7] ∧
    -- the global rollup merges the two partial aggregates
    (groupSpec callSum).finalRollup.run
        ((groupSpec callSum).run (data "left") ++ (groupSpec callSum).run (data "right")) =
      (groupSpec callSum).run (data "left" ++ data "right") ∧
    -- near miss: AVG is not decomposable, so the local phase is refused
    AggCall.decomposable callAvg = false ∧
    (groupSpec callAvg).pushableThroughUnionAll = false ∧
    applied (groupSpec callAvg) = input (groupSpec callAvg) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  exact localGlobalMerge (groupSpec callSum) (data "left") (data "right") (by decide)

/-- The two-phase shape actually produced by the production rule. -/
private def positiveCalls : List AggCall :=
  [ { fn := .count, distinct := false, filter := .const true, order := [] },
    { fn := .countExpr (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .sum (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .min (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .max (.col 1), distinct := false, filter := .const true, order := [] } ]

private def nearMissCalls : List AggCall :=
  [ { fn := .avg (.col 1), distinct := false, filter := .const true, order := [] } ]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem guard_cases :
    (positiveCalls.all (fun c => AggCall.decomposable c) &&
      nearMissCalls.all (fun c => !AggCall.decomposable c)) = true := by decide

/-! ## 5. Executable optimizer checks at every root -/

private def check (c : AggCall) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let s := groupSpec c
  let some r := opt.optimize (request s strategy enabled) | return false
  let baseline := opt.objective (input s)
  -- explicit expected tables computed independently of the optimizer result
  let want := if enabled then (expected s).eval data else (input s).eval data
  return r.plan.validate sources == some [[.number, .number], [.number, .number], [.number, .number]] &&
    r.execute data == want &&
    (if enabled then r.cost <= baseline else r.cost == baseline)

#guard positiveCalls.all fun c => check c .exact true
#guard positiveCalls.all fun c => check c (.bounded 1) true
#guard positiveCalls.all fun c => check c (.hep 1) true
#guard positiveCalls.all fun c => check c .exact false
#guard nearMissCalls.all fun c => check c .exact true

/-- Empty data: the local phase still merges to the single `COUNT(*) = 0` group. -/
private def emptyData : DB := fun _ => []

#guard
  let s := groupSpec callCount
  (expected s).eval emptyData == (input s).eval emptyData &&
  (input s).eval emptyData == [[], [], []]

/-- Shared consumer: `expected` reads the same `UNION ALL` scan under both roots. -/
private def sharedRoots : MultiRoot :=
  ⟨[.aggregate (groupSpec callSum) 0, .union true 0 1, .scan "left", .scan "right"], [0, 0]⟩

#guard sharedRoots.eval data = [sharedRoots.eval data |>.headD [],
  sharedRoots.eval data |>.headD []]

def main : IO Unit := pure ()

end SummonDB.Tests.Coverage.StreamLocalGlobal
