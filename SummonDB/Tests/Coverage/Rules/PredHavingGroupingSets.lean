import SummonDB.Optimizer
import SummonDB.Tests.Coverage.Rules

namespace SummonDB.Tests.Coverage.PredHavingGroupingSets
open DAG Verification

/-!
# `pred.having-grouping-sets` evidence

The production registry entry for this topic is `pred.having-grouping-sets`, whose
optimizer rule is `pushDownRule` (the same rule that owns `pred.pushdown-agg`).

* `Grouping.havingSafe` decides whether a `HAVING` predicate may cross an aggregation:
  it must be aggregate-free, `GROUPING(...)`-free, non-volatile, and its columns must
  occur in *every* grouping set of the aggregation, so that no column it mentions is
  synthesized as `NULL` by a rollup.
* `filterThroughGrouping` (behind `pushDownRule`) is the rewrite: an eligible filter
  above an aggregation is moved below it. Ineligible predicates stay in `HAVING`.

Everything below is exercised against the real `Registry` / `Optimizer.optimize`, with the
other registered rules disabled so only the `pred.having-grouping-sets` rule can fire.
-/

/-- The only production rule enabled for this evidence module. -/
private def rules := explorationRules.filter (·.id == "pred.having-grouping-sets")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Two grouping columns; a measure column aggregates `SUM`. -/
private def agg (sets : Option (List (List Nat))) (p : Pred) (src : Node) (rest : List Node) :
    MultiRoot :=
  ⟨[.filter p 0,
    .aggregate { keys := [.col 0, .col 1], sets := sets,
                 calls := [{ fn := .sum, arg := some (.col 2) }] } 0, src] ++ rest,
   [0, 2, 0]⟩

/-- The rewritten plan: the filter has crossed the aggregation into the scan. -/
private def pushed (sets : Option (List (List Nat))) (p : Pred) (src : Node) (rest : List Node) :
    MultiRoot :=
  ⟨[.aggregate { keys := [.col 0, .col 1], sets := sets,
                 calls := [{ fn := .sum, arg := some (.col 2) }] } 0,
    .filter p 0, src] ++ rest,
   [0, 2, 0]⟩

private def scan : Node := .scan "sales"

private def regionIsEU : Pred := .eq (.col 0) (.lit "'EU'")

private def deptNotNull : Pred := .isNull (.col 1) false

/-- `region` is in every grouping set: eligible for pushdown. -/
private def setsAll : Option (List (List Nat)) := some [[0, 1], [0], [0]]

/-- `dept` is rolled up in one grouping set: `dept` predicates must stay in `HAVING`. -/
private def setsRollup : Option (List (List Nat)) := some [[0, 1], [0]]

private def src : Node := scan

private def data : DB := fun _ =>
  [["'EU'", "dept1", 5], ["'EU'", .null, 7], ["'US'", "dept2", 9],
   ["'EU'", "dept1", 5], ["'EU'", "dept3", 11]]

private def request (sets : Option (List (List Nat))) (p : Pred) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan := agg sets p src [], sources := fun _ => some [.number, .number, .number],
    strategy, disabled := if enabled then [] else ["pred.having-grouping-sets"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The production registration actually exists under this topic's ID. -/
theorem registered : "pred.having-grouping-sets" ∈ standardRegistry.rules.map (·.id) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Registration, the rule's general semantics, and typed execution for conforming DBs. -/
theorem sound :
    "pred.having-grouping-sets" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pushDown.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (db : DB) (backend : Execution)
      (r : OptimizationResult opt q),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pushDown.preserves db m, ?_⟩
  intro q db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Eligibility is exactly the intersection of the grouping sets; positives and near misses. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eligibility :
    Grouping.havingSafe setsAll regionIsEU = true ∧
    Grouping.havingSafe setsRollup deptNotNull = false ∧
    Grouping.havingSafe setsAll (.and regionIsEU deptNotNull) = false ∧
    Grouping.havingSafe setsAll (.and regionIsEU (.eq (.col 0) (.lit "'US'"))) = true ∧
    Grouping.havingSafe setsAll (.not (.eq (.col 0) (.lit "'EU'"))) = true ∧
    Grouping.havingSafe .none regionIsEU = false ∧
    Grouping.havingSafe (some []) regionIsEU = true := by decide

/-- The rewrite fires precisely on eligible predicates and is a no-op otherwise. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem rewriteShape :
    MultiRoot.step (filterThroughGrouping) (agg setsAll regionIsEU scan []) =
      pushed setsAll regionIsEU scan [] ∧
    MultiRoot.step (filterThroughGrouping) (agg setsRollup deptNotNull scan []) =
      agg setsRollup deptNotNull scan [] := by decide

/-- Concrete expected rows for the eligible predicate over a shared scan with
NULL, duplicate and empty cases. -/
private def eligibleRows : Table :=
  [["'EU'", "dept1", 10], ["'EU'", .null, 7], ["'EU'", "dept1", 10], ["'EU'", "dept3", 11]]

private def keptRows : Table := [["'EU'", "dept1", 10], ["'EU'", "dept1", 10], ["'EU'", "dept3", 11]]

private def emptyDB : DB := fun _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem regression :
    MultiRoot.step filterThroughGrouping (agg setsAll regionIsEU scan []) =
      pushed setsAll regionIsEU scan [] ∧
    (agg setsAll regionIsEU scan []).eval data = eligibleRows ∧
    (pushed setsAll regionIsEU scan []).eval data = eligibleRows ∧
    (agg setsRollup deptNotNull scan []).eval data = keptRows ∧
    (pushed setsRollup deptNotNull scan []).eval data = keptRows ∧
    (agg setsAll regionIsEU scan []).validate (request setsAll regionIsEU .exact true).sources =
      some [[.number, .number, .number], [.number, .number, .number], [.number, .number, .number]] := by
  decide

/-- Real optimizer runs: exact, bounded 1, hep 1 and the disabled control. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request setsAll regionIsEU strategy enabled) | return false
  let shape := if enabled then r.plan == pushed setsAll regionIsEU scan []
               else r.plan == agg setsAll regionIsEU scan []
  let costOK := if enabled then r.cost < opt.objective (agg setsAll regionIsEU scan [])
                else r.cost == opt.objective (agg setsAll regionIsEU scan [])
  return shape && costOK && r.execute data == [eligibleRows, emptyDB "sales", eligibleRows] &&
    r.plan.validate (request setsAll regionIsEU strategy enabled).sources ==
      some [[.number, .number, .number], [.number, .number, .number], [.number, .number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false

/-- Negative controls and near misses through the real optimizer. -/
#guard Id.run do
  let some r := opt.optimize (request setsRollup deptNotNull .exact true) | return false
  return r.plan == agg setsRollup deptNotNull scan [] &&
    r.execute data == [keptRows, emptyDB "sales", keptRows]

#guard Id.run do
  let some r := opt.optimize (request setsAll (.and regionIsEU deptNotNull) .exact true) | return false
  return r.plan == agg setsAll (.and regionIsEU deptNotNull) scan []

#guard Id.run do
  let some r := opt.optimize (request setsAll (.and regionIsEU (.eq (.col 0) (.lit "'US'"))) .exact true)
  | return false
  return r.plan == agg setsAll (.and regionIsEU (.eq (.col 0) (.lit "'US'"))) scan []

#guard Id.run do
  let some r := opt.optimize (request setsAll regionIsEU .exact true) | return false
  return r.execute emptyDB == [emptyDB "sales", emptyDB "sales", emptyDB "sales"]

/-- Two roots sharing the same scan and the same eligible filter: both roots are
rewritten and both keep the shared scan. -/
#guard Id.run do
  let sets := setsAll
  let p := regionIsEU
  let m : MultiRoot :=
    ⟨[.filter p 0, .aggregate { keys := [.col 0, .col 1], sets := sets,
        calls := [{ fn := .sum, arg := some (.col 2) }] } 0, scan,
      .filter p 0, .aggregate { keys := [.col 0, .col 1], sets := sets,
        calls := [{ fn := .sum, arg := some (.col 2) }] } 2, scan],
      [0, 4, 0, 0]⟩
  let q : OptimizationRequest :=
    { plan := m, sources := fun _ => some [.number, .number, .number],
      strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  let out := pushed sets p scan [.filter p 0,
    .aggregate { keys := [.col 0, .col 1], sets := sets,
      calls := [{ fn := .sum, arg := some (.col 2) }] } 2, scan]
  return r.plan == ⟨[.aggregate { keys := [.col 0, .col 1], sets := sets,
      calls := [{ fn := .sum, arg := some (.col 2) }] } 0, .filter p 0, scan,
    .aggregate { keys := [.col 0, .col 1], sets := sets,
      calls := [{ fn := .sum, arg := some (.col 2) }] } 2, .filter p 0, scan],
    [0, 4, 0, 0]⟩ &&
    r.execute data == [eligibleRows, emptyDB "sales", eligibleRows,
      eligibleRows, emptyDB "sales", eligibleRows]

def evidence : Evidence :=
  ⟨"pred.having-grouping-sets", ``pushDownRule, ``sound, ``Optimizer.optimize, ``regression,
   "HAVING on a key present in every grouping set is pushed below GROUPING SETS; predicates on rolled-up keys and aggregate-containing predicates stay in HAVING"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredHavingGroupingSets
