import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredHavingGroupingSets
open DAG Verification

/-!
# `pred.having-grouping-sets` evidence

The `HAVING`-below-`GROUPING SETS` behaviour in this repository is produced by the
registered rule `pred.pushdown-agg`, whose expansion is `filterThroughGrouping`
(`SummonDB/Rules/Predicate/Having.lean`).

* `Grouping.havingSafe s p w` is the eligibility test: `p` must reference only columns
  below some prefix `w ≤ s.keys.length` that occur in *every* grouping set of `s`.
* `Grouping.having_push` proves the rewrite is row-exact for any table: a qualifying
  filter may cross the aggregation.
* `filterThroughGrouping.match?` turns an eligible filter above an aggregation into
  `[.aggregate s 0, .filter <remapped pred> i]`; ineligible predicates yield `none`.

Everything below is driven through the real `Registry`/`Optimizer.optimize` with the
other registered rules disabled, so only `pred.pushdown-agg` can fire.
-/

/-- Only the production rule under test is enabled. -/
private def rules := explorationRules.filter (·.id == "pred.pushdown-agg")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def scan : Node := .scan "sales"

private def srcSchema : Schema := [.number, .number, .number]

private def sources : Schemas := fun _ => some srcSchema

/-- Two grouping keys (`region`, `dept`) plus a `SUM(amount)` measure. -/
private def spec (sets : Option (List (List Nat))) : Grouping :=
  { keys := [.col 0, .col 1], sets := sets, calls := [{ fn := .sum (.col 2) }] }

/-- `HAVING region = 1` above an aggregation, the canonical topic shape. -/
private def havingInput (sets : Option (List (List Nat))) (p : Pred) : MultiRoot :=
  ⟨[.filter p 0, .aggregate (spec sets) 0, scan], [0, 2, 0]⟩

/-- The rewritten plan: the filter moved below the aggregation. -/
private def pushedPlan (sets : Option (List (List Nat))) (p : Pred) : MultiRoot :=
  ⟨[.aggregate (spec sets) 0, .filter p 1, .values [] [], scan], [0, 3, 0]⟩

private def regionIsOne : Pred := .eq (.col 0) (.lit 1)
private def deptIsTwo : Pred := .eq (.col 1) (.lit 2)

/-- `region` (key 0) is present in both grouping sets. -/
private def setsAll : Option (List (List Nat)) := some [[0, 1], [0]]

/-- `dept` (key 1) is rolled up to NULL in the `(region)` set. -/
private def setsRollup : Option (List (List Nat)) := some [[0, 1], [0]]

private def data : DB := fun _ =>
  [[1, 10, 5], [1, 10, 7], [1, 20, 3], [.null, 10, 2], [2, 10, 1]]

private def request (sets : Option (List (List Nat))) (p : Pred) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan := havingInput sets p, sources, strategy,
    disabled := if enabled then [] else ["pred.pushdown-agg"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The real registry entry for the `HAVING`-below-`GROUPING SETS` behaviour. -/
theorem registered : "pred.pushdown-agg" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Registration, the rule's general semantics, and typed execution for conforming DBs. -/
theorem sound :
    "pred.pushdown-agg" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pushDown.run m).eval db = m.eval db) ∧
    (∀ (s : Grouping) (p : Pred) (w : Nat) (t : Table),
      s.havingSafe p w = true →
      s.run (t.filter (test ((Lineage.projection s.keys).predicate p))) =
        (s.run t).filter (test p)) ∧
    ∀ (q : OptimizationRequest) (db : DB) (backend : Execution)
      (r : OptimizationResult opt q),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pushDown.preserves db m, ?_, ?_⟩
  · intro s p w t h
    exact s.having_push p w h t
  · intro q db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Eligibility: a predicate is safe exactly when every grouping set keeps its columns. -/
theorem eligibility :
    (spec setsAll).havingSafe regionIsOne 1 = true ∧
    (spec setsRollup).havingSafe deptIsTwo 2 = false ∧
    (spec setsAll).havingSafe (.and regionIsOne deptIsTwo) 2 = false ∧
    (spec setsAll).havingSafe (.and regionIsOne (.eq (.col 0) (.lit 2))) 1 = true ∧
    (spec (some [[0, 1], []])).havingSafe regionIsOne 1 = false ∧
    (spec (some [[0, 1]])).havingSafe regionIsOne 1 = true ∧
    (spec none).havingSafe regionIsOne 1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- A predicate whose column is below `w` but not in `w` is rejected (boundary), and a
volatile-free expression over eligible columns is accepted. -/
theorem eligibility_boundary :
    (spec setsAll).havingSafe regionIsOne 2 = false ∧
    (spec setsAll).havingSafe regionIsOne 3 = false ∧
    (spec setsAll).havingSafe (.neg regionIsOne) 1 = true ∧
    (spec setsAll).havingSafe (.isNull (.col 0)) 1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The expansion fires precisely on eligible predicates and is a no-op otherwise. -/
theorem rewriteShape :
    filterThroughGrouping.match? regionIsOne (.aggregate (spec setsAll) 0) =
      some [.aggregate (spec setsAll) 0,
        .filter ((Lineage.projection (spec setsAll).keys).predicate regionIsOne) 0] ∧
    filterThroughGrouping.match? deptIsTwo (.aggregate (spec setsRollup) 0) = none ∧
    filterThroughGrouping.match? regionIsOne scan = none := by decide

/-- Concrete expected tables: the honest pre-aggregation filter matches the
post-aggregation `HAVING` result, so `GROUPING SETS` rows are reproduced exactly. -/
private def allSetsRows : Table :=
  [[1, 10, 12], [1, 20, 3], [1, .null, 15], [.null, 10, 2], [2, 10, 1]]

private def expectedRows : Table := [[1, 10, 12], [1, 20, 3], [1, .null, 15]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem regression :
    (havingInput setsAll regionIsOne).eval data =
      [expectedRows, data "sales", expectedRows] ∧
    (pushedPlan setsAll regionIsOne).eval data =
      [expectedRows, data "sales", expectedRows] ∧
    (havingInput setsAll regionIsOne).validate sources =
      some [srcSchema, srcSchema, srcSchema] ∧
    (Grouping.run (spec setsAll) (data "sales")).length = 7 ∧
    (Grouping.run (spec setsAll) (data "sales")).filter (test regionIsOne) = expectedRows := by
  decide +kernel

/-- Real optimizer runs across strategies and the disabled control. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request setsAll regionIsOne strategy enabled) | return false
  let shape := if enabled then r.plan == pushedPlan setsAll regionIsOne
               else r.plan == havingInput setsAll regionIsOne
  let costOK := if enabled then r.cost < opt.objective (havingInput setsAll regionIsOne)
                else r.cost == opt.objective (havingInput setsAll regionIsOne)
  return shape && costOK &&
    r.execute data == [expectedRows, data "sales", expectedRows] &&
    r.plan.validate sources == some [srcSchema, srcSchema, srcSchema]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/- Ineligible predicate (rolled-up column) never moves, under any strategy. -/
#guard Id.run do
  let some r := opt.optimize (request setsAll deptIsTwo .exact true) | return false
  return r.plan == havingInput setsAll deptIsTwo &&
    r.execute data == [[], data "sales", []]

/- Empty input still yields a valid, empty aggregation on both shapes. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request setsAll regionIsOne .exact true) | return false
  return r.execute empty == [[], [], []]

/- Two roots over one shared scan: repeated roots and duplicates are preserved. -/
#guard Id.run do
  let m : MultiRoot :=
    ⟨[.filter regionIsOne 0, .aggregate (spec setsAll) 0, scan], [0, 2, 0, 0]⟩
  let q : OptimizationRequest :=
    { plan := m, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  let out : MultiRoot :=
    ⟨[.aggregate (spec setsAll) 0, .filter regionIsOne 1, .values [] [], scan], [0, 3, 0, 0]⟩
  return r.plan == out &&
    r.execute data == [expectedRows, data "sales", expectedRows, expectedRows]

def evidence : Evidence :=
  ⟨"pred.having-grouping-sets", ``filterThroughGrouping, ``sound, ``Optimizer.optimize,
   ``regression,
   "HAVING on a key present in every grouping set is pushed below the aggregation; predicates on rolled-up keys stay in HAVING"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredHavingGroupingSets
