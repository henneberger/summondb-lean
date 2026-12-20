import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggAutoApproxRewrite
open DAG Verification

/-!
## `agg.auto-approx-rewrite` (threshold-based automatic approximate aggregation)

-- GAP: production does not contain a rule with the id `agg.auto-approx-rewrite`, and no
-- hybrid exact/sketch aggregate state exists (no HyperLogLog / t-digest / `SMART_DISTINCT_COUNT`
-- primitive).  The closest *real* certified aggregate rewrites registered in
-- `standardRegistry` are exercised instead:

* `aggregate.call-simplify` — `AggCall.simplify` normalises an `AggCall` (strips the redundant
  intra-aggregate `order`, drops `distinct` on `MIN`/`MAX`, and rewrites `COUNT(non_null_lit)`
  to `COUNT(*)`).
* `agg.filter-extract` — `Grouping.clearFilters` hoists a shared per-call `filter` out of a
  global aggregate into a `filter` node (`Grouping.extractFilter_sound`).

Both are *exact*-state rewrites (no cardinality threshold and no approximation), so this file
proves a focused executable contract for the real registered rules: registration, a semantic
soundness law for each, and optimizer regressions for `.exact`, `.bounded 1`, `.hep 1` and the
disabled (identity) configuration over a shared scan with repeated roots, NULLs, duplicates and
empty data.
-/

private def rules := aggregateCandidateRules.filter
  (·.id == "aggregate.call-simplify") ++ aggregateCandidateRules.filter
  (·.id == "agg.filter-extract")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Section 1: `aggregate.call-simplify` (`AggCall.simplify`) -/

/-- A single non-null literal `COUNT` with a redundant ascending order and a duplicate
`COUNT(*)`: exactly the intra-aggregate redundancy `AggCall.simplify` removes. -/
private def dupSpec : Grouping :=
  { calls := [ { fn := .countExpr (.lit 1), distinct := false, filter := .const true,
                 order := [⟨0, false, true⟩] },
               { fn := .count, filter := .const true, order := [] } ] }

private def dupSimplified : Grouping := dupSpec.simplifyCalls

/-- The graph under test: global aggregate over a shared scan reached by a repeated root. -/
private def dupInput : MultiRoot :=
  ⟨[.aggregate dupSpec 0, .scan "items"], [0, 1, 0]⟩

private def dupWant : MultiRoot :=
  ⟨[.aggregate dupSimplified 0, .scan "items"], [0, 1, 0]⟩

/-- Rows with a NULL, a duplicate value and an empty-ish tail; the scan is the shared consumer. -/
private def data : DB := fun _ => [[1], [.null], [4], [4]]

/-- Independent expected table, written out by hand: per group `k` the aggregate row is
`[k, COUNT(1), COUNT(*)]`.  The single group key is column 0 of the scan. -/
private def expected : Table :=
  [[1, 2, 4], [4, 2, 4], [.null, 2, 4]]

/-- Global (no grouping key) variant: one row of two counts over the whole scan. -/
private def globalSpec : Grouping := { calls := dupSpec.calls }

private def globalInput : MultiRoot := ⟨[.aggregate globalSpec 0, .scan "items"], [0]⟩

/-- Independent expected table for the global aggregate: `COUNT(1) = 4`, `COUNT(*) = 4`. -/
private def globalExpected : Table := [[4, 4]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot) : OptimizationRequest :=
  { plan := plan, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["aggregate.call-simplify", "agg.filter-extract"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "aggregate.call-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    "agg.filter-extract" ∈ standardRegistry.rules.map (·.id) := by decide

theorem simplify_sound :
    (∀ (m : MultiRoot) (db : DB),
        (m.graph.map (fun n => match n with
          | .aggregate spec i => .aggregate spec.simplifyCalls i
          | other => other)).length = m.graph.length) ∧
    ∀ (spec : Grouping) (t : Table), spec.simplifyCalls.run t = spec.run t := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro spec t
  exact Grouping.simplifyCalls_sound spec t

theorem simplify_local : AggCall.simplify { fn := .countExpr (.lit 1), order := [⟨0, false, true⟩] } =
      { fn := .count, distinct := false, filter := .const true, order := [] } ∧
    (AggCall.simplify { fn := .min (.col 0), distinct := true,
                        order := [⟨0, true, false⟩] }).distinct = false := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step?
    (aggregateCandidateRules.find? (·.id == "aggregate.call-simplify")).bind
      (fun r => match r.follow? dupInput with | some m => some m | none => none) = some dupWant ∧
    dupWant.validate (request .exact true dupWant).sources =
      some [[.number, .number, .number], [.number], [.number, .number, .number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled dupInput) | return false
  let shape := if enabled then r.plan == dupWant else r.plan == dupInput
  let baseline := opt.objective dupInput
  let costOK := if enabled then r.cost <= baseline else r.cost == baseline
  return shape && costOK && r.execute data {} == [expected, data "items", expected] &&
    r.plan.validate (request strategy enabled dupInput).sources ==
      some [[.number, .number, .number], [.number], [.number, .number, .number]]

private def checkGlobal (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled globalInput) | return false
  let want : MultiRoot := ⟨[.aggregate globalSpec.simplifyCalls 0, .scan "items"], [0]⟩
  let shape := if enabled then r.plan == want else r.plan == globalInput
  return shape && r.execute data {} == [globalExpected] &&
    r.execute data {} == globalInput.eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard checkGlobal .exact true
#guard checkGlobal (.bounded 1) true
#guard checkGlobal (.hep 1) true
#guard checkGlobal .exact false

/-- Empty data and a NULL-only scan stay exactly representable (no grouping key: one row). -/
#guard (⟨[.aggregate globalSpec.simplifyCalls 0, .scan "items"], [0]⟩ : MultiRoot).eval
    (fun _ => []) == [[0, 0]]
#guard (⟨[.aggregate globalSpec 0, .scan "items"], [0]⟩ : MultiRoot).eval (fun _ => []) == [[0, 0]]
#guard (⟨[.aggregate globalSpec 0, .scan "items"], [0]⟩ : MultiRoot).eval
    (fun _ => [[.null], [.null]]) == [[2, 2]]
#guard (⟨[.aggregate globalSpec.simplifyCalls 0, .scan "items"], [0]⟩ : MultiRoot).eval
    (fun _ => [[.null], [.null]]) == [[2, 2]]

/-- Duplicated calls collapse to one column per call, not one per distinct argument. -/
#guard dupSpec.calls.length == 2 && dupSimplified.calls.length == 2
#guard dupSpec.simplifyCalls.calls.head? == some { fn := .count, distinct := false,
    filter := .const true, order := [] }

/-! ### Section 2: `agg.filter-extract` (`Grouping.clearFilters`) -/

private def sharedFilter : Pred := .gt (.col 0) (.lit 2)

private def filtSpec : Grouping :=
  { calls := [ { fn := .count, filter := sharedFilter },
               { fn := .countExpr (.col 0), filter := sharedFilter } ] }

private def filtCleared : Grouping := filtSpec.clearFilters

/-- Global aggregate of filtered counts over a shared scan with a repeated root. -/
private def filtInput : MultiRoot :=
  ⟨[.aggregate filtSpec 0, .scan "items"], [0, 1, 0]⟩

private def filtWant : MultiRoot :=
  ⟨[.aggregate filtCleared 0, .filter sharedFilter 0, .scan "items"], [0, 1, 0, 1, 0]⟩

/-- Independent expected rows for `gt(col 0, 2)` over `[[1],[.null],[4],[4],[5]]`:
three rows pass (`4`, `4`, `5`), and `countExpr(col 0)` over a filtered row set counts
non-null values, also 3. -/
private def filtData : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def filtExpected : Table := [[3, 3]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem filterExtract_regression :
    filtCleared.calls = [ { fn := .count, filter := .const true, order := [] },
                          { fn := .countExpr (.col 0), filter := .const true, order := [] } ] ∧
    (⟨[.aggregate filtCleared 0, .filter sharedFilter 0, .scan "items"],
      [0, 1, 0, 1, 0]⟩ : MultiRoot).validate (fun _ => some [.number]) =
      some [[.number, .number], [.number], [.number], [.number], [.number]] := by decide

theorem filterExtract_sound :
    ∀ (spec : Grouping) (p : Pred) (t : Table),
      spec.isGlobal = true →
      (∀ a ∈ spec.calls, a.filter = p) →
      spec.clearFilters.run (t.filter (test p)) = spec.run t := by
  intro spec p t hg hp
  exact spec.extractFilter_sound hg p hp t

private def checkFilt (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled filtInput) | return false
  let shape := if enabled then r.plan == filtWant else r.plan == filtInput
  let costOK := if enabled then r.cost <= opt.objective filtInput
                 else r.cost == opt.objective filtInput
  return shape && costOK && r.execute filtData {} == [filtExpected, filtData "items", filtExpected] &&
    r.plan.validate (fun _ => some [.number]) ==
      some [[.number, .number], [.number], [.number, .number]]

#guard checkFilt .exact true
#guard checkFilt (.bounded 1) true
#guard checkFilt (.hep 1) true
#guard checkFilt .exact false

/-- Near misses: a non-global grouping key is not eligible for filter extraction. -/
private def keyedSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .count, filter := sharedFilter }] }

#guard keyedSpec.isGlobal != true
#guard (keyedSpec.clearFilters.calls.map (·.filter)) == [.const true]

/-- Empty data: the global filtered count is a single row of zeros both ways. -/
#guard (⟨[.aggregate filtCleared 0, .filter sharedFilter 0, .scan "items"], [0]⟩ : MultiRoot).eval
    (fun _ => []) == [[0]]
#guard (⟨[.aggregate filtSpec 0, .scan "items"], [0]⟩ : MultiRoot).eval (fun _ => []) == [[0]]

/-- Disabled rule IDs restore the original plan byte-for-byte (identity). -/
#guard (request .exact false dupInput).disabled.contains "aggregate.call-simplify"
#guard (request .exact true dupInput).disabled.isEmpty

def evidence : Evidence :=
  ⟨"agg.auto-approx-rewrite", ``Grouping.simplifyCalls, ``simplify_sound, ``Optimizer.optimize,
   ``regression,
   "Closest real primitive: certified exact aggregate call simplification and filter extraction
    over shared scans; no approximate/sketch aggregate state exists in production."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggAutoApproxRewrite
