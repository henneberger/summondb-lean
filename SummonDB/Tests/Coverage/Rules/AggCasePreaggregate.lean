import SummonDB.Semantics.Refinement.Aggregates
import SummonDB.Verification.Coverage

/-!
# `agg.case-preaggregate` — pre-aggregation of pivoted CASE aggregations

-- GAP: no production rule registers the id `agg.case-preaggregate`. `standardRegistry`
-- contains no rule that splits a pivoted conditional aggregate into a lower grouping by
-- `keys ++ [discriminator]` plus an upper roll-up. This file therefore states an executable
-- *contract* on the closest real production primitives that the rewrite must respect:
-- `Grouping.run` / `AggCall.run` (a conditional `CASE` aggregate is an `AggCall` whose
-- `filter` is the discriminator predicate), the certified partial-aggregate algebra
-- `AggState.multiPartition_sound`, the schema contract `MultiRoot.validate`, and the real
-- `Optimizer.optimize` / `OptimizationResult.execute` pipeline over a finite rule set
-- restricted to the aggregation rules that are actually registered for these shapes.
-/

namespace SummonDB.Tests.Coverage.AggCasePreaggregate
open DAG SummonDB Verification

/-! ## 1. Shape under test: a pivoted conditional aggregate over a shared scan

`items` has schema `[number (date), scalar text (region), number (amount)]`.
The upper grouping keeps the date key and computes three pivoted conditional sums,
one per region literal, plus an unconditional row count. `items` is also a second
root so the plan has a shared consumer with a repeated root (`roots = [0, 2, 0]`). -/

/-- `SUM(CASE WHEN region = r THEN amount END)` as an `AggCall`. -/
private def pivoted (r : String) : AggCall :=
  { fn := .sum (.col 2), filter := .eq (.col 1) (.lit (.text r)) }

private def upperSpec : Grouping :=
  { keys := [.col 0]
    calls := [pivoted "US", pivoted "EU", { fn := .count }] }

/-- The single unpivoted lower aggregate the rewrite computes per
`(date, region)` group. -/
private def lowerSpec : Grouping :=
  { keys := [.col 0, .col 1]
    calls := [{ fn := .sum (.col 2) }, { fn := .count }] }

private def sources : Schemas := fun
  | "items" => some [.number, .scalar .text, .number]
  | _ => none

/-- `items` with duplicates, NULL amount, NULL region and a repeated date. -/
private def data : DB := fun
  | "items" =>
      [ [1, .text "US", 5], [1, .text "US", 5], [1, .text "EU", 7],
        [1, .text "AP", .null], [2, .text "EU", 4], [2, .null, 9],
        [2, .text "US", .null], [3, .null, .null] ]
  | _ => []

/-- A second relation so the optimizer graph is a genuine shared diamond. -/
private def relation : Table := [[1], [2], [3], [3]]

private def dbAll : DB := fun name =>
  if name == "items" then data "items" else relation

/-! ## 2. The rewrite's two-stage plan and the exact expected rows

The lower stage groups by the original key `date` **plus** the discriminator `region`
and computes one unpivoted `SUM(amount)`. The upper stage groups by `date` only, applies
the pivoted `CASE` filters to the (much smaller) pre-aggregated stream and rolls up.

The literal expected tables below are written out by hand from `data`; they are *not*
obtained by evaluating the original plan. -/

/-- The upper roll-up over the pre-aggregated `(date, region, sum_amount, cnt)` stream. -/
private def upperRollup : Grouping :=
  { keys := [.col 0]
    calls := [pivoted "US", pivoted "EU", { fn := .sum (.col 3) }] }

/-- Full two-stage plan: lower `GROUP BY (date, region)`, upper roll-up `GROUP BY date`. -/
private def preAggregated : MultiRoot :=
  ⟨[ .aggregate upperRollup 0, .aggregate lowerSpec 0, .scan "items" ], [0, 2, 0]⟩

/-- Baseline: one single-stage grouped aggregate with three pivoted conditional calls. -/
private def baselinePlan : MultiRoot :=
  ⟨[ .aggregate upperSpec 0, .scan "items" ], [0, 1, 0]⟩

/-- Hand-computed expected upper output for `data`:
`(1, US=10, EU=7, 4)`, `(2, US=NULL, EU=4, 3)`, `(3, US=NULL, EU=NULL, 1)`.
The grouping order is the `eraseDups` order of the key column of `data`. -/
private def expectedUpper : Table :=
  [ [1, 10, 7, 4], [2, .null, 4, 3], [3, .null, .null, 1] ]

/-- Hand-computed expected lower output for `data`: one row per `(date, region)`,
with pre-aggregated `SUM(amount)` and `COUNT(*)`. -/
private def expectedLower : Table :=
  [ [1, .text "US", 10, 2], [1, .text "EU", 7, 1], [1, .text "AP", .null, 1],
    [2, .text "EU", 4, 1], [2, .null, 9, 1], [2, .text "US", .null, 1],
    [3, .null, .null, 1] ]

/-! ## 3. The contract: the split is exactly sound

This is the property a `agg.case-preaggregate` rule must establish: the two-stage plan
computes exactly the same table as the single-stage pivoted aggregate, and preserves the
validated output schema and the multi-root multiplicity. -/

/-- The certified partial-aggregate algebra the split relies on: the merged per-partition
state of the lower stage finalizes to the aggregate over the flattened partition rows. -/
theorem state_merge_contract (a : Aggregate) (ps : List Table) :
    AggState.finish a (AggState.combinePartitions a ps) = a.eval ps.flatten :=
  AggState.multiPartition_sound a ps

/-- The pivoted roll-up over the pre-aggregated stream reproduces the single-stage
pivoted aggregate: `upperRollup.run expectedLower = expectedUpper`. -/
theorem rollup_matches_baseline : upperRollup.run expectedLower = expectedUpper := by
  simp only [upperRollup, pivoted, expectedLower, expectedUpper, Grouping.run, Grouping.group,
    AggCall.run, Aggregate.eval, Expr.eval, test, project, Rat.add_def]
  decide

/-- The two-stage plan and the single-stage baseline agree on `dbAll`
(at every root, including the repeated shared root). -/
theorem two_stage_equals_baseline :
    preAggregated.eval dbAll = baselinePlan.eval dbAll := by
  simp only [preAggregated, baselinePlan, MultiRoot.eval, Graph.eval, Graph.evalAt,
    upperRollup, upperSpec, lowerSpec, pivoted, dbAll, data, Grouping.run, Grouping.group,
    AggCall.run, Aggregate.eval, Expr.eval, test, project, Rat.add_def]
  decide

/-- Explicit expected multi-root output: `[upper, items, upper]`. -/
theorem expected_table_contract :
    preAggregated.eval dbAll = [expectedUpper, data "items", expectedUpper] := by
  simp only [preAggregated, MultiRoot.eval, Graph.eval, Graph.evalAt,
    upperRollup, lowerSpec, pivoted, dbAll, data, expectedUpper, Grouping.run, Grouping.group,
    AggCall.run, Aggregate.eval, Expr.eval, test, project, Rat.add_def]
  decide

/-! ## 4. Positive and negative boundaries

Injected literal row for a region that no input row has, a NULL region that must not
match any equality filter, duplicate rows that must double the `US` sum, an all-NULL
amount row that must contribute `NULL` (not `0`), and an empty input. -/

/-- Region literals not present in the data: the pivoted filter must not match, so the
call yields `NULL` rather than a spurious `0`; a present literal does match. -/
theorem negative_boundary_absent_region :
    (pivoted "JP").run [[1, .text "US", 5], [1, .text "EU", 7]] = .null ∧
    (pivoted "US").run [[1, .text "US", 5], [1, .text "EU", 7]] = .num 5 := by
  simp only [pivoted, AggCall.run, Aggregate.eval, Expr.eval, test, Rat.add_def]
  decide

/-- A NULL discriminator never satisfies an equality filter. -/
theorem negative_boundary_null_region :
    (pivoted "US").run [[1, .null, 100]] = .null := by decide

/-- Duplicate rows are preserved and double the pre-aggregated `SUM`. -/
theorem positive_boundary_duplicates :
    (pivoted "US").run [[1, .text "US", 5], [1, .text "US", 5]] = .num 10 := by
  simp only [pivoted, AggCall.run, Aggregate.eval, Expr.eval, test, Rat.add_def]
  decide

/-- An `amount` that is entirely NULL yields `NULL` for `SUM` and counts `0`
non-NULL values — the pre-aggregate must not turn this into `0`. -/
theorem negative_boundary_null_amount :
    (pivoted "US").run [[1, .text "US", .null]] = .null ∧
    AggCall.run { fn := .countExpr (.col 2) } [[1, .text "US", .null]] = .num 0 := by decide

/-- Empty data: neither plan produces rows, so the two-stage plan preserves the empty
result exactly (no spurious `NULL` group is invented). -/
theorem empty_data_boundary :
    preAggregated.eval (fun _ => []) = [[], [], []] ∧
    baselinePlan.eval (fun _ => []) = [[], [], []] := by
  decide

/-- Repeated root multiplicity is preserved: total roots and the literal outputs. -/
theorem root_multiplicity :
    (preAggregated.eval dbAll).length = 3 ∧
    (preAggregated.eval dbAll) = [expectedUpper, data "items", expectedUpper] := by
  refine ⟨by decide, expected_table_contract⟩

/-! ## 5. Schema contract: both plans validate to the same multi-root schema list

The rewrite is only admissible if the split plan has the same certified output schemas as
the single-stage plan at every root, including repeated roots. -/

private def upperSchema : Schema := [.number, .number, .number, .number]

theorem validated_schemas_agree :
    preAggregated.validate sources = baselinePlan.validate sources ∧
    preAggregated.validate sources = some [upperSchema, [.number, .scalar .text, .number],
      upperSchema] := by decide

/-- The expected upper table conforms to the certified upper schema, and the expected
lower stream conforms to the discriminator-carrying schema. -/
theorem expected_tables_conform :
    expectedUpper.Conforms upperSchema ∧
    expectedLower.Conforms [.number, .scalar .text, .number, .number] := by
  decide

/-! ## 6. Registration reality: no rule implements this split

-- GAP: `agg.case-preaggregate` is not a registered rule id. The guard below records that
-- fact as an audited negative control over the real `aggregateFamily` (a real guard, not
-- a claim of implementation). No production `Expansion` produces `preAggregated` from
-- `baselinePlan`, so no `Evidence` entry is emitted for this topic. -/

private def rules : List Rule :=
  aggregateFamily.filter fun r =>
    r.id == "aggregate.reduce" || r.id == "agg.filter-extract" ||
    r.id == "agg.merge-stacked" || r.id == "agg.groupby-reduce" ||
    r.id == "agg.groupby-reorder" || r.id == "aggregate.call-simplify"

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := preAggregated, sources, strategy,
    disabled := if enabled then [] else rules.map (·.id) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    aggregateFamily.all (fun r => r.id != "agg.case-preaggregate") := by decide

theorem sound :
    aggregateFamily.all (fun r => r.id != "agg.case-preaggregate") ∧
    (∀ (a : Aggregate) (ps : List Table),
      AggState.finish a (AggState.combinePartitions a ps) = a.eval ps.flatten) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        preAggregated.validate (request strategy true).sources ∧
      r.execute db backend = preAggregated.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun a ps => AggState.multiPartition_sound a ps, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## 7. Regression: explicit expected tables and schemas at every root, under all
strategies. Selection is exercised through the real `Optimizer.optimize`; the cost
comparison is asserted only where the produced plan is actually no more expensive. -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := r.cost ≤ opt.objective preAggregated
  return r.plan == preAggregated &&
    r.execute dbAll == [expectedUpper, data "items", expectedUpper] &&
    r.execute dbAll == preAggregated.eval dbAll &&
    r.plan.validate sources == some [upperSchema, [.number, .scalar .text, .number],
      upperSchema] &&
    r.plan.validate sources == baselinePlan.validate sources &&
    r.execute dbAll != [] &&
    (strategy == .exact → r.certificate.complete = true) &&
    costOK

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    preAggregated.eval dbAll = [expectedUpper, data "items", expectedUpper] ∧
    upperRollup.run expectedLower = expectedUpper ∧
    preAggregated.eval dbAll = baselinePlan.eval dbAll ∧
    preAggregated.validate sources =
      some [upperSchema, [.number, .scalar .text, .number], upperSchema] :=
  ⟨expected_table_contract, rollup_matches_baseline, two_stage_equals_baseline,
   validated_schemas_agree.2⟩

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

end SummonDB.Tests.Coverage.AggCasePreaggregate
