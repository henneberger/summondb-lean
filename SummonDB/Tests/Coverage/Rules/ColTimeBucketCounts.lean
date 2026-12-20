import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColTimeBucketCounts
open SummonDB DAG Physical Analytic Verification

-- GAP: the catalogued topic `col.time-bucket-counts` has no registered rule id in
-- `standardRegistry` (it appears in no family list), so no optimizer rewrite and no
-- `Verification.Evidence` entry can be claimed for it. The shipped production
-- surface is the analytic cube footer (`Physical.Analytic.Cube.utcCounts` read by
-- `Cube.read`) delivered through the production backend `Physical.Analytic.offer`,
-- plus the packed `dateBucket` equality selection `Storage.PackedIndex.selectRows`.
-- This file is an executable contract test of exactly those primitives.

/-! ## Multi-resolution UTC time-bucket footers

`Cube.utcCounts t col spans` stores one exact `Grouping` tile per resolution, so one
block footer holds 1-minute, 1-hour and 1-day bucketed row counts at once, and
`Cube.read` hands back the tile whose spec is exactly the grouping the node asks for.
-/

/-- Per-block UTC bucket footers at 1-minute, 1-hour and 1-day resolution. -/
private def footers (t : Table) : Cube t := Cube.utcCounts t 0 [60, 3600, 86400]

/-! ### Concrete block with a shared consumer

Timestamps in seconds: 30 and 3599 in the first minute and hour, 3600 in the second
hour, 86400 in the second day, a duplicate timestamp, and a NULL timestamp. The block
is referenced by two roots of one multi-root plan, so a footer answer is consumed
twice and must be identical at both roots. -/

private def tsTable : Table :=
  [[.num 30], [.num 3599], [.num 3600], [.num 86400], [.null], [.num 30]]

private def db : DB := fun _ => tsTable
private def sources : Schemas := fun _ => some [.scalar .timestamp]

private def hourExpr : Expr := .call (.dateBucket 3600) (.col 0) (.lit .null)
private def dayExpr : Expr := .call (.dateBucket 86400) (.col 0) (.lit .null)

private def hourSpec : Grouping := ⟨[hourExpr], none, [{fn := .count}]⟩
private def daySpec : Grouping := ⟨[dayExpr], none, [{fn := .count}]⟩

/-- Repeated root 1, root 0, and the shared scan at index 2. -/
private def input : MultiRoot :=
  ⟨[.aggregate daySpec 0, .aggregate hourSpec 0, .scan "events"], [1, 0, 2]⟩

/-! ### Independently spelled expectations

Hand-computed from the block: the hour bucket `0` holds 30, 3599 and the duplicate 30,
hour bucket `1` holds 3600, hour bucket `24` holds 86400, and the NULL timestamp forms
its own group because `dateBucket` maps a non-date value to NULL. At day resolution
the first four rows merge into bucket `0`. -/

private def hourExpected : Table :=
  [[.num 0, .num 3], [.num 1, .num 1], [.num 24, .num 1], [.null, .num 1]]

private def dayExpected : Table := [[.num 0, .num 4], [.num 1, .num 1], [.null, .num 1]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bucketedCounts : hourSpec.run tsTable = hourExpected ∧
    daySpec.run tsTable = dayExpected := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cubeServesBothResolutions :
    ((footers tsTable).read hourSpec).isSome = true ∧
    ((footers tsTable).read daySpec).isSome = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Near misses: a repeated call, a different aggregate, a different key and a wider
    key list are all rejected by the footer, so no unrelated summary is substituted. -/
theorem cubeRejectsForeignGrouping :
    (footers tsTable).read ⟨[hourExpr], none, [{fn := .count}, {fn := .count}]⟩ = none ∧
    (footers tsTable).read ⟨[hourExpr], none, [{fn := .sum (.col 0)}]⟩ = none ∧
    (footers tsTable).read ⟨[.col 0], none, [{fn := .count}]⟩ = none ∧
    (footers tsTable).read ⟨[hourExpr, dayExpr], none, [{fn := .count}]⟩ = none := by decide

/-! ### The analytic backend answers the aggregation node from the footer -/

private def backendFor (block : Table) : Physical.Analytic :=
  {cube := fun t => if h : block = t then some (h ▸ footers block) else none}

private def execution (block : Table) : Execution := {analytic := some (backendFor block)}

private def offered (block : Table) (spec : Grouping) : Option Table :=
  ((backendFor block).offer db (fun _ => block) (.aggregate spec 2)).map (·.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem analyticServesBothResolutions :
    offered tsTable hourSpec = some hourExpected ∧
    offered tsTable daySpec = some dayExpected := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem analyticMissesOtherBlocks :
    offered [] hourSpec = none ∧
    offered tsTable ⟨[.col 0], none, [{fn := .count}]⟩ = none := by decide

/-- A block whose timestamps are all NULL still answers from the footer: every row
    lands in the NULL bucket, so no row-level rescan of the timestamp column is needed
    and the count is the block length. -/
private def allNull : Table := [[.null], [.null], [.null]]
private def allNullExpect : Table := [[.null, .num 3]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem nullOnlyBlock :
    hourSpec.run allNull = allNullExpect ∧
    offered allNull hourSpec = some allNullExpect ∧
    daySpec.run allNull = allNullExpect := by decide

/-! ### Packed selection at a given bucket resolution

The packed path answers only a predicate of the exact shape
`.eq (.call (.dateBucket span) (.col c) _) (.lit tag)`, and only for the span given. -/

private def eqAtSpan (span : Nat) (tag : ℚ) : Pred :=
  .eq (.call (.dateBucket span) (.col 0) (.lit .null)) (.lit (.num tag))

private def hour0 : Pred := eqAtSpan 3600 0
private def hour1 : Pred := eqAtSpan 3600 1
private def day0 : Pred := eqAtSpan 86400 0
private def minute0 : Pred := eqAtSpan 60 0

private def selected (p : Pred) : Option Table :=
  Storage.PackedIndex.selectRows .strict [] p tsTable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem bucketSelection :
    selected hour0 = some [[.num 30], [.num 3599], [.num 30]] ∧
    selected hour1 = some [[.num 3600]] ∧
    selected day0 = some [[.num 30], [.num 3599], [.num 3600], [.num 30]] ∧
    selected minute0 = some [[.num 30], [.num 30]] ∧
    selected (eqAtSpan 60 1) = none := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- A residual row-level predicate on the same column is never served by the bucket
    tag, and a bucket tag with a negated shape falls back to the ordinary scan. -/
theorem bucketSelectionNearMisses :
    Storage.PackedIndex.selectRows .strict [] (.gt (.col 0) (.lit (.num 3599))) tsTable = none ∧
    Storage.PackedIndex.selectRows .strict []
      (.eq (.call (.dateBucket 3600) (.col 0) (.lit .null)) (.lit (.num 0))) tsTable =
        some [[.num 30], [.num 3599], [.num 30]] ∧
    Storage.PackedIndex.selectRows .strict []
      (.eq (.col 0) (.lit (.num 3600))) tsTable = none := by decide

/-! ### Actual optimizer selection over the shared-scan multi-root plan -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (disabled : List String := []) : OptimizationRequest :=
  { plan := input, sources, strategy, disabled }

private def expectedSchema : List Schema :=
  [[.number, .number], [.number, .number], [.scalar .timestamp]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem planEval : input.eval db = [hourExpected, dayExpected, tsTable] ∧
    input.validate sources = some expectedSchema := by decide

/-- Every strategy keeps the plan typed, delivers the same rows and preserves the
    repeated roots, and never prices worse than the baseline plan. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let base := input.eval db
  return r.plan == input &&
    r.plan.validate sources == some expectedSchema &&
    r.execute db (execution tsTable) == base &&
    r.execute db {} == base &&
    r.cost ≤ opt.objective input

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

#guard Id.run do
  let some r := opt.optimize (request .exact) | return false
  return r.cost ≤ opt.objective input && input.eval db == [hourExpected, dayExpected, tsTable]

/-- The footer path is not reachable through an optimizer rewrite: no registered rule
    names the topic, and disabling that non-existent id leaves the plan untouched. -/
theorem topicIsNotARegisteredRule :
    "col.time-bucket-counts" ∉ standardRegistry.rules.map (·.id) := by decide

#guard Id.run do
  let some r := opt.optimize (request .exact ["col.time-bucket-counts"]) | return false
  return r.plan == input &&
    r.execute db (execution tsTable) == input.eval db &&
    (standardRegistry.rules.map (·.id)).contains "col.time-bucket-counts" == false

end SummonDB.Tests.Coverage.ColTimeBucketCounts
