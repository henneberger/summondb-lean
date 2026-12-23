import SummonDB.Metadata.Properties.LogicalTypes
import SummonDB.Cost.Resources.LogicalSizing
import SummonDB.Statistics.Snapshot
import SummonDB.Optimizer.Standard
import SummonDB.Tests.Driver

/-!
# Wave 5–6 Logical Planner End-to-End Integration Tests

Exercises the complete Wave 5–6 stack end-to-end:
1. Exact logical types: `PrimitiveType.parse?`, `isLosslessCast`, `promote`, `intOutsideBounds`
2. Columnar logical row sizing: `LogicalSchema.estimatedRowBytes`, `RowSizing.withLogicalSchema`
3. Wave 5–6 `Builtin` evaluation (numeric, conditional, string, temporal, comparison)
   and `Optimizer.optimize` applying `scalar.normalize`
4. `SnapshotTableMeta` → `visibleBound`, `toBaseScanEvidence`, `toEvidenceBundle`,
   `prunableFragments`, `toStats`, `toStatsProvider` → `Optimizer.standard` →
   `Optimizer.optimize` on a multi-root query DAG
-/

namespace SummonDB.Tests.LogicalPlanner
open SummonDB
open SummonDB.DAG
open SummonDB.Cost
open SummonDB.Statistics

-- ============================================================================
-- 1. Exact Logical Types: parse?, isLosslessCast, promote, intOutsideBounds
-- ============================================================================

-- PrimitiveType.parse? (aliases, case-insensitivity, whitespace, DECIMAL/NUMERIC, rejections)
#guard PrimitiveType.parse? "  int4 " == some .integer
#guard PrimitiveType.parse? "INT" == some .integer
#guard PrimitiveType.parse? "bigint" == some .bigint
#guard PrimitiveType.parse? "INT1" == some .tinyint
#guard PrimitiveType.parse? "int2" == some .smallint
#guard PrimitiveType.parse? "int128" == some .hugeint
#guard PrimitiveType.parse? "UTINYINT" == some .utinyint
#guard PrimitiveType.parse? "usmallint" == some .usmallint
#guard PrimitiveType.parse? "UINTEGER" == some .uinteger
#guard PrimitiveType.parse? "UBIGINT" == some .ubigint
#guard PrimitiveType.parse? "uhugeint" == some .uhugeint
#guard PrimitiveType.parse? "bool" == some .boolean
#guard PrimitiveType.parse? "real" == some .float
#guard PrimitiveType.parse? "double precision" == some .double
#guard PrimitiveType.parse? "text" == some .varchar
#guard PrimitiveType.parse? "bytea" == some .blob
#guard PrimitiveType.parse? "uuid" == some .uuid
#guard PrimitiveType.parse? "date" == some .date
#guard PrimitiveType.parse? "time" == some .time
#guard PrimitiveType.parse? "timestamp" == some .timestamp
#guard PrimitiveType.parse? "timestamp with time zone" == some .timestamptz
#guard PrimitiveType.parse? "interval" == some .interval
#guard PrimitiveType.parse? "null" == some .sqlNull
#guard PrimitiveType.parse? "DECIMAL(18, 2)" == some (.decimal 18 2)
#guard PrimitiveType.parse? "numeric(10)" == some (.decimal 10 0)
#guard PrimitiveType.parse? "DECIMAL(38, 0)" == some (.decimal 38 0)
#guard PrimitiveType.parse? "DECIMAL(0, 0)" == none
#guard PrimitiveType.parse? "DECIMAL(39, 2)" == none
#guard PrimitiveType.parse? "DECIMAL(5, 6)" == none
#guard PrimitiveType.parse? "UNKNOWN_TYPE" == none

-- PrimitiveType.isLosslessCast
#guard PrimitiveType.isLosslessCast .integer .integer == true
#guard PrimitiveType.isLosslessCast .sqlNull .varchar == true
#guard PrimitiveType.isLosslessCast .tinyint .smallint == true
#guard PrimitiveType.isLosslessCast .smallint .integer == true
#guard PrimitiveType.isLosslessCast .integer .bigint == true
#guard PrimitiveType.isLosslessCast .bigint .hugeint == true
#guard PrimitiveType.isLosslessCast .utinyint .smallint == true
#guard PrimitiveType.isLosslessCast .uinteger .bigint == true
#guard PrimitiveType.isLosslessCast .smallint .tinyint == false
#guard PrimitiveType.isLosslessCast .tinyint .utinyint == false
#guard PrimitiveType.isLosslessCast .smallint .float == true
#guard PrimitiveType.isLosslessCast .integer .float == false
#guard PrimitiveType.isLosslessCast .integer .double == true
#guard PrimitiveType.isLosslessCast .bigint .double == false
#guard PrimitiveType.isLosslessCast .float .double == true
#guard PrimitiveType.isLosslessCast .tinyint (.decimal 3 0) == true
#guard PrimitiveType.isLosslessCast .tinyint (.decimal 2 0) == false
#guard PrimitiveType.isLosslessCast (.decimal 10 2) (.decimal 12 4) == true
#guard PrimitiveType.isLosslessCast (.decimal 10 2) (.decimal 10 3) == false
#guard PrimitiveType.isLosslessCast .date .timestamp == true
#guard PrimitiveType.isLosslessCast .date .timestamptz == true
#guard PrimitiveType.isLosslessCast .timestamp .date == false

-- PrimitiveType.promote
#guard PrimitiveType.promote .integer .integer == some .integer
#guard PrimitiveType.promote .sqlNull .bigint == some .bigint
#guard PrimitiveType.promote .varchar .sqlNull == some .varchar
#guard PrimitiveType.promote .tinyint .integer == some .integer
#guard PrimitiveType.promote .utinyint .uinteger == some .uinteger
#guard PrimitiveType.promote .tinyint .utinyint == some .smallint
#guard PrimitiveType.promote .bigint .ubigint == some .hugeint
#guard PrimitiveType.promote .hugeint .uhugeint == some .double
#guard PrimitiveType.promote .smallint .float == some .float
#guard PrimitiveType.promote .integer .float == some .double
#guard PrimitiveType.promote .bigint .double == some .double
#guard PrimitiveType.promote (.decimal 10 2) (.decimal 8 4) == some (.decimal 12 4)
#guard PrimitiveType.promote (.decimal 10 2) .integer == some (.decimal 12 2)
#guard PrimitiveType.promote (.decimal 36 2) (.decimal 36 10) == some .double
#guard PrimitiveType.promote .date .timestamp == some .timestamp
#guard PrimitiveType.promote .date .timestamptz == some .timestamptz
#guard PrimitiveType.promote .timestamp .timestamptz == some .timestamptz
#guard PrimitiveType.promote .varchar .integer == none
#guard PrimitiveType.promote .boolean .date == none

-- PrimitiveType.intOutsideBounds
#guard PrimitiveType.intOutsideBounds .tinyint (-129) == true
#guard PrimitiveType.intOutsideBounds .tinyint (-128) == false
#guard PrimitiveType.intOutsideBounds .tinyint 127 == false
#guard PrimitiveType.intOutsideBounds .tinyint 128 == true
#guard PrimitiveType.intOutsideBounds .utinyint (-1) == true
#guard PrimitiveType.intOutsideBounds .utinyint 0 == false
#guard PrimitiveType.intOutsideBounds .utinyint 255 == false
#guard PrimitiveType.intOutsideBounds .utinyint 256 == true
#guard PrimitiveType.intOutsideBounds .smallint 32768 == true
#guard PrimitiveType.intOutsideBounds .smallint (-32768) == false
#guard PrimitiveType.intOutsideBounds .varchar 999 == false
#guard PrimitiveType.intOutsideBounds .double 999 == false

example : ¬ PrimitiveType.validIntValue .tinyint 128 :=
  PrimitiveType.not_validIntValue_of_intOutsideBounds (by decide)

-- ============================================================================
-- 2. Columnar Logical Row Sizing
-- ============================================================================

private def defaultSizing : RowSizing := {}
private def wideSizing : RowSizing := { rowBytes := 128, pageBytes := 16384, hashEntryBytes := 48 }

private def ordersLogicalSchema : LogicalType.LogicalSchema :=
  [ .prim .integer                                            -- 4 bytes
  , .prim .bigint                                             -- 8 bytes
  , .prim (.decimal 18 2)                                     -- 8 bytes
  , .prim .varchar                                            -- defaultSizing.rowBytes (64)
  , .array (.prim .integer) 3                                 -- 12 bytes
  , .struct [("flag", .prim .boolean), ("ts", .prim .timestamp)] -- 1 + 8 = 9 bytes
  ]

#guard LogicalType.estimatedBytes defaultSizing (.prim .tinyint) == 1
#guard LogicalType.estimatedBytes defaultSizing (.prim (.decimal 4 2)) == 2
#guard LogicalType.estimatedBytes defaultSizing (.prim (.decimal 9 2)) == 4
#guard LogicalType.estimatedBytes defaultSizing (.prim (.decimal 18 2)) == 8
#guard LogicalType.estimatedBytes defaultSizing (.prim (.decimal 38 6)) == 16
#guard LogicalType.estimatedBytes defaultSizing (.prim .varchar) == defaultSizing.rowBytes
#guard LogicalType.estimatedBytes defaultSizing (.list (.prim .bigint)) ==
  defaultSizing.hashEntryBytes + 8
#guard LogicalType.estimatedBytes defaultSizing (.map (.prim .integer) (.prim .double)) ==
  defaultSizing.hashEntryBytes + 4 + 8
#guard LogicalSchema.estimatedRowBytes defaultSizing ordersLogicalSchema ==
  4 + 8 + 8 + defaultSizing.rowBytes + 12 + 9

private def specializedSizing : RowSizing :=
  defaultSizing.withLogicalSchema ordersLogicalSchema

#guard specializedSizing.rowBytes == LogicalSchema.estimatedRowBytes defaultSizing ordersLogicalSchema
#guard specializedSizing.pageBytes == defaultSizing.pageBytes
#guard specializedSizing.hashEntryBytes == defaultSizing.hashEntryBytes
#guard LogicalSchema.estimatedRowBytes defaultSizing ordersLogicalSchema ≤
  LogicalSchema.estimatedRowBytes wideSizing ordersLogicalSchema

-- ============================================================================
-- 3. Wave 5–6 Builtin Evaluation & scalar.normalize Optimization
-- ============================================================================

-- Numeric & conditional builtins
#guard Builtin.modulo.eval (.num 17) (.num 5) == .num 2
#guard Builtin.modulo.eval (.num (-17)) (.num 5) == .num 3
#guard Builtin.modulo.eval (.num 17) (.num 0) == .null
#guard Builtin.negate.eval (.num 42) .null == .num (-42)
#guard Builtin.negate.eval .null .null == .null
#guard Builtin.floor.eval (.num (7 / 2)) .null == .num 3
#guard Builtin.floor.eval (.num 3) .null == .num 3
#guard Builtin.ceil.eval (.num (-7 / 2)) .null == .num (-3)
#guard Builtin.ceil.eval (.num 3) .null == .num 3
#guard (Builtin.round 2).eval (.num (314159 / 100000)) .null == .num (314 / 100)
#guard (Builtin.round 0).eval (.num (5 / 2)) .null == .num 3
#guard (Builtin.round (-1)).eval (.num 27) .null == .num 30
#guard (Builtin.least .number).eval (.num 10) (.num 3) == .num 3
#guard (Builtin.least .number).eval .null (.num 3) == .num 3
#guard (Builtin.greatest .number).eval (.num 10) (.num 3) == .num 10
#guard (Builtin.greatest .number).eval (.num 10) .null == .num 10
#guard (Builtin.nullif .number).eval (.num 5) (.num 5) == .null
#guard (Builtin.nullif .number).eval (.num 5) (.num 6) == .num 5

-- String builtins
#guard Builtin.lower.eval (.text "SummonDB") .null == .text "summondb"
#guard Builtin.upper.eval (.text "SummonDB") .null == .text "SUMMONDB"
#guard Builtin.concat.eval (.text "hello ") (.text "world") == .text "hello world"
#guard Builtin.contains.eval (.text "summondb") (.text "mon") == .scalar (.bool true)
#guard Builtin.contains.eval (.text "summondb") (.text "xyz") == .scalar (.bool false)
#guard Builtin.endsWith.eval (.text "summondb") (.text "db") == .scalar (.bool true)
#guard Builtin.endsWith.eval (.text "summondb") (.text "DB") == .scalar (.bool false)
#guard Builtin.trim.eval (.text "  trimmed \t ") .null == .text "trimmed"
#guard Builtin.instr.eval (.text "banana") (.text "na") == .num 3
#guard Builtin.instr.eval (.text "banana") (.text "zz") == .num 0
#guard Builtin.instr.eval (.text "banana") (.text "") == .num 1
#guard (Builtin.replace "foo").eval (.text "foo-bar-foo") (.text "baz") == .text "baz-bar-baz"

-- Temporal builtins (2024-01-01 = day 19723, 2024-06-15 = day 19889)
private def d2024_01_01 : Cell := .scalar (.date 19723)
private def d2024_04_01 : Cell := .scalar (.date 19814)
private def d2024_06_01 : Cell := .scalar (.date 19875)
private def d2024_06_10 : Cell := .scalar (.date 19884)
private def d2024_06_15 : Cell := .scalar (.date 19889)
-- 1970-01-01 03:04:05 UTC in microseconds
private def ts_03_04_05 : Cell := .scalar (.timestamp ((3 * 3600 + 4 * 60 + 5) * 1000000))

#guard (Builtin.datePart .year).eval d2024_06_15 .null == .num 2024
#guard (Builtin.datePart .quarter).eval d2024_06_15 .null == .num 2
#guard (Builtin.datePart .month).eval d2024_06_15 .null == .num 6
#guard (Builtin.datePart .day).eval d2024_06_15 .null == .num 15
#guard (Builtin.datePart .dayOfWeek).eval d2024_06_15 .null == .num 6
#guard (Builtin.datePart .dayOfYear).eval d2024_06_15 .null == .num 167
#guard (Builtin.datePart .week).eval d2024_06_15 .null == .num 24
#guard (Builtin.datePart .hour).eval ts_03_04_05 .null == .num 3
#guard (Builtin.datePart .minute).eval ts_03_04_05 .null == .num 4
#guard (Builtin.datePart .second).eval ts_03_04_05 .null == .num 5

#guard (Builtin.dateTrunc .year).eval d2024_06_15 .null == d2024_01_01
#guard (Builtin.dateTrunc .quarter).eval d2024_06_15 .null == d2024_04_01
#guard (Builtin.dateTrunc .month).eval d2024_06_15 .null == d2024_06_01
#guard (Builtin.dateTrunc .week).eval d2024_06_15 .null == d2024_06_10

#guard (Builtin.dateAdd .day).eval d2024_06_01 (.num 14) == d2024_06_15
#guard (Builtin.dateAdd .week).eval d2024_06_01 (.num 2) == .scalar (.date 19889)
#guard (Builtin.dateAdd .month).eval d2024_01_01 (.num 3) == d2024_04_01
#guard (Builtin.dateAdd .quarter).eval d2024_01_01 (.num 1) == d2024_04_01
#guard (Builtin.dateAdd .year).eval d2024_01_01 (.num 1) == .scalar (.date (19723 + 366))

#guard (Builtin.dateDiff .day).eval d2024_06_01 d2024_06_15 == .num 14
#guard (Builtin.dateDiff .week).eval d2024_06_01 d2024_06_15 == .num 2
#guard (Builtin.dateDiff .month).eval d2024_01_01 d2024_06_15 == .num 5
#guard (Builtin.dateDiff .quarter).eval d2024_01_01 d2024_06_15 == .num 1
#guard (Builtin.dateDiff .year).eval d2024_01_01 (.scalar (.date (19723 + 366))) == .num 1

-- Comparison builtins
#guard Builtin.lessThan.eval (.num 2) (.num 5) == .scalar (.bool true)
#guard Builtin.lessThan.eval (.num 5) (.num 5) == .scalar (.bool false)
#guard Builtin.lessEq.eval (.num 5) (.num 5) == .scalar (.bool true)
#guard Builtin.greaterThan.eval (.num 7) (.num 3) == .scalar (.bool true)
#guard Builtin.greaterEq.eval (.num 3) (.num 3) == .scalar (.bool true)
#guard Builtin.lessThan.eval .null (.num 5) == .null

-- Optimizer.optimize applying scalar.normalize to Wave 5–6 builtins
private def normSources : Schemas := fun
  | "events" => some [.number, .scalar .text, .scalar .date]
  | _ => none

private def normDB : DB := fun
  | "events" =>
      [ [.num 12, .text "Alpha", d2024_06_15]
      , [.num (-7), .text "Beta", d2024_01_01]
      , [.null, .text "Gamma", d2024_04_01] ]
  | _ => []

private def builtinNormGraph : Graph :=
  [ .project
      [ .call .negate (.call .negate (.col 0) (.lit .null)) (.lit .null)
      , .call .floor (.call .floor (.col 0) (.lit .null)) (.lit .null)
      , .call .concat (.lit (.text "")) (.col 1)
      , .call .modulo (.lit (.num 17)) (.lit (.num 5))
      , .call .upper (.lit (.text "ok")) (.lit .null)
      , .call (.datePart .year) (.lit d2024_06_15) (.lit .null) ] 0
  , .filter (.and (.isNull (.call (.nullif .number) (.col 0) (.col 0)))
                  (.gt (.col 0) (.lit (.num (-100))))) 0
  , .scan "events" ]

private def scalarOnlyOpt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
    registry := (Registry.create normalizationRules).get (by decide) }

#guard Id.run do
  let req : OptimizationRequest :=
    { plan := .single builtinNormGraph, sources := normSources, strategy := .hep 2 }
  let some res := scalarOnlyOpt.optimize req | return false
  let simplified := res.plan.first
  return res.plan.valid &&
    simplified != builtinNormGraph &&
    res.execute normDB == [builtinNormGraph].map (eval normDB)

-- ============================================================================
-- 4. SnapshotTableMeta → Evidence/Stats → Optimizer.standard → Multi-Root DAG
-- ============================================================================

private def ordersBinding : SnapshotBinding :=
  { tableUuid := "tbl-orders-uuid", snapshotId := 42, schemaId := 3, positionDeletes := 50 }

private def customersBinding : SnapshotBinding :=
  { tableUuid := "tbl-customers-uuid", snapshotId := 17, schemaId := 1, equalityDeletes := 1 }

private def ordersFrag1 : FragmentMeta :=
  { fragmentId := "orders-001.parquet"
    physicalRecords := 1000
    deletedPositions := some 0
    byteSize := 64000
    zones := [(0, { bounds := some (.num 1, .num 100), hasNull := false })] }

private def ordersFrag2 : FragmentMeta :=
  { fragmentId := "orders-002.parquet"
    physicalRecords := 2000
    deletedPositions := some 50
    byteSize := 128000
    zones := [(0, { bounds := some (.num 101, .num 200), hasNull := false })] }

private def ordersFrag3 : FragmentMeta :=
  { fragmentId := "orders-003.parquet"
    physicalRecords := 1500
    deletedPositions := some 0
    byteSize := 96000
    zones := [(0, { bounds := some (.num 201, .num 300), hasNull := false })] }

private def ordersMeta : SnapshotTableMeta :=
  { tableName := "orders"
    binding := ordersBinding
    fragments := [ordersFrag1, ordersFrag2, ordersFrag3] }

private def customersFrag1 : FragmentMeta :=
  { fragmentId := "customers-001.parquet"
    physicalRecords := 100
    deletedPositions := some 0
    byteSize := 8000
    zones := [(0, { bounds := some (.num 1, .num 50), hasNull := false })] }

private def customersFrag2 : FragmentMeta :=
  { fragmentId := "customers-002.parquet"
    physicalRecords := 500
    deletedPositions := none
    hasEqualityDeletes := true
    byteSize := 40000
    zones := [(0, { bounds := some (.num 51, .num 250), hasNull := true })] }

private def customersMeta : SnapshotTableMeta :=
  { tableName := "customers"
    binding := customersBinding
    fragments := [customersFrag1, customersFrag2] }

-- visibleBound
#guard ordersMeta.visibleBound == CardBound.exact 4450
#guard customersMeta.visibleBound == { lower := 100, upper := some 600 }
#guard ordersMeta.estimatedVisibleRows == 4450
#guard customersMeta.estimatedVisibleRows == 600

-- toBaseScanEvidence
#guard ordersMeta.toBaseScanEvidence.isAccepted == true
#guard ordersMeta.toBaseScanEvidence.exactCount == some 4450
#guard customersMeta.toBaseScanEvidence.isAccepted == true
#guard customersMeta.toBaseScanEvidence.exactCount == none

-- toEvidenceBundle & revalidation
private def snapBundle : EvidenceBundle :=
  SnapshotTableMeta.toEvidenceBundle [ordersMeta, customersMeta] true

#guard snapBundle.revalidates [ordersBinding, customersBinding] == true
#guard snapBundle.revalidates [{ ordersBinding with snapshotId := 43 }, customersBinding] == false
#guard snapBundle.base.length == 2

-- prunableFragments via zone summaries
#guard (ordersMeta.prunableFragments 0 (.eq (.col 0) (.lit (.num 250)))).map (·.fragmentId) ==
  ["orders-001.parquet", "orders-002.parquet"]
#guard (ordersMeta.prunableFragments 0 (.isNull (.col 0))).length == 3
#guard (customersMeta.prunableFragments 0 (.isNull (.col 0))).map (·.fragmentId) ==
  ["customers-001.parquet"]
#guard ordersMeta.zoneSelectivityBp (.eq (.col 0) (.lit (.num 250))) == 3333

-- toStats & toStatsProvider
private def snapStats : Stats :=
  SnapshotTableMeta.toStats [ordersMeta, customersMeta]

private def snapProvider : StatsProvider :=
  SnapshotTableMeta.toStatsProvider [ordersMeta, customersMeta]

#guard snapStats.rows "orders" == 4450
#guard snapStats.rows "customers" == 600
#guard snapStats.rows "unknown" == 0
#guard (snapStats.columns "orders" 0).lower == some 1
#guard (snapStats.columns "orders" 0).upper == some 300
#guard snapProvider.base.rows "orders" == 4450
#guard snapProvider.uncertainty "orders" == some (CardBound.exact 4450)
#guard snapProvider.uncertainty "customers" == some { lower := 100, upper := some 600 }
#guard snapProvider.uncertainty "unknown" == none

-- Full pipeline: SnapshotTableMeta → toStats + RowSizing.withLogicalSchema →
-- Optimizer.standard → Optimizer.optimize on a multi-root query DAG
private def multiRootSources : Schemas := fun
  | "orders" => some [.number, .number, .scalar .text]
  | "customers" => some [.number, .scalar .text]
  | _ => none

private def multiRootDB : DB := fun
  | "orders" =>
      [ [.num 10, .num 100, .text "  paid "]
      , [.num 20, .num 250, .text " pending"]
      , [.num 10, .num 150, .text "paid "] ]
  | "customers" =>
      [ [.num 10, .text "Alice"]
      , [.num 20, .text "Bob"]
      , [.num 30, .text "Carol"] ]
  | _ => []

-- Multi-root DAG with two roots sharing the filtered orders scan:
--   Root 0: join filtered orders with customers, projecting normalized customer/status text
--   Root 1: aggregate filtered orders by customer id (sum of amount + count)
private def multiRootPlan : MultiRoot :=
  ⟨ [ -- 0: Root 0: project over join with Wave 5-6 builtins
      .project
        [ .col 0
        , .call .upper (.call .trim (.col 2) (.lit .null)) (.lit .null)
        , .call .concat (.lit (.text "")) (.col 4) ] 0
    , -- 1: inner join filtered orders (idx 1 -> node 3) with customers (idx 3 -> node 5)
      .join .inner (.eq (.col 0) (.col 3)) 1 3
    , -- 2: Root 1: aggregate filtered orders (idx 0 -> node 3)
      .aggregate { keys := [.col 0], calls := [{ fn := .sum (.col 1) }, { fn := .count }] } 0
    , -- 3: redundant trivial filter over filtered orders (idx 0 -> node 4)
      .filter (.and (.const true) (.gt (.col 1) (.lit (.num 50)))) 0
    , -- 4: shared base scan of orders
      .scan "orders"
    , -- 5: base scan of customers
      .scan "customers" ]
  , [0, 2] ⟩

private def standardSnapOpt : Optimizer :=
  Optimizer.standard snapStats (sizing := specializedSizing)

#guard Id.run do
  let req : OptimizationRequest :=
    { plan := multiRootPlan
      sources := multiRootSources
      strategy := .hep 3 }
  let some res := standardSnapOpt.optimize req | return false
  return res.plan.valid &&
    res.plan.roots.length == 2 &&
    res.execute multiRootDB == multiRootPlan.eval multiRootDB

end SummonDB.Tests.LogicalPlanner
