import SummonDB.Optimizer.Iceberg

namespace SummonDB.Tests.Statistics.Iceberg

open SummonDB
open SummonDB.DAG
open SummonDB.Statistics
open SummonDB.Cost
open SummonDB.Storage
open SummonDB.Optimizer.Iceberg

/-!
# End-to-End Iceberg Statistics & Storage Optimizer Test Suite

Exercises a realistic Iceberg-style multi-manifest scenario:
- `orders`: 3 Parquet data-file fragments (`p0`, `p1`, `p2`) partitioned by `event_day`
  with certified `ColZoneMap`s, nulls, duplicates, dictionary/zstd encoded column widths
  much smaller than decoded string widths, and a previous snapshot sharing 2 unchanged files.
- `tenants`: lookup table with overlapping and disjoint key ranges.
- End-to-end flow: `Storage.Segment` → `FormatTableMeta` → `IcebergCatalog` →
  `StatsProvider` → `Cost.Subdivision` → `Optimizer.optimize` → `OptimizationResult.sound`
  & exact multi-root evaluation.
-/

private def ordersRowsP0 : Table :=
  [ [1, 10, 20260101, .text "paid_very_long_status_label_01", 100]
  , [2, 10, 20260101, .text "paid_very_long_status_label_01", 200]
  , [3, 20, 20260102, .text "shipped_very_long_status_label", .null] ]

private def ordersRowsP1 : Table :=
  [ [4, 10, 20260201, .text "paid_very_long_status_label_01", 300]
  , [5, 30, 20260202, .text "open_very_long_status_label_02", 400]
  , [6, 30, 20260202, .text "open_very_long_status_label_02", 500] ]

private def ordersRowsP2 : Table :=
  [ [7, 20, 20260301, .text "paid_very_long_status_label_01", 600]
  , [8, 40, 20260302, .text "open_very_long_status_label_02", 700]
  , [9, 40, 20260303, .text "closed_very_long_status_label_", 800] ]

private def mkZone (col : Nat) (rows : Table) : Nat × ColZoneMap :=
  (col, (ColZoneMap.ofRows col rows).getD { bounds := none, hasNull := true })

private def segP0 : Segment :=
  { rows := ordersRowsP0
    zones := [mkZone 1 ordersRowsP0, mkZone 2 ordersRowsP0]
    byteSize := 1200 }

private def segP1 : Segment :=
  { rows := ordersRowsP1
    zones := [mkZone 1 ordersRowsP1, mkZone 2 ordersRowsP1]
    byteSize := 1200 }

private def segP2 : Segment :=
  { rows := ordersRowsP2
    zones := [mkZone 1 ordersRowsP2, mkZone 2 ordersRowsP2]
    byteSize := 1200 }

private def tenantsRows : Table :=
  [ [10, .text "us-east-very-long-region-name"]
  , [20, .text "eu-west-very-long-region-name"] ]

private def segTenants : Segment :=
  { rows := tenantsRows
    zones := [mkZone 0 tenantsRows]
    byteSize := 600 }

private def ordersColMeta : List FormatColumnMeta :=
  [ { col := 0, decodedAvgBytes := 8,  encodedAvgBytes := some 4, encoding := .bitpacked }
  , { col := 1, decodedAvgBytes := 8,  encodedAvgBytes := some 2, encoding := .dictionary }
  , { col := 2, decodedAvgBytes := 8,  encodedAvgBytes := some 2, encoding := .rle }
  , { col := 3, decodedAvgBytes := 34, encodedAvgBytes := some 4, encoding := .dictionary }
  , { col := 4, decodedAvgBytes := 8,  encodedAvgBytes := some 4, encoding := .zstd } ]

private def tenantsColMeta : List FormatColumnMeta :=
  [ { col := 0, decodedAvgBytes := 8,  encodedAvgBytes := some 2, encoding := .dictionary }
  , { col := 1, decodedAvgBytes := 33, encodedAvgBytes := some 4, encoding := .dictionary } ]

private def ordersMeta : FormatTableMeta :=
  { name := "orders"
    epoch := 2
    fragments :=
      [ FormatFragmentMeta.ofSegment "p0" segP0 (some "2026-01") 1 (some "parquet") (some 4)
          (some [12, 6, 6, 12, 12]) (some "w1")
      , FormatFragmentMeta.ofSegment "p1" segP1 (some "2026-02") 1 (some "parquet") (some 4)
          (some [12, 6, 6, 12, 12]) (some "w2")
      , FormatFragmentMeta.ofSegment "p2" segP2 (some "2026-03") 2 (some "parquet") (some 4)
          (some [12, 6, 6, 12, 12]) (some "w1") ]
    columnMeta := ordersColMeta
    previousManifest := [("p0", 1), ("p1", 1), ("p_old", 0)]
    width? := some 5 }

private def tenantsMeta : FormatTableMeta :=
  { name := "tenants"
    epoch := 2
    fragments :=
      [ FormatFragmentMeta.ofSegment "t0" segTenants (some "all") 2 (some "parquet") (some 4)
          (some [4, 8]) (some "w1") ]
    columnMeta := tenantsColMeta
    previousManifest := [("t0", 2)]
    width? := some 2 }

private def disjointTenantsMeta : FormatTableMeta :=
  let rows : Table := [[900, .text "ap-south"], [901, .text "ap-east"]]
  let seg : Segment := { rows := rows, zones := [mkZone 0 rows], byteSize := 400 }
  { name := "disjoint_tenants"
    epoch := 2
    fragments := [FormatFragmentMeta.ofSegment "dt0" seg (some "all") 2]
    width? := some 2 }

private def catEncoded : IcebergCatalog :=
  { tables := [⟨ordersMeta⟩, ⟨tenantsMeta⟩], useEncodedWidths := true }

private def catDecoded : IcebergCatalog :=
  { tables := [⟨ordersMeta⟩, ⟨tenantsMeta⟩], useEncodedWidths := false }

private def spEnc := catEncoded.toStatsProvider
private def spDec := catDecoded.toStatsProvider

/-! ## 1. StatsProvider, Encoded vs Decoded Widths, and Hierarchical Fragment Profiles -/

#guard spEnc.rows "orders" == 9
#guard spEnc.rows "tenants" == 2
#guard (spEnc.fragments "orders").length == 3
#guard spEnc.columnBytes "orders" 3 == some 4
#guard spDec.columnBytes "orders" 3 == some 34
#guard (spEnc.columnBytes "orders" 3).getD 0 < (spDec.columnBytes "orders" 3).getD 0

/-! ## 2. Iceberg Column Transforms (#21) & Range Overlap (#18) -/

private def trBucket := ordersMeta.transformDist 0 (.hash 4)
private def trTrunc  := ordersMeta.transformDist 2 (.trunc 100)
#guard trBucket.dist.consistent
#guard trBucket.dist.ndv ≤ 4
#guard trTrunc.dist.consistent
#guard trTrunc.dist.ndv ≤ 3

private def ovOverlap  := ordersMeta.rangeOverlapWith tenantsMeta 1 0
private def ovDisjoint := ordersMeta.rangeOverlapWith disjointTenantsMeta 1 0
#guard !ovOverlap.disjoint
#guard ovDisjoint.disjoint

/-! ## 3. Physical Clustering (#26), Zone-Map Access (#28/#29), & Snapshot Stability (#34) -/

#guard ordersMeta.clusteringQualityBp 2 == 10000
private def pJan : Pred := .eq (.col 2) (.lit (.num 20260101))
private def accJan := ordersMeta.accessEstimate pJan
#guard accJan.totalFragments == 3
#guard accJan.fragmentsInterval.estimate == 1
#guard accJan.prunedFragments == 2
#guard accJan.prunedBytes == 2400

-- Active snapshot epoch alignment: `spEnc.access` succeeds across fragments written in epoch 1 & 2!
#guard (spEnc.access "orders" pJan).isSome
#guard
  match spEnc.access "orders" pJan with
  | none => false
  | some reads =>
    let rc := readCost reads
    reads.length == 3 && rc.fragments == 1 && rc.readBytes == some 48

-- `PlanStats.{sample, uncertainty, observed}` wired through `StatsProvider.planStep`.
private def scanStepStats : PlanStats :=
  spEnc.planStep (spEnc.toStats (some "orders")) (fun _ => {}) (.scan "orders") 9
#guard scanStepStats.observed.fragments == 3
#guard scanStepStats.observed.readBytes == some 144

private def filterStepStats : PlanStats :=
  spEnc.planStep (spEnc.toStats (some "orders")) (fun _ => scanStepStats) (.filter pJan 0) 9
#guard filterStepStats.rows == 2
#guard filterStepStats.observed.fragments == 1
#guard filterStepStats.observed.readBytes == some 48

private def stab := ordersMeta.stability
#guard stab.unchangedCount == 2
#guard stab.unchangedRatio == some (2 / 3)
#guard stab.churnRatio == some (1 / 3)

/-! ## 4. Cost.Subdivision Integration (#46–#50) -/

private def subs := catEncoded.subdivisionsFor "orders" pJan
#guard subs.length == 3
#guard (subs.filter (·.pruned)).length == 2
#guard (subs.filter (!·.pruned)).length == 1

/-! ## 5. End-to-End Optimizer.optimize & Multi-Root Execution -/

private def schemas : Schemas := fun n =>
  if n = "orders" then some [.number, .number, .number, .scalar .text, .number]
  else if n = "tenants" then some [.number, .scalar .text]
  else none

private def liveDB : DB := fun n =>
  if n = "orders" then ordersMeta.allRows
  else if n = "tenants" then tenantsMeta.allRows
  else []

/-- Multi-root query:
  root 0: SELECT o.order_id, t.region FROM orders o JOIN tenants t ON o.tenant_id = t.tenant_id
          WHERE o.event_day = 20260101
  root 1: SELECT o.order_id FROM orders o WHERE o.event_day = 20260101 -/
private def query : MultiRoot :=
  { graph :=
      [ .project [.col 0] 2                                         -- 0 (root 1) -> filter at 3 (offset 2)
      , .project [.col 0, .col 6] 0                                 -- 1 (root 0) -> join at 2 (offset 0)
      , .join .inner (.eq (.col 1) (.col 5)) 0 1                    -- 2 -> filter at 3 (offset 0), tenants at 4 (offset 1)
      , .filter (.eq (.col 2) (.lit (.num 20260101))) 1             -- 3 -> orders at 5 (offset 1)
      , .scan "tenants"                                             -- 4
      , .scan "orders" ]                                            -- 5
    roots := [1, 0] }

private def oEncoded : Optimizer :=
  catEncoded.toOptimizer (defaultSource := some "orders")
    (prices := { work := 1, bytes := 4, materialization := 2 })
    (registry := icebergRegistry)

private def oDecoded : Optimizer :=
  catDecoded.toOptimizer (defaultSource := some "orders")
    (prices := { work := 1, bytes := 4, materialization := 2 })
    (registry := icebergRegistry)

private def req : OptimizationRequest :=
  { plan := query, sources := schemas, strategy := .hep 2 }

-- Encoded/compressed widths produce a strictly cheaper objective than wide decoded widths!
#guard (oEncoded.objective query) < (oDecoded.objective query)

-- Certified `Execution.segments` backend backed by `[segP0, segP1, segP2]`.
private theorem segP0_valid : segP0.Valid := by
  intro zm hzm
  simp only [segP0, List.mem_cons, List.not_mem_nil, or_false] at hzm
  rcases hzm with rfl | rfl <;> exact (ColZoneMap.check_iff_valid _ _ _).mp (by decide)

private theorem segP1_valid : segP1.Valid := by
  intro zm hzm
  simp only [segP1, List.mem_cons, List.not_mem_nil, or_false] at hzm
  rcases hzm with rfl | rfl <;> exact (ColZoneMap.check_iff_valid _ _ _).mp (by decide)

private theorem segP2_valid : segP2.Valid := by
  intro zm hzm
  simp only [segP2, List.mem_cons, List.not_mem_nil, or_false] at hzm
  rcases hzm with rfl | rfl <;> exact (ColZoneMap.check_iff_valid _ _ _).mp (by decide)

private def ordersSegs : { ss : List Segment //
    concatSegments ss = ordersMeta.allRows ∧ ∀ s ∈ ss, s.Valid } :=
  ⟨[segP0, segP1, segP2], by
    constructor
    · rfl
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact segP0_valid
      · exact segP1_valid
      · exact segP2_valid⟩

private def segBackend : Execution :=
  { segments := fun t => if h : t = ordersMeta.allRows then
      some ⟨ordersSegs.val, ordersSegs.property.1.trans h.symm, ordersSegs.property.2⟩
    else none }

-- Full certified optimization run through `Optimizer.optimize` with `icebergRegistry`.
#guard (oEncoded.optimize req).isSome

-- Proof of semantic soundness and exact multi-root evaluation for the selected plan.
theorem iceberg_optimize_sound :
    ∀ r ∈ oEncoded.optimize req, r.plan.eval liveDB = query.eval liveDB := by
  intro r _
  exact r.sound liveDB

theorem iceberg_execute_sound :
    ∀ r ∈ oEncoded.optimize req, r.execute liveDB segBackend = query.eval liveDB := by
  intro r _
  exact r.execute_correct liveDB segBackend

#guard
  match oEncoded.optimize req with
  | none => false
  | some r =>
    let got := r.execute liveDB segBackend
    got.length == 2 &&
    got[0]! == [ [1, .text "us-east-very-long-region-name"]
               , [2, .text "us-east-very-long-region-name"] ] &&
    got[1]! == [[1], [2]] &&
    r.cost ≤ oEncoded.objective query

/-! ## 6. Plan-Choice & `icebergRegistry` Rewrite Integration -/

-- (a) Iceberg fragment-pruned cardinality (2 rows vs unprofiled 100 rows) allows hash-join
--     planning under a tight `maxBuildRows := some 4` budget.
private def reqTightBuild : OptimizationRequest :=
  { plan := query, sources := schemas, strategy := .hep 2, maxBuildRows := some 4 }

private def oUnprofiled : Optimizer :=
  { stats := { rows := fun n => if n = "orders" then 100 else if n = "tenants" then 2 else 0 }
    prices := { work := 1, bytes := 4, materialization := 2 }
    registry := icebergRegistry }

#guard
  let statsIceberg := oEncoded.stats.refine.get!
    (fun _ => scanStepStats) (.filter pJan 0) 9
  let statsUnprof := oUnprofiled.stats.kept pJan 100
  statsIceberg.rows == 2 && statsIceberg.rows < statsUnprof

#guard
  match oEncoded.optimize reqTightBuild with
  | none => false
  | some r =>
    r.execute liveDB segBackend == query.eval liveDB &&
    r.cost ≤ oEncoded.objective query

-- (b) `icebergRegistry` extends `DAG.standardRegistry` with distribution-aware & versioned rules.
#guard icebergRegistry.rules.length > DAG.standardRegistry.rules.length
#guard icebergRegistry.rules.any (·.id == "storage.version-aware-cse")
#guard icebergRegistry.rules.any (·.id == "storage.visibility-pushdown")

-- Run `icebergRegistry` on a query with a redundant `exchange` over a hash-partitioned scan.
private def distQuery : MultiRoot :=
  { graph :=
      [ .exchange (.hash [0]) 0
      , .exchange (.hash [0]) 0
      , .scan "tenants" ]
    roots := [0] }

private def distReq : OptimizationRequest :=
  { plan := distQuery, sources := schemas, strategy := .hep 2 }

#guard
  match oEncoded.optimize distReq with
  | none => false
  | some r =>
    r.execute liveDB segBackend == distQuery.eval liveDB &&
    r.cost ≤ oEncoded.objective distQuery

end SummonDB.Tests.Statistics.Iceberg
