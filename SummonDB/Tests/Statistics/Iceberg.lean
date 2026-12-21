import SummonDB.Optimizer.Iceberg
import SummonDB.Optimizer.Execution.Run
import SummonDB.Metadata.Cardinality.Deductions
import SummonDB.Metadata.Cardinality.ReverseTransfer
import SummonDB.Metadata.Cardinality.MatchDeductions
import SummonDB.Optimizer.Evidence
import SummonDB.Optimizer.Result.Conditional

namespace SummonDB.Tests.Statistics.Iceberg

open SummonDB
open SummonDB.DAG
open SummonDB.Statistics
open SummonDB.Cost
open SummonDB.Storage
open SummonDB.Adapters.Iceberg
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
    ∀ r ∈ oEncoded.optimize req,
      Refines (fun db => db.Conforms req.sources) .bag r.plan req.plan := by
  intro r _
  exact r.sound

theorem iceberg_execute_sound (hdb : liveDB.Conforms req.sources) :
    ∀ r ∈ oEncoded.optimize req,
      List.Forall₂ BagEq (r.execute liveDB segBackend) (query.eval liveDB) := by
  intro r _
  exact r.execute_correct hdb segBackend

#guard
  match oEncoded.optimize req with
  | none => false
  | some r =>
    let got := r.execute liveDB segBackend
    got.length == 2 &&
    got[0]! == [ [1, Cell.text "us-east-very-long-region-name"]
               , [2, Cell.text "us-east-very-long-region-name"] ] &&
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

/-! ## 7. Sparse Iceberg Scan Evidence, Delete Resolution & Contradiction Rejection -/

private def customerBinding : SnapshotBinding :=
  { tableUuid := "uuid-customer", snapshotId := 101, schemaId := 1,
    deleteFiles := 0, equalityDeletes := 0, positionDeletes := 0 }

private def sparseCustomerEv : BaseScanEvidence :=
  { source := "customer"
    binding := customerBinding
    bound := CardBound.exact 150000
    exactCount := some 150000 }

private def sparseBundle : EvidenceBundle :=
  { base := [sparseCustomerEv] }

private def baseStats2 : Stats :=
  { rows := fun n => if n = "customer" then 10 else if n = "orders" then 42 else 999 }

#guard sparseBundle.toTableBounds "customer" == CardBound.exact 150000
#guard sparseBundle.toTableBounds "orders" == CardBound.unknown
#guard (sparseBundle.toStatsOverride baseStats2).rows "customer" == 150000
#guard (sparseBundle.toStatsOverride baseStats2).rows "orders" == 42

-- Exact zero (`exactCount = some 0`) vs absent (`none`) under `emptyScanExpansion`.
private def emptyEv : EvidenceBundle :=
  { base := [{ source := "orders"
               binding := { tableUuid := "uuid-orders", snapshotId := 202 }
               bound := CardBound.exact 0
               exactCount := some 0 }] }

private def scanOrdersPlan : MultiRoot := .single [.scan "orders"]

#guard (emptyScanExpansion emptyEv schemas).rebuild none scanOrdersPlan ==
  .single [.values [.number, .number, .number, .scalar .text, .number] []]
#guard (emptyScanExpansion EvidenceBundle.empty schemas).rebuild none scanOrdersPlan ==
  scanOrdersPlan

-- Delete resolution semantics: exact only with no equality deletes & resolved positions.
#guard resolveVisibleBound 1000 (some 0) false == CardBound.exact 1000
#guard resolveVisibleBound 1000 (some 37) false == CardBound.exact 963
#guard resolveVisibleBound 1000 (some 37) true == CardBound.atMost 1000
#guard resolveVisibleBound 1000 none false == CardBound.atMost 1000
#guard resolveVisibleBound 1000 none true == CardBound.atMost 1000
#guard (resolveVisibleBound 1000 (some 37) true).exact? == none
#guard (resolveVisibleBound 1000 none false).exact? == none

-- Filtered scan bound from all-pass live, resolved mixed matches, and unresolved mixed upper.
#guard resolveFilteredBound 0 60 40 == CardBound.between 60 100

-- Contradictory certified bounds are rejected (`none`) and never certify emptiness.
#guard CardBound.meetChecked (CardBound.atLeast 10) (CardBound.atMost 5) == none
example (t : Table) :
    ¬ ((CardBound.atLeast 10).holds t ∧ (CardBound.atMost 5).holds t) :=
  CardBound.not_holds_of_meetChecked_none (by decide) t

/-! ## 8. Guarded Rewrites & Snapshot Revalidation -/

private def lineitemBinding : SnapshotBinding :=
  { tableUuid := "uuid-lineitem", snapshotId := 777, schemaId := 3,
    deleteFiles := 1, equalityDeletes := 0, positionDeletes := 1 }

private def lineitemSchemas : Schemas := fun n =>
  if n = "lineitem" then some [.number]
  else schemas n

private def lineitemCountEv : EvidenceBundle :=
  { base := [{ source := "lineitem"
               binding := lineitemBinding
               bound := CardBound.exact 6001215
               exactCount := some 6001215 }] }

private def lineitemEmptyEv : EvidenceBundle :=
  { base := [{ source := "lineitem"
               binding := { lineitemBinding with snapshotId := 778 }
               bound := CardBound.exact 0
               exactCount := some 0 }] }

private def countLineitemPlan : MultiRoot :=
  .single [.aggregate globalCountSpec 0, .scan "lineitem"]

private def hasScanNode (m : MultiRoot) : Bool :=
  m.graph.any fun n => match n with | .scan _ => true | _ => false

private def specializedLineitemCount : MultiRoot :=
  specializeWithEvidence lineitemCountEv lineitemSchemas countLineitemPlan

private def specializedLineitemEmpty : MultiRoot :=
  specializeWithEvidence lineitemEmptyEv lineitemSchemas countLineitemPlan

#guard specializedLineitemCount == .single [.values [.number] [[.scalar (.num 6001215)]]]
#guard !hasScanNode specializedLineitemCount
#guard specializedLineitemEmpty == .single [.values [.number] [[.scalar (.num 0)]]]
#guard !hasScanNode specializedLineitemEmpty

-- Redundant OFFSET, FETCH, and at-most-one SORT elimination.
private def ev25 : EvidenceBundle :=
  { base := [{ source := "lineitem"
               binding := lineitemBinding
               bound := CardBound.atMost 25 }] }

private def ev1 : EvidenceBundle :=
  { base := [{ source := "lineitem"
               binding := lineitemBinding
               bound := CardBound.atMost 1 }] }

#guard ((sortLimitExpansion ev25 lineitemSchemas).rebuild none
    (.single [.sort [{ col := 0 }] 100 none 0, .scan "lineitem"])).compact ==
  .single [.values [.number] []]

#guard (sortLimitExpansion ev25 lineitemSchemas).rebuild none
    (.single [.sort [{ col := 0 }] 0 (some 100) 0, .scan "lineitem"]) ==
  .single [.sort [{ col := 0 }] 0 none 0, .scan "lineitem"]

#guard (sortLimitExpansion ev1 lineitemSchemas).rebuild none
    (.single [.sort [{ col := 0 }] 0 none 0, .scan "lineitem"]) ==
  .single [.scan "lineitem"]

-- Prepared-plan snapshot revalidation dispatch.
private def countLineitemReq : OptimizationRequest :=
  { plan := countLineitemPlan, sources := lineitemSchemas, strategy := .hep 1 }

private def baseOpt : Optimizer :=
  { stats := { rows := fun _ => 50 }
    prices := { work := 1, bytes := 1, materialization := 1 }
    registry := DAG.standardRegistry }

private def preparedLineitem? : Option (ConditionalPreparedPlan baseOpt countLineitemReq lineitemCountEv) :=
  baseOpt.prepareWithEvidence countLineitemReq lineitemCountEv

#guard
  match preparedLineitem? with
  | none => false
  | some cpp =>
    let dMatch := cpp.dispatch [lineitemBinding]
    let dSnap  := cpp.dispatch [{ lineitemBinding with snapshotId := 778 }]
    let dUuid  := cpp.dispatch [{ lineitemBinding with tableUuid := "uuid-other" }]
    let dDel   := cpp.dispatch [{ lineitemBinding with deleteFiles := 2 }]
    dMatch.usedSpecialized == true &&
    !hasScanNode dMatch.plan &&
    dMatch.plan == cpp.specialized.plan &&
    dSnap.usedSpecialized == false &&
    dSnap.plan == cpp.fallback.plan &&
    dUuid.usedSpecialized == false &&
    dUuid.plan == cpp.fallback.plan &&
    dDel.usedSpecialized == false &&
    dDel.plan == cpp.fallback.plan

theorem preparedLineitem_dispatch_sound (live : List SnapshotBinding) :
    ∀ cpp ∈ preparedLineitem?,
      Refines (fun db => db.Conforms lineitemSchemas ∧
          (lineitemCountEv.revalidates live = true → lineitemCountEv.holds db))
        .bag (cpp.dispatch live).plan countLineitemPlan := by
  intro cpp _
  exact cpp.dispatch_sound live

/-! ## 9. Premise-Removal Test: Disabling `useExactCounts` Gates `LeftJoinHistogram` -/

private def ljhSchemas : Schemas := fun n =>
  if n = "customer" then some [.number]
  else if n = "orders" then some [.number, .number]
  else none

private def ljhConstraints : TableConstraints :=
  { keys := fun n => if n = "customer" then [{ cols := [0], nullsNotDistinct := true }] else []
    nonNull := fun n => if n = "orders" then [0, 1] else [] }

private def ljhFks : Factorization.LeftJoinHistogram.ForeignKeys :=
  { specs := [{ childTable := "orders", childCol := 1, parentTable := "customer", parentCol := 0 }] }

private def ljhEvBase (useExact : Bool) : EvidenceBundle :=
  { base := [{ source := "customer"
               binding := customerBinding
               bound := CardBound.exact 150000
               exactCount := some 150000 }]
    constraints := ljhConstraints
    fks := ljhFks
    useExactCounts := useExact }

private def ljhQuery : MultiRoot :=
  .single
    [ .aggregate Factorization.LeftJoinHistogram.outerHistogramGrouping 0
    , .aggregate (Factorization.LeftJoinHistogram.innerCountGrouping 0 1) 0
    , .join (.left 2) (.eq (.col 0) (.col 2)) 0 1
    , .scan "customer"
    , .scan "orders" ]

private def ljhReq : OptimizationRequest :=
  { plan := ljhQuery, sources := ljhSchemas, strategy := .hep 1 }

private def ljhEvEnabled  : EvidenceBundle := ljhEvBase true
private def ljhEvDisabled : EvidenceBundle := ljhEvBase false

-- Enabling `useExactCounts` triggers `LeftJoinHistogram` specialization (rewrites away the left join).
#guard
  let specOn  := specializeWithEvidence ljhEvEnabled ljhSchemas ljhQuery
  let specOff := specializeWithEvidence ljhEvDisabled ljhSchemas ljhQuery
  let hasLeftJoin (m : MultiRoot) : Bool :=
    m.graph.any fun n => match n with | .join (.left _) _ _ _ => true | _ => false
  !hasLeftJoin specOn && hasLeftJoin specOff

-- Even with `useExactCounts := false`, `optimizeWithEvidence` succeeds and remains sound.
#guard (baseOpt.optimizeWithEvidence ljhReq ljhEvDisabled).isSome

theorem ljh_disabled_optimizeWithEvidence_sound :
    ∀ r ∈ baseOpt.optimizeWithEvidence ljhReq ljhEvDisabled,
      Refines (fun db => db.Conforms ljhSchemas ∧ ljhEvDisabled.holds db)
        .bag r.plan ljhQuery := by
  intro r _
  exact r.sound

-- Verify `matchAndRewrite` is strictly a no-op when `useExactCounts = false`.
example (g : Graph) (n : Node) :
    Factorization.LeftJoinHistogram.matchAndRewrite
      (ljhEvDisabled.toLeftJoinHistogramConfig ljhSchemas) g n = .keep n :=
  Factorization.LeftJoinHistogram.matchAndRewrite_disabled _ rfl g n

/-! ## 10. Certified NonNull COUNT, Uncorrelated EXISTS/NOT EXISTS, & Filter-Identity Elimination -/

private def countCol0Spec : Grouping :=
  { keys := []
    sets := none
    calls := [{ fn := .countExpr (.col 0), distinct := false, filter := .const true, order := [] }] }

private def countCol0Plan : MultiRoot :=
  .single [.aggregate countCol0Spec 0, .scan "lineitem"]

private def lineitemNonNullEv : EvidenceBundle :=
  { base := [{ source := "lineitem"
               binding := lineitemBinding
               bound := CardBound.exact 6001215
               exactCount := some 6001215 }]
    constraints := { nonNull := fun n => if n = "lineitem" then [0] else [] } }

-- Certified `NonNull` rewrites `COUNT(col 0) → COUNT(*)` and `specializeWithEvidence` folds it
-- all the way to a scan-free constant.
#guard (nonNullCountExpansion lineitemNonNullEv).rebuild none countCol0Plan ==
  countLineitemPlan
#guard specializeWithEvidence lineitemNonNullEv lineitemSchemas countCol0Plan ==
  .single [.values [.number] [[.scalar (.num 6001215)]]]
-- Without `NonNull` certification on col 0, `COUNT(col 0)` is preserved unchanged.
#guard (nonNullCountExpansion lineitemCountEv).rebuild none countCol0Plan ==
  countCol0Plan

-- Uncorrelated `EXISTS` (`.join .semi (.const true)`) and `NOT EXISTS` (`.join .anti (.const true)`).
private def semiExistsPlan : MultiRoot :=
  .single [.join .semi (.const true) 0 1, .scan "orders", .scan "tenants"]

private def antiNotExistsPlan : MultiRoot :=
  .single [.join .anti (.const true) 0 1, .scan "orders", .scan "tenants"]

private def tenantsBinding : SnapshotBinding :=
  { tableUuid := "uuid-tenants", snapshotId := 55 }

private def tenantsNonEmptyEv : EvidenceBundle :=
  { base := [{ source := "tenants", binding := tenantsBinding, bound := CardBound.atLeast 1 }] }

private def tenantsEmptyEv : EvidenceBundle :=
  { base := [{ source := "tenants", binding := tenantsBinding, bound := CardBound.exact 0 }] }

private def ordersCols : Schema := [.number, .number, .number, .scalar .text, .number]

#guard specializeWithEvidence tenantsNonEmptyEv schemas semiExistsPlan ==
  .single [.scan "orders"]
#guard specializeWithEvidence tenantsEmptyEv schemas semiExistsPlan ==
  .single [.values ordersCols []]
#guard specializeWithEvidence tenantsEmptyEv schemas antiNotExistsPlan ==
  .single [.scan "orders"]
#guard specializeWithEvidence tenantsNonEmptyEv schemas antiNotExistsPlan ==
  .single [.values ordersCols []]
#guard specializeWithEvidence EvidenceBundle.empty schemas semiExistsPlan ==
  semiExistsPlan
#guard specializeWithEvidence EvidenceBundle.empty schemas antiNotExistsPlan ==
  antiNotExistsPlan

-- Bounded reverse-transfer filter-identity elimination (`filterIdentityByBounds`).
private def filtPred1 : Pred := .gt (.col 0) (.lit (.num 0))
private def filtPred2 : Pred := .gt (.col 0) (.lit (.num 1))

private def singleFilterPlan : MultiRoot :=
  .single [.filter filtPred1 0, .scan "lineitem"]

private def nestedFilterPlan : MultiRoot :=
  .single [.project [.col 0] 0, .filter filtPred2 0, .filter filtPred1 0, .scan "lineitem"]

private def countOverFilterPlan : MultiRoot :=
  .single [.aggregate globalCountSpec 0, .filter filtPred1 0, .scan "lineitem"]

private def evSingleFilterId : EvidenceBundle :=
  { base := [{ source := "lineitem", binding := lineitemBinding, bound := CardBound.atMost 100 }]
    intermediate := [{ subplan := singleFilterPlan, bound := CardBound.atLeast 100 }] }

private def evNestedFilterId : EvidenceBundle :=
  { base := [{ source := "lineitem", binding := lineitemBinding, bound := CardBound.atMost 100 }]
    intermediate := [{ subplan := nestedFilterPlan, bound := CardBound.atLeast 100 }] }

private def evCountOverFilterId : EvidenceBundle :=
  { base := [{ source := "lineitem"
               binding := lineitemBinding
               bound := CardBound.exact 100
               exactCount := some 100 }]
    intermediate := [{ subplan := singleFilterPlan, bound := CardBound.atLeast 100 }] }

private def evContradictoryFilter : EvidenceBundle :=
  { base := [{ source := "lineitem", binding := lineitemBinding, bound := CardBound.atMost 100 }]
    intermediate := [{ subplan := singleFilterPlan, bound := CardBound.atLeast 200 }] }

#guard filterIdentityByBounds evSingleFilterId singleFilterPlan ==
  .single [.scan "lineitem"]
#guard filterIdentityByBounds evNestedFilterId nestedFilterPlan ==
  .single [.project [.col 0] 0, .scan "lineitem"]
#guard specializeWithEvidence evCountOverFilterId lineitemSchemas countOverFilterPlan ==
  .single [.values [.number] [[.scalar (.num 100)]]]
-- Contradictory intermediate evidence safely leaves the plan untouched.
#guard filterIdentityByBounds evContradictoryFilter singleFilterPlan ==
  singleFilterPlan

/-! ## 11. Real Iceberg v3 TPC-H Q13 DAG Smoke Test (`LeftJoinHistogram` + Identity Projections) -/

private def q13Schemas : Schemas := fun n =>
  if n = "customer" then
    some [.number, .scalar .text, .scalar .text, .number,
          .scalar .text, .number, .scalar .text, .scalar .text]
  else if n = "orders" then
    some [.number, .number, .scalar .text, .number, .scalar .text,
          .scalar .text, .scalar .text, .number, .scalar .text]
  else none

private def q13Constraints : TableConstraints :=
  { keys := fun n => if n = "customer" then [{ cols := [0], nullsNotDistinct := true }] else []
    nonNull := fun n => if n = "orders" then [0, 1] else [] }

private def q13Fks : Factorization.LeftJoinHistogram.ForeignKeys :=
  { specs := [{ childTable := "orders", childCol := 1, parentTable := "customer", parentCol := 0 }] }

private def q13Ev (useExact : Bool) : EvidenceBundle :=
  { base := [{ source := "customer"
               binding := customerBinding
               bound := CardBound.exact 150000
               exactCount := some 150000 }]
    constraints := q13Constraints
    fks := q13Fks
    useExactCounts := useExact }

/-- Exact Iceberg v3 TPC-H Q13 DAG shape including `CREATE VIEW` identity projections
`#0..#8` (over `FILTER(orders)`) and `#0 #1` (over inner `HASH_GROUP_BY`), plus
`PROJECTION(c_count)` and `PROJECTION(c_custkey, o_orderkey)`. -/
private def q13IcebergPlan : MultiRoot :=
  .single
    [ .aggregate { keys := [.col 0], calls := [{ fn := .count }] } 0
    , .project [.col 1] 0
    , .project [.col 0, .col 1] 0
    , .aggregate { keys := [.col 0], calls := [{ fn := .countExpr (.col 1) }] } 0
    , .project [.col 0, .col 8] 0
    , .join (.left 9) (.eq (.col 0) (.col 9)) 0 1
    , .scan "customer"
    , .project ((List.range 9).map .col) 0
    , .filter (.neg (.eq (.col 8) (.lit (.text "%special%requests%")))) 0
    , .scan "orders" ]

#guard
  let specOn  := specializeWithEvidence (q13Ev true) q13Schemas q13IcebergPlan
  let specOff := specializeWithEvidence (q13Ev false) q13Schemas q13IcebergPlan
  let hasLeftJoin (m : MultiRoot) : Bool :=
    m.graph.any fun n => match n with | .join (.left _) _ _ _ => true | _ => false
  let hasCustomerScan (m : MultiRoot) : Bool :=
    m.graph.any fun n => match n with | .scan "customer" => true | _ => false
  !hasLeftJoin specOn && !hasCustomerScan specOn && hasLeftJoin specOff

/-- Exact Iceberg v3 Q13 DAG shape with TWO stacked `.project`s above `HASH_JOIN (LEFT)`
and a column-pruning `PROJECTION (#0 #1)` between `HASH_JOIN (LEFT)` and `FILTER(orders)`,
plus outer `ORDER_BY (#1 DESC, #0 DESC)`. -/
private def q13StackedProjPlan : MultiRoot :=
  .single
    [ .sort [{ col := 1, descending := true }, { col := 0, descending := true }] 0 none 0
    , .aggregate { keys := [.col 0], calls := [{ fn := .count }] } 0
    , .project [.col 1] 0
    , .aggregate { keys := [.col 0], calls := [{ fn := .countExpr (.col 1) }] } 0
    , .project [.col 0, .col 1] 0
    , .project [.col 0, .col 8] 0
    , .join (.left 2) (.eq (.col 0) (.col 9)) 0 1
    , .scan "customer"
    , .project [.col 0, .col 1] 0
    , .filter (.neg (.eq (.col 8) (.lit (.text "%special%requests%")))) 0
    , .scan "orders" ]

/-- Variant where both sides have non-identity column-pruning / reordering projections:
left `PROJECTION (#0)` over `customer` (width 1) and right `PROJECTION (#1, #0)` over
`FILTER(orders)` (swapping `o_custkey` to col 0 and `o_orderkey` to col 1). -/
private def q13ReorderedProjPlan : MultiRoot :=
  .single
    [ .sort [{ col := 1, descending := true }, { col := 0, descending := true }] 0 none 0
    , .aggregate { keys := [.col 0], calls := [{ fn := .count }] } 0
    , .project [.col 0] 0
    , .project [.col 1] 0
    , .aggregate { keys := [.col 0], calls := [{ fn := .countExpr (.col 1) }] } 0
    , .project [.col 0, .col 1] 0
    , .project [.col 0, .col 2] 0
    , .join (.left 2) (.eq (.col 0) (.col 1)) 0 2
    , .project [.col 0] 0
    , .scan "customer"
    , .project [.col 1, .col 0] 0
    , .filter (.neg (.eq (.col 8) (.lit (.text "%special%requests%")))) 0
    , .scan "orders" ]

-- Direct `factorLeftJoinHistogram` (without `projectionCompose`) fires on both stacked-projection plans.
#guard
  let cfg := (q13Ev true).toLeftJoinHistogramConfig q13Schemas
  let out1 := (Factorization.LeftJoinHistogram.factorLeftJoinHistogram cfg q13StackedProjPlan).compact
  let out2 := (Factorization.LeftJoinHistogram.factorLeftJoinHistogram cfg q13ReorderedProjPlan).compact
  let hasLeftJoin (m : MultiRoot) : Bool :=
    m.graph.any fun n => match n with | .join (.left _) _ _ _ => true | _ => false
  let hasCustomerScan (m : MultiRoot) : Bool :=
    m.graph.any fun n => match n with | .scan "customer" => true | _ => false
  !hasLeftJoin out1 && !hasCustomerScan out1 &&
  !hasLeftJoin out2 && !hasCustomerScan out2

/-! ## 12. Real Iceberg v3 TPC-H Q11 DAG Smoke Test (`agg.global-from-grouped` + Stacked Projections) -/

private def castNum (e : Expr) : Expr := .call (.cast .number) e (.lit .null)

/-- Q11 Iceberg v3 DAG (grouped branch first in topological order):
`HASH_JOIN` with two stacked `.project`s on each branch over shared `tableSpool(join)`. -/
private def q11StackedPlanA : MultiRoot :=
  .single
    [ .join .inner (.gt (.col 1) (.col 2)) 4 0
    -- right branch (indices 1..4): PROJECTION(#0 * 0.0001) -> UNGROUPED_AGG -> PROJ -> PROJ -> cte
    , .project [.mul (.col 0) (.lit (.num (1 / 10000)))] 0
    , .aggregate { keys := [], calls := [{ fn := .sum (.col 0) }] } 0
    , .project [.mul (castNum (.col 1)) (castNum (.col 0))] 0
    , .project [.col 2, .col 3] 3
    -- left branch (indices 5..7): HASH_GROUP_BY -> PROJ -> PROJ -> cte
    , .aggregate { keys := [.col 0], calls := [{ fn := .sum (.col 1) }] } 0
    , .project [.col 0, .mul (castNum (.col 2)) (castNum (.col 1))] 0
    , .project [.col 0, .col 2, .col 3] 0
    -- shared CTE spool (index 8..10)
    , .tableSpool 0
    , .join .inner (.eq (.col 1) (.col 4)) 0 1
    , .scan "partsupp"
    , .scan "supplier" ]

/-- Q11 Iceberg v3 DAG (global branch first in topological order, AND commuted multiplication
`CAST(#0) * CAST(#1)` vs `CAST(#2) * CAST(#1)`). -/
private def q11StackedPlanB : MultiRoot :=
  .single
    [ .join .inner (.gt (.col 1) (.col 2)) 0 3
    -- left branch (indices 1..3): HASH_GROUP_BY -> PROJ -> PROJ -> cte
    , .aggregate { keys := [.col 0], calls := [{ fn := .sum (.col 1) }] } 0
    , .project [.col 0, .mul (castNum (.col 2)) (castNum (.col 1))] 0
    , .project [.col 0, .col 2, .col 3] 4
    -- right branch (indices 4..7): PROJECTION(#0 * 0.0001) -> UNGROUPED_AGG -> PROJ -> PROJ -> cte
    , .project [.mul (.col 0) (.lit (.num (1 / 10000)))] 0
    , .aggregate { keys := [], calls := [{ fn := .sum (.col 0) }] } 0
    , .project [.mul (castNum (.col 0)) (castNum (.col 1))] 0
    , .project [.col 2, .col 3] 0
    -- shared CTE spool (index 8..11)
    , .tableSpool 0
    , .join .inner (.eq (.col 1) (.col 4)) 0 1
    , .scan "partsupp"
    , .scan "supplier" ]

#guard
  let pass := globalFromGroupedRule.toPass "agg.global-from-grouped"
  let outA := (pass.run q11StackedPlanA).compact
  let outB := (pass.run q11StackedPlanB).compact
  let rollsUpFromGrouped (m : MultiRoot) : Bool :=
    m.graph.zipIdx.any fun (n, idx) =>
      match n with
      | .aggregate glob j =>
        glob.keys.isEmpty &&
        match m.graph[idx + 1 + j]? with
        | some (.aggregate grp _) => !grp.keys.isEmpty
        | _ => false
      | _ => false
  rollsUpFromGrouped outA && rollsUpFromGrouped outB

-- Verify `agg.global-from-grouped` runs in `.normalize` (before `materialize.share`),
-- `.explore` (after `.normalize`'s `materialize.share`), and `.cleanup`.
#guard
  let sched := DAG.standardRegistry.schedule []
  let ids := sched.map (·.id)
  let firstIdx (s : String) : Option Nat := ids.findIdx? (· == s)
  let countOf (s : String) : Nat := (ids.filter (· == s)).length
  match firstIdx "agg.global-from-grouped", firstIdx "materialize.share" with
  | some gIdx, some sIdx => gIdx < sIdx && countOf "agg.global-from-grouped" == 3
  | _, _ => false

end SummonDB.Tests.Statistics.Iceberg
