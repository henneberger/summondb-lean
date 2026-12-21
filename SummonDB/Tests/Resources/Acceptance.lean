import SummonDB.Cost.Pricing
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Resources

open SummonDB
open SummonDB.DAG
open SummonDB.Cost

/-! ### Shared fixtures for resource and cost acceptance testing -/

def predSel10 : Pred := .gt (.col 0) (.lit 90)
def predSel1 : Pred := .gt (.col 0) (.lit 99)
def predExpensive : Pred := .gt (.add (.mul (.col 0) (.col 0)) (.abs (.col 0))) (.lit 10)
def predOther : Pred := .eq (.col 0) (.lit 7)

def testStats : Stats where
  rows := fun
    | "items" => 100
    | "big" => 10000
    | "left" => 200
    | "right" => 50
    | _ => 100
  selectivity := fun p =>
    if p == predSel1 then 100        -- 1%
    else if p == predSel10 then 1000 -- 10%
    else if p == predExpensive then 5000 -- 50%
    else if p == predOther then 1000 -- 10%
    else 5000

def defaultSizing : RowSizing := {}
def defaultOverhead : SharingOverhead := {}
def defaultWeights : Weights := {}

/-! ### 1. Exact legacy compatibility with `DAG.cost`, `DAG.score`, and `Statistics.Cardinality` -/

def sharedScan : Graph := [.union true 0 0, .scan "items"]
def diamondQ : Graph := .union true 0 1 :: q
def measures : List Aggregate := [.count, .sum (.col 0), .avg (.col 0)]
def legacyStats : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }

#guard weightedScore .allNodes legacyStats {} {} { work := 1 } [] q == DAG.score legacyStats {} [] q
#guard weightedScore .allNodes legacyStats {} {} { work := 1 } [] pushed == DAG.score legacyStats {} [] pushed
#guard weightedScore .allNodes legacyStats {} {} { work := 1 } [] diamondQ == DAG.score legacyStats {} [] diamondQ
#guard weightedScore .allNodes legacyStats {} {} { work := 1 } [] sharedScan == DAG.score legacyStats {} [] sharedScan
#guard weightedScore .allNodes legacyStats {} {} { work := 1 } measures sharedScan == DAG.score legacyStats {} measures sharedScan
#guard DAG.score legacyStats {} [] q == 800
#guard DAG.score legacyStats {} [] pushed == 640
#guard DAG.score legacyStats {} measures sharedScan == 1301

theorem legacy_score_preserved (fs : List Aggregate) (g : Graph) :
    weightedScore .allNodes legacyStats {} {} { work := 1 } fs g = DAG.score legacyStats {} fs g :=
  weightedScore_work_only_eq_score legacyStats {} {} fs g

theorem cardinality_alignment (g : Graph) (i : Nat) :
    (DAG.read (tabulate (Node.resourceEstimate testStats {} {}) g) i).rows =
      DAG.read (tabulate (Node.cardinality testStats) g) i :=
  resourceEstimate_rows testStats {} {} g i

/-! ### 2. Serial vs. Shared DAG accounting: diamonds, stacked diamonds, and trees -/

-- Single diamond: both `.union` and `.filter` consume `.scan "big"`.
def sharedDiamond : Graph :=
  [.union true 0 1, .filter predExpensive 0, .scan "big"]

-- Stacked diamond: exponential tree unfolding (4 paths to scan) vs linear shared DAG (2 direct consumers).
def stackedDiamond : Graph :=
  [.union true 0 0, .union true 0 0, .scan "items"]

-- Tree plan: no node is shared.
def treePlan : Graph :=
  [.filter predSel10 0, .project [double] 0, .scan "items"]

#guard pathCounts sharedDiamond == [1, 1, 2]
#guard directCounts sharedDiamond == [1, 1, 2]
#guard pathCounts stackedDiamond == [1, 2, 4]
#guard directCounts stackedDiamond == [1, 2, 2]
#guard isTree treePlan == true
#guard isTree sharedDiamond == false
#guard isTree stackedDiamond == false

-- Bottom-up serial tree accounting equals top-down path-multiplicity accounting.
#guard serialTreeResources testStats {} {} sharedDiamond == serialResources testStats {} {} sharedDiamond
#guard serialTreeResources testStats {} {} stackedDiamond == serialResources testStats {} {} stackedDiamond
#guard serialTreeResources testStats {} {} treePlan == serialResources testStats {} {} treePlan

-- On a tree, shared accounting with non-zero overhead equals serial accounting identically.
#guard sharedResources testStats {} {} defaultOverhead treePlan == serialResources testStats {} {} treePlan

-- On a stacked diamond, pure build-once shared DAG is strictly cheaper than tree-unfolded serial.
#guard (sharedResources testStats {} {} .zero stackedDiamond).work <
       (serialResources testStats {} {} stackedDiamond).work
#guard (sharedResources testStats {} {} .zero stackedDiamond).bytes <
       (serialResources testStats {} {} stackedDiamond).bytes

-- Sharing an expensive producer beats duplicating it even WITH sharing materialization & read overhead.
def expensiveShared : Graph :=
  [.union true 0 0, .filter predExpensive 0, .scan "big"]
def expensiveDuplicated : Graph :=
  [.union true 0 2, .filter predExpensive 0, .scan "big", .filter predExpensive 0, .scan "big"]

#guard (sharedResources testStats {} {} defaultOverhead expensiveShared).work <
       (sharedResources testStats {} {} defaultOverhead expensiveDuplicated).work

-- Adversarial case: shared unselective diamond vs two selective copies!
-- Sharing a 10,000-row scan and materializing it costs more work, bytes, and peak memory
-- than two separate 1%-selective filtered scans when sharing materialization overhead is charged
-- (here modeled with an expensive post-scan projection vs selective pre-filter copies).
def sharedUnselective : Graph :=
  [.union true 0 1, .filter predSel1 1, .filter predSel1 0, .scan "big"]

def twoSelectiveCopies : Graph :=
  [.union true 0 1,
   .project [.col 0] 2,
   .project [.col 0] 2,
   .values [DataType.number] (List.replicate 100 [Cell.scalar (.num 1)]),
   .values [DataType.number] (List.replicate 100 [Cell.scalar (.num 1)])]

-- Materializing the 10,000-row shared scan incurs > 640 KB materialization and high peak memory,
-- whereas the two selective 100-row copies stay tiny in memory and bytes.
#guard (sharedResources testStats {} {} defaultOverhead twoSelectiveCopies).bytes <
       (sharedResources testStats {} {} defaultOverhead sharedUnselective).bytes
#guard (sharedResources testStats {} {} defaultOverhead twoSelectiveCopies).peakMemory <
       (sharedResources testStats {} {} defaultOverhead sharedUnselective).peakMemory
#guard ResourceWeights.balanced.price (sharedResources testStats {} {} defaultOverhead twoSelectiveCopies) <
       ResourceWeights.balanced.price (sharedResources testStats {} {} defaultOverhead sharedUnselective)

/-! ### 3. Constrained memory grant forcing spill & `cost.memory-grant-feedback` -/

def blockingSort : Graph :=
  [.sort [{ col := 0 }] 0 none 0, .scan "big"]

def sortRes : ResourceVector :=
  sharedResources testStats {} {} defaultOverhead blockingSort

-- 10,000 rows * 64 bytes = 640,000 bytes peak memory; a 64 KB grant forces spill.
def tightGrant : MemoryGrant := { grantBytes := 65536 }
def spilledSort : ResourceVector := applyMemoryGrant tightGrant sortRes

#guard sortRes.peakMemory == 640000
#guard sortRes.spillBytes == 0
#guard spilledSort.peakMemory == 65536
#guard spilledSort.spillBytes == 640000 - 65536
#guard spilledSort.seqIO > sortRes.seqIO
#guard spilledSort.bytes > sortRes.bytes
#guard ResourceWeights.balanced.price spilledSort > ResourceWeights.balanced.price sortRes

-- Memory grant feedback adjusts the grant from observed peak memory and eliminates spill.
def memFb : MemoryGrantFeedback :=
  { minGrant := 65536, maxGrant := 1048576, headroomPct := 10, hBounds := by omega }
def adjustedGrantBytes : Nat := memFb.adjust sortRes.peakMemory
def adjustedGrant : MemoryGrant := { grantBytes := adjustedGrantBytes }
def postFeedbackSort : ResourceVector := applyMemoryGrant adjustedGrant sortRes

#guard adjustedGrantBytes == 704000
#guard postFeedbackSort.spillBytes == 0
#guard postFeedbackSort == sortRes

theorem memory_grant_feedback_eliminates_spill :
    (applyMemoryGrant adjustedGrant sortRes).spillBytes = 0 := by
  have hle : sortRes.peakMemory ≤ adjustedGrant.grantBytes :=
    memFb.adjust_prevents_spill sortRes.peakMemory (by decide)
  rw [applyMemoryGrant_no_spill adjustedGrant sortRes hle]
  rfl

/-! ### 4. Concurrent branches: parallel latency vs. concurrent peak memory -/

def twoBranchJoin : Graph :=
  [.join .inner (.eq (.col 0) (.col 1)) 0 2,
   .sort [{ col := 0 }] 0 none 0,
   .scan "left",
   .sort [{ col := 0 }] 0 none 0,
   .scan "right"]

def parRes : ResourceVector := parallelResources testStats {} {} twoBranchJoin
def serRes : ResourceVector := serialResources testStats {} {} twoBranchJoin

#guard parRes.work == serRes.work
#guard parRes.bytes == serRes.bytes
#guard parRes.latency < serRes.latency
#guard serRes.peakMemory < parRes.peakMemory

theorem twoBranch_parallel_laws :
    parRes.work = serRes.work ∧
    parRes.bytes = serRes.bytes ∧
    parRes.latency ≤ serRes.latency ∧
    serRes.peakMemory ≤ parRes.peakMemory :=
  ⟨parallel_work_eq_serial_work testStats {} {} twoBranchJoin,
   parallel_bytes_eq_serial_bytes testStats {} {} twoBranchJoin,
   parallel_latency_le_serial_latency testStats {} {} twoBranchJoin,
   serial_peakMemory_le_parallel_peakMemory testStats {} {} twoBranchJoin⟩

/-! ### 5. High startup with small fetch -/

def sortTop5 : Graph :=
  [.sort [{ col := 0 }] 0 (some 5) 0, .scan "big"]

def streamingFilter : Graph :=
  [.filter predSel1 0, .scan "big"]

def sortTop5Res : ResourceVector := sharedResources testStats {} {} defaultOverhead sortTop5
def streamRes : ResourceVector := sharedResources testStats {} {} defaultOverhead streamingFilter

def startupHeavyWeights : ResourceWeights where
  work := 1
  startup := 10
  latency := 5

#guard sortTop5Res.startup > 0
#guard streamRes.startup == 0
#guard startupHeavyWeights.price streamRes < startupHeavyWeights.price sortTop5Res

/-! ### 6. Zero-cost plans -/

def emptyGraph : Graph := []
def zeroValues : Graph := [.values [] []]

#guard planResources .allNodes testStats {} {} emptyGraph == ResourceVector.zero
#guard planResources .serial testStats {} {} emptyGraph == ResourceVector.zero
#guard planResources (.shared defaultOverhead) testStats {} {} emptyGraph == ResourceVector.zero
#guard planResources .parallel testStats {} {} emptyGraph == ResourceVector.zero
#guard planResources .allNodes testStats {} {} zeroValues == ResourceVector.zero
#guard weightedScore .allNodes testStats {} {} ResourceWeights.balanced [] emptyGraph == 0
#guard weightedScore (.shared defaultOverhead) testStats {} {} ResourceWeights.balanced [] zeroValues == 0

/-! ### 7. Ties, incomparable Pareto alternatives, constrained budgets, and extreme weights -/

def altLowWorkHighMem : ResourceVector :=
  { work := 100, bytes := 1000, peakMemory := 50000, latency := 120 }

def altHighWorkLowMem : ResourceVector :=
  { work := 400, bytes := 1000, peakMemory := 4096, latency := 400 }

def altDominated : ResourceVector :=
  { work := 500, bytes := 2000, peakMemory := 60000, latency := 500 }

def altTie : ResourceVector := altLowWorkHighMem

-- Pareto frontier retains incomparable plans and exact ties, while pruning strictly dominated plans.
def candidates : List (String × ResourceVector) :=
  [("lowWork", altLowWorkHighMem),
   ("highWork", altHighWorkLowMem),
   ("dominated", altDominated),
   ("tie", altTie)]

def frontierNames : List String :=
  (paretoFrontier Prod.snd candidates).map Prod.fst

#guard frontierNames == ["lowWork", "highWork", "tie"]

-- Extreme weights flip the winner between incomparable Pareto alternatives.
def zeroRW : ResourceWeights := { work := 0 }
def extremeWorkRW : ResourceWeights := { work := 1000000, peakMemory := 0 }
def extremeMemRW : ResourceWeights := { work := 0, peakMemory := 1000000 }

#guard zeroRW.price altLowWorkHighMem == 0
#guard zeroRW.price altDominated == 0
#guard extremeWorkRW.price altLowWorkHighMem < extremeWorkRW.price altHighWorkLowMem
#guard extremeMemRW.price altHighWorkLowMem < extremeMemRW.price altLowWorkHighMem

-- Constrained memory budget rejects the high-memory alternative and accepts the low-memory one.
def memBudget : ResourceBudget := { maxPeakMemory := some 8192 }
#guard constrainedScore memBudget extremeWorkRW altLowWorkHighMem == none
#guard constrainedScore memBudget extremeWorkRW altHighWorkLowMem == some 400000000

/-! ### 8. Locally cheaper implementation loses globally -/

-- Compare two joins against "right" (50 rows):
-- Plan A: bare scan of "left" (200 rows) joined directly with "right" (locally cheaper left branch).
-- Plan B: filter "left" with 10%-selective `predSel10` before joining with "right"
--         (locally more expensive left branch, but dramatically cheaper globally!).
def bareLeftBranch : Graph := [.scan "left"]
def filteredLeftBranch : Graph := [.filter predSel10 0, .scan "left"]

def localCheapGlobalExpensive : Graph :=
  [.join .inner (.const true) 0 1, .scan "left", .scan "right"]

def localExpensiveGlobalCheap : Graph :=
  [.join .inner (.const true) 0 2, .filter predSel10 0, .scan "left", .scan "right"]

-- Locally, the bare left branch is strictly cheaper than the filtered left branch.
#guard (sharedResources testStats {} {} defaultOverhead bareLeftBranch).work <
       (sharedResources testStats {} {} defaultOverhead filteredLeftBranch).work
#guard ResourceWeights.balanced.price (sharedResources testStats {} {} defaultOverhead bareLeftBranch) <
       ResourceWeights.balanced.price (sharedResources testStats {} {} defaultOverhead filteredLeftBranch)

-- Globally, the locally-more-expensive filtered plan wins decisively in work, bytes, and balanced price!
#guard (sharedResources testStats {} {} defaultOverhead localExpensiveGlobalCheap).work <
       (sharedResources testStats {} {} defaultOverhead localCheapGlobalExpensive).work
#guard ResourceWeights.balanced.price (sharedResources testStats {} {} defaultOverhead localExpensiveGlobalCheap) <
       ResourceWeights.balanced.price (sharedResources testStats {} {} defaultOverhead localCheapGlobalExpensive)

/-! ### 9. Parallelism feedback (`cost.dop-feedback`) -/

def dopFb : DOPFeedback :=
  { minDop := 1, maxDop := 8, startupPerWorker := 10,
    exchangeWorkPerWorker := 5, exchangeBytesPerWorker := 1024 }

def tinyQuery : ResourceVector := { work := 10, latency := 12, peakMemory := 1024 }
def heavyQuery : ResourceVector := { work := 5000, latency := 5000, peakMemory := 4096 }

-- Tiny query: parallel overhead exceeds latency gain -> stays serial (`dop = 1`).
#guard dopFb.choose tinyQuery none == 1
-- Heavy query: scales up to reduce latency (`dop = 8`).
#guard dopFb.choose heavyQuery none == 8
-- Heavy query under 6 KB memory cap: capped at `dop = 3` (4096 + 2 * 1024 = 6144 <= 6144).
#guard dopFb.choose heavyQuery (some 6144) == 3
#guard (dopFb.eval heavyQuery (dopFb.choose heavyQuery (some 6144))).peakMemory ≤ 6144

/-! ### 10. Lower-bound admissibility and calibration-conditional hardware timing -/

#guard rootPriceLowerBound testStats {} {} ResourceWeights.balanced sharedDiamond ≤
       ResourceWeights.balanced.price (sharedResources testStats {} {} defaultOverhead sharedDiamond)

def fastNVMe : HardwareCalibration :=
  { nsPerWork := 5, nsPerSeqIO := 20000, nsPerRandIO := 80000, nsPerByte := 1 }
def slowHDD : HardwareCalibration :=
  { nsPerWork := 5, nsPerSeqIO := 500000, nsPerRandIO := 5000000, nsPerByte := 2 }

#guard estimatedTimeNs fastNVMe ResourceVector.zero == 0
#guard estimatedTimeNs fastNVMe sortRes < estimatedTimeNs slowHDD sortRes

/-! ### 11. Multi-root demand, shared costly join, repeated roots, unreachable scans, and empty roots -/

-- Selective equi-join stats (1% join selectivity: 200 x 50 -> 100 output rows, 50,000 probe work).
def multiRootStats : Stats where
  rows := testStats.rows
  selectivity := fun p =>
    if p == .eq (.col 0) (.col 1) then 100
    else testStats.selectivity p

-- Two roots (offsets 0 and 1) sharing a costly inner join (offset 2) over "left" (200) and "right" (50).
def sharedJoinGraph : Graph :=
  [.filter predSel10 1,
   .project [.col 0] 0,
   .join .inner (.eq (.col 0) (.col 1)) 0 1,
   .scan "left",
   .scan "right"]

def twoRootsSharedJoin : MultiRoot := ⟨sharedJoinGraph, [0, 1]⟩
def repeatedRootJoin : MultiRoot := ⟨sharedJoinGraph, [0, 0]⟩
def emptyRootsJoin : MultiRoot := ⟨sharedJoinGraph, []⟩

-- Same graph with an unreachable scan of "big" (10,000 rows) appended at the end.
def deadScanGraph : Graph :=
  sharedJoinGraph ++ [.scan "big"]

def planWithDeadScan : MultiRoot := ⟨deadScanGraph, [0, 1]⟩

#guard multiRootDirectCounts twoRootsSharedJoin == [1, 1, 2, 1, 1]
#guard multiRootPathCounts twoRootsSharedJoin == [1, 1, 2, 2, 2]
#guard multiRootDirectCounts repeatedRootJoin == [2, 0, 1, 1, 1]
#guard multiRootPathCounts repeatedRootJoin == [2, 0, 2, 2, 2]
#guard multiRootDirectCounts emptyRootsJoin == [0, 0, 0, 0, 0]
#guard multiRootDirectCounts planWithDeadScan == [1, 1, 2, 1, 1, 0]

-- Separate producer + per-consumer decomposition holds identically.
#guard multiRootSharedResources multiRootStats {} {} defaultOverhead twoRootsSharedJoin ==
       (multiRootProducerResources multiRootStats {} {} defaultOverhead twoRootsSharedJoin).serial
         (multiRootConsumerResources multiRootStats {} {} defaultOverhead twoRootsSharedJoin)

-- Reuse vs recomputation on two roots sharing a costly selective join (even WITH sharing/paged overhead).
#guard (multiRootSharedResources multiRootStats {} {} defaultOverhead twoRootsSharedJoin).work <
       (multiRootSerialResources multiRootStats {} {} twoRootsSharedJoin).work
#guard ResourceWeights.balanced.price
         (multiRootSharedResources multiRootStats {} {} defaultOverhead twoRootsSharedJoin) <
       ResourceWeights.balanced.price
         (multiRootSerialResources multiRootStats {} {} twoRootsSharedJoin)
#guard (multiRootSharedResources multiRootStats {} {} SharingOverhead.paged twoRootsSharedJoin).seqIO >
       (multiRootSharedResources multiRootStats {} {} defaultOverhead twoRootsSharedJoin).seqIO

-- Adversarial control: when the shared join is unselective (50% under `testStats` -> 5,000 rows),
-- materialization + retained peak memory + 2 reader scans make balanced price higher than recomputation!
#guard (multiRootSharedResources testStats {} {} defaultOverhead twoRootsSharedJoin).work <
       (multiRootSerialResources testStats {} {} twoRootsSharedJoin).work
#guard ResourceWeights.balanced.price
         (multiRootSerialResources testStats {} {} twoRootsSharedJoin) <
       ResourceWeights.balanced.price
         (multiRootSharedResources testStats {} {} defaultOverhead twoRootsSharedJoin)

-- Repeated roots: producer built once + materialization + 2 consumer reads beats 2x recomputation.
#guard (multiRootSharedResources multiRootStats {} {} defaultOverhead repeatedRootJoin).work <
       (multiRootSerialResources multiRootStats {} {} repeatedRootJoin).work
#guard ResourceWeights.balanced.price
         (multiRootSharedResources multiRootStats {} {} defaultOverhead repeatedRootJoin) <
       ResourceWeights.balanced.price
         (multiRootSerialResources multiRootStats {} {} repeatedRootJoin)

-- Unreachable scan: dead scan pays 0 in multi-root shared accounting, strictly less than allNodes.
#guard multiRootSharedResources multiRootStats {} {} defaultOverhead planWithDeadScan ==
       multiRootSharedResources multiRootStats {} {} defaultOverhead twoRootsSharedJoin
#guard (multiRootSharedResources multiRootStats {} {} .zero planWithDeadScan).work <
       (dagAllResources multiRootStats {} {} deadScanGraph).work
#guard (multiRootSharedResources multiRootStats {} {} .zero planWithDeadScan).bytes <
       (dagAllResources multiRootStats {} {} deadScanGraph).bytes

-- Empty roots incur zero resources under all multi-root modes.
#guard multiRootSharedResources multiRootStats {} {} defaultOverhead emptyRootsJoin == ResourceVector.zero
#guard multiRootSerialResources multiRootStats {} {} emptyRootsJoin == ResourceVector.zero
#guard chargeMultiRootPlan multiRootStats {} {} defaultOverhead emptyRootsJoin defaultCharge == ResourceVector.zero

-- Single-output reduction and all-live reduction to allNodes baseline.
#guard multiRootSharedResources multiRootStats {} {} defaultOverhead (.single treePlan) ==
       sharedResources multiRootStats {} {} defaultOverhead treePlan
#guard chargeMultiRootPlan multiRootStats {} {} .zero twoRootsSharedJoin defaultCharge ==
       chargePlan multiRootStats {} {} sharedJoinGraph defaultCharge

/-! ### 12. Policy charging, memory-price reversal, monotonicity with fixed estimates, and call counting -/

def hashJoinChargeAt (targetOffset : Nat) : Charge :=
  fun offset n get e =>
    match n with
    | .join .inner _ i j =>
      if offset == targetOffset then
        hashJoinResources {} {} (get i).rows (get j).rows e.rows 1 0
      else e.resources
    | _ => e.resources

def indexLookupChargeAt (targetOffset : Nat) : Charge :=
  fun offset n get e =>
    match n with
    | .join .inner _ i _ =>
      if offset == targetOffset then
        indexLookupJoinResources {} {} (get i).rows e.rows 1 0
      else e.resources
    | _ => e.resources

def mergeJoinChargeAt (targetOffset : Nat) : Charge :=
  fun offset n get e =>
    match n with
    | .join .inner _ i j =>
      if offset == targetOffset then
        mergeJoinResources {} {} (get i).rows (get j).rows e.rows 1 true true
      else e.resources
    | _ => e.resources

-- On `twoRootsSharedJoin`, the shared join sits at offset 2.
def nlSharedRes : ResourceVector :=
  chargeMultiRootPlan testStats {} {} defaultOverhead twoRootsSharedJoin defaultCharge
def hjSharedRes : ResourceVector :=
  chargeMultiRootPlan testStats {} {} defaultOverhead twoRootsSharedJoin (hashJoinChargeAt 2)

-- Under work-only and balanced pricing, hash join beats nested-loop join.
#guard ({ work := 1 } : ResourceWeights).price hjSharedRes < ({ work := 1 } : ResourceWeights).price nlSharedRes
#guard ResourceWeights.balanced.price hjSharedRes < ResourceWeights.balanced.price nlSharedRes

-- Memory-price reversal: under high peakMemory pricing, nested-loop beats hash join!
def memHeavyRW : ResourceWeights := { work := 0, peakMemory := 1000 }
#guard memHeavyRW.price nlSharedRes < memHeavyRW.price hjSharedRes

-- Zero weights price every policy to 0.
#guard zeroRW.price nlSharedRes == 0
#guard zeroRW.price hjSharedRes == 0

-- Estimate call counting: cached batch pricing across 4 policies invokes `Node.resourceEstimate`
-- exactly `graph.length` (= 5) times vs `4 * 5 = 20` times uncached, with identical resource vectors.
def fourPolicies : List Charge :=
  [defaultCharge, hashJoinChargeAt 2, indexLookupChargeAt 2, mergeJoinChargeAt 2]

def cachedBatch :=
  pricePoliciesCached testStats {} {} defaultOverhead twoRootsSharedJoin fourPolicies
def uncachedBatch :=
  pricePoliciesUncached testStats {} {} defaultOverhead twoRootsSharedJoin fourPolicies

#guard cachedBatch.1 == uncachedBatch.1
#guard cachedBatch.2 == 5
#guard uncachedBatch.2 == 20

-- Monotonicity with fixed cached estimates: scaling a charge up never decreases priced resources.
def doubledCharge : Charge :=
  fun offset n get e => (defaultCharge offset n get e).repeatSerial 2

theorem fixed_estimates_monotonicity :
    chargeMultiRootCached testStats {} {} defaultOverhead twoRootsSharedJoin
      (tabulate (Node.resourceEstimate testStats {} {}) twoRootsSharedJoin.graph) rfl defaultCharge ≤
    chargeMultiRootCached testStats {} {} defaultOverhead twoRootsSharedJoin
      (tabulate (Node.resourceEstimate testStats {} {}) twoRootsSharedJoin.graph) rfl doubledCharge := by
  apply chargeMultiRootCached_mono_charge
  intro offset n get e
  have h := ResourceVector.repeatSerial_le_repeatSerial (m := 1) (n := 2) (by omega)
    (ResourceVector.le_refl (defaultCharge offset n get e))
  rw [ResourceVector.repeatSerial_one] at h
  exact h

/-! ### 13. Extended `cost.memory-grant-feedback` (percentile smoothing, damping, invalidation) -/

-- Varying parameter history with one extreme outlier: P90 ignores the 5 MB outlier?
-- History of 10 runs: 9 runs around 100-200 KB, 1 outlier at 900 KB.
def grantHistory : List Nat :=
  [120000, 150000, 110000, 900000, 140000, 130000, 160000, 180000, 170000, 200000]

#guard percentile 90 grantHistory == 200000
#guard memFb.adjustPercentile grantHistory 90 == 220000
-- Oscillation damping: within 10% deadband of 210,000 -> retains 210,000.
#guard memFb.stabilize 210000 grantHistory 90 10 == 210000
-- Outside 10% deadband of 100,000 -> updates to 220,000.
#guard memFb.stabilize 100000 grantHistory 90 10 == 220000

-- Persisted feedback validity & invalidation on plan signature / stats epoch change.
def persistedGrant : PersistedGrantFeedback :=
  { planSignature := 42, statsEpoch := 7, grantBytes := 220000, validated := true }

#guard persistedGrant.effectiveGrant 524288 42 7 == 220000
#guard persistedGrant.effectiveGrant 524288 42 8 == 524288
#guard persistedGrant.effectiveGrant 524288 99 7 == 524288

/-! ### 14. Extended `cost.dop-feedback` (conservative step-down, regression revert, hint cap) -/

def initDopState : DOPFeedbackState :=
  { currentDop := 8, lastValidatedDop := 8, baselineLatency := 400,
    planSignature := 42, statsEpoch := 7, hintCap := some 6 }

-- Good run (elapsed 410 <= 400 + 5% = 420): clamps to hintCap 6 and steps down to 4.
def afterGoodRun : DOPFeedbackState := dopFb.stepDown initDopState 410 5 2
#guard afterGoodRun.currentDop == 4
#guard afterGoodRun.lastValidatedDop == 6

-- Regression run (elapsed 480 > 420): immediately reverts to lastValidatedDop (6).
def afterRegressRun : DOPFeedbackState := dopFb.stepDown afterGoodRun 480 5 2
#guard afterRegressRun.currentDop == 6

-- Persisted DOP invalidation falls back to initial DOP (clamped by hintCap).
#guard dopFb.effectivePersistedDop afterGoodRun 8 42 7 == 4
#guard dopFb.effectivePersistedDop afterGoodRun 8 42 8 == 6

/-! ### 15. Multi-root and future-cost-premise lower bounds (Owner 07 interface) -/

#guard multiRootPriceLowerBound testStats {} {} ResourceWeights.balanced twoRootsSharedJoin ≤
       ResourceWeights.balanced.price
         (multiRootSharedResources testStats {} {} defaultOverhead twoRootsSharedJoin)
#guard multiRootPriceLowerBound testStats {} {} ResourceWeights.balanced twoRootsSharedJoin ≤
       ResourceWeights.balanced.price
         (multiRootSerialResources testStats {} {} twoRootsSharedJoin)
#guard multiRootPriceLowerBound testStats {} {} ResourceWeights.balanced emptyRootsJoin == 0

-- Negative control: when `rw.peakMemory > 0`, `rw.price (a.serial b)` can be strictly less than
-- `rw.price a + rw.price b` because `serial` takes `max` on `peakMemory`, justifying the
-- explicit `rw.peakMemory = 0` premise in `prune_serial_additive_future_admissible`.
def peakA : ResourceVector := { peakMemory := 1000 }
def peakB : ResourceVector := { peakMemory := 1000 }
#guard memHeavyRW.price (peakA.serial peakB) < memHeavyRW.price peakA + memHeavyRW.price peakB

/-! ### 16. Repeated-root build-once, unused-node invariance, and peak-vs-work separation -/

-- Repeating root 0 three times changes only the head direct count (1 -> 3); tail counts stay identical.
def tripleRootJoin : MultiRoot := ⟨sharedJoinGraph, [0, 0, 0]⟩
#guard multiRootDirectCounts tripleRootJoin == [3, 0, 1, 1, 1]
#guard multiRootSharedResources multiRootStats {} {} .zero tripleRootJoin ==
       sharedResources multiRootStats {} {} .zero sharedJoinGraph

-- Unused-node invariance: an adversarial charge of 999,999 work on the unreachable dead scan
-- (offset 5 in `planWithDeadScan`) has ZERO effect on `chargeMultiRootPlan`.
def adversarialDeadCharge : Charge :=
  fun offset n get e =>
    if offset == 5 then { e.resources with work := 999999, peakMemory := 999999 }
    else defaultCharge offset n get e

#guard chargeMultiRootPlan multiRootStats {} {} defaultOverhead planWithDeadScan adversarialDeadCharge ==
       chargeMultiRootPlan multiRootStats {} {} defaultOverhead planWithDeadScan defaultCharge

-- Peak live memory vs cumulative work:
-- 3 serial repetitions scale `work` by 3x while `peakMemory` stays constant (strictly < 3x).
def stageVec : ResourceVector := { work := 100, peakMemory := 4096 }
#guard (stageVec.repeatSerial 3).work == 300
#guard (stageVec.repeatSerial 3).peakMemory == 4096
#guard (stageVec.repeatSerial 3).peakMemory < 3 * stageVec.peakMemory
#guard (stageVec.serial stageVec).work == (stageVec.concurrent stageVec).work
#guard (stageVec.serial stageVec).peakMemory < (stageVec.concurrent stageVec).peakMemory

/-! ### 17. Memory pressure, guarded parallelism, observation snapshots, and cache invalidation -/

def snapBase : FeedbackSnapshot :=
  { statsEpoch := 7
    feedbackEpoch := 1
    memoryPressure := .none
    grantController := memFb
    dopController := dopFb
    persistedGrant := some { planSignature := 42, statsEpoch := 7, grantBytes := 704000, validated := true }
    dopState := some { currentDop := 8, lastValidatedDop := 8, baselineLatency := 400,
                       planSignature := 42, statsEpoch := 7, hintCap := none }
    initialGrant := 262144
    initialDop := 1 }

-- Under no memory pressure, resolved grant is 704 KB and `sortRes` (640 KB) does not spill.
#guard (snapBase.resolveGrant 42).grantBytes == 704000
#guard (applyMemoryGrant (snapBase.resolveGrant 42) sortRes).spillBytes == 0

-- Under 50% memory pressure, resolved grant drops to 352 KB (< 640 KB), forcing 288 KB spill.
def snapPressured : FeedbackSnapshot :=
  snapBase.withUpdatedPressure { pressurePct := 50, availableCap := none }
#guard (snapPressured.resolveGrant 42).grantBytes == 352000
#guard (applyMemoryGrant (snapPressured.resolveGrant 42) sortRes).spillBytes == 640000 - 352000
#guard (applyMemoryGrant (snapPressured.resolveGrant 42) sortRes).peakMemory == 352000
#guard (applyMemoryGrant (snapPressured.resolveGrant 42) sortRes).work > sortRes.work

-- Guarded parallelism vs unguarded parallelism under tight grant (6 KB):
-- `heavyQuery` has peakMemory = 4096; unguarded DOP=8 raises peakMemory to 4096 + 7*1024 = 11264 > 6144 (spills!),
-- while `applyGuarded` caps DOP to 3 (peakMemory = 6144 <= 6144, zero spill!).
def tightDopSnap : FeedbackSnapshot :=
  { statsEpoch := 7
    feedbackEpoch := 1
    memoryPressure := .none
    grantController := { minGrant := 4096, maxGrant := 65536, headroomPct := 10, hBounds := by omega }
    dopController := dopFb
    persistedGrant := some { planSignature := 42, statsEpoch := 7, grantBytes := 6144, validated := true }
    dopState := some { currentDop := 8, lastValidatedDop := 8, baselineLatency := 5000,
                       planSignature := 42, statsEpoch := 7, hintCap := none }
    initialGrant := 6144
    initialDop := 8 }

#guard (tightDopSnap.applyFixed 42 heavyQuery).spillBytes > 0
#guard (tightDopSnap.resolveGuardedDOPConfig 42 heavyQuery).dop == 3
#guard (tightDopSnap.applyGuarded 42 heavyQuery).spillBytes == 0

-- PriceCacheEntry agreement and snapshot-update invalidation (Owner 00 interface).
def cachedJoinEntries := tabulate (Node.resourceEstimate testStats {} {}) twoRootsSharedJoin.graph

def snapCacheEntry : PriceCacheEntry :=
  PriceCacheEntry.build snapBase 42 1 testStats {} {} defaultOverhead ResourceWeights.balanced
    twoRootsSharedJoin cachedJoinEntries rfl (hashJoinChargeAt 2)

-- Exact cache agreement on matching ObservationKey.
#guard snapCacheEntry.lookup (snapBase.observationKey 42 1) ==
       some (snapBase.pricePolicy 42 testStats {} {} defaultOverhead ResourceWeights.balanced
         twoRootsSharedJoin (hashJoinChargeAt 2))

-- Every feedback snapshot update invalidates the cached price entry (`lookup == none`).
def snapAfterGrant := snapBase.withUpdatedGrant
  { planSignature := 42, statsEpoch := 7, grantBytes := 131072, validated := true }
def snapAfterDop := snapBase.withUpdatedDOP
  { currentDop := 4, lastValidatedDop := 4, baselineLatency := 400,
    planSignature := 42, statsEpoch := 7, hintCap := none }
def snapAfterStats := snapBase.withUpdatedStatsEpoch 8

#guard snapCacheEntry.lookup (snapAfterGrant.observationKey 42 1) == none
#guard snapCacheEntry.lookup (snapAfterDop.observationKey 42 1) == none
#guard snapCacheEntry.lookup (snapPressured.observationKey 42 1) == none
#guard snapCacheEntry.lookup (snapAfterStats.observationKey 42 1) == none
#guard snapCacheEntry.lookup (snapBase.observationKey 42 2) == none

-- Stale feedback after stats epoch change (7 -> 8) falls back to initialGrant (262144) and initialDop (1).
#guard (snapAfterStats.resolveGrant 42).grantBytes == 262144
#guard (snapAfterStats.resolveDOPConfig 42).dop == 1

/-! ### 18. Storage-layer cost constructors (Owner 13 interface) -/

def fullBigScan : ResourceVector := seqScanResources {} {} 10000
def prunedBigScan : ResourceVector := prunedSegmentScanResources {} {} 10 2000 1
def dictBigScan : ResourceVector := dictEncodedScanResources {} {} 10000 4
def metaAggBig : ResourceVector := metadataOnlyAggResources {} {} 10
def lateMatBig : ResourceVector := lateMatFetchResources {} {} 10000 100 4 64

#guard prunedBigScan.bytes < fullBigScan.bytes
#guard prunedBigScan.seqIO < fullBigScan.seqIO
#guard ResourceWeights.balanced.price prunedBigScan < ResourceWeights.balanced.price fullBigScan
#guard dominates dictBigScan fullBigScan == true
#guard metaAggBig.seqIO == 0
#guard lateMatBig.bytes < fullBigScan.bytes

/-! ### 19. Feedback-aware lower bounds (Owner 07) & policy-reversal weight matrix -/

-- Sound lower bound under feedback snapshot (when latency=0, peakMemory=0, e.g., legacy weights).
#guard multiRootPriceLowerBound testStats {} {} { work := 1 } twoRootsSharedJoin ≤
       snapBase.pricePolicy 42 testStats {} {} defaultOverhead { work := 1 }
         twoRootsSharedJoin defaultCharge

-- Sound lower bound for ALL weights (including balanced) via `applyEnv_price_lowerBound`.
def rootLBVec : ResourceVector := nodeLocalResources testStats {} {} twoRootsSharedJoin.graph 0
#guard ResourceWeights.balanced.price (snapBase.applyFixed 42 rootLBVec) ≤
       snapBase.pricePolicy 42 testStats {} {} defaultOverhead ResourceWeights.balanced
         twoRootsSharedJoin defaultCharge

-- Negative controls: unadjusted lower bound can fail if `rw.latency > 0` (DOP lowers latency)
-- or `rw.peakMemory > 0` (memory grant caps peak memory).
def latOnlyRW : ResourceWeights := { work := 0, latency := 1 }
#guard latOnlyRW.price (applyDOP { dop := 8, startupPerWorker := 1, exchangeWorkPerWorker := 1 } heavyQuery) <
       latOnlyRW.price heavyQuery
#guard memHeavyRW.price (applyMemoryGrant tightGrant sortRes) < memHeavyRW.price sortRes

-- Policy-reversal matrix over 3 join policies on `twoRootsSharedJoin` (nested-loop, hash, index-lookup).
def idxSharedRes : ResourceVector :=
  chargeMultiRootPlan testStats {} {} defaultOverhead twoRootsSharedJoin (indexLookupChargeAt 2)
def randIOHeavyRW : ResourceWeights := { work := 1, randIO := 500 }

-- 1. Work-only: index-lookup < hash < nested-loop
#guard ({ work := 1 } : ResourceWeights).price idxSharedRes < ({ work := 1 } : ResourceWeights).price hjSharedRes
#guard ({ work := 1 } : ResourceWeights).price hjSharedRes < ({ work := 1 } : ResourceWeights).price nlSharedRes
-- 2. Random-I/O-heavy: hash < index-lookup (reverses index-lookup vs hash!)
#guard randIOHeavyRW.price hjSharedRes < randIOHeavyRW.price idxSharedRes
-- 3. Memory-heavy: nested-loop < hash (reverses hash vs nested-loop!)
#guard memHeavyRW.price nlSharedRes < memHeavyRW.price hjSharedRes
-- 4. Zero weights: exact 3-way tie at 0.
#guard zeroRW.price nlSharedRes == 0 && zeroRW.price hjSharedRes == 0 && zeroRW.price idxSharedRes == 0

end SummonDB.Tests.Resources
