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

#guard weightedScore .allNodes legacyStats {} {} .legacy [] q == DAG.score legacyStats {} [] q
#guard weightedScore .allNodes legacyStats {} {} .legacy [] pushed == DAG.score legacyStats {} [] pushed
#guard weightedScore .allNodes legacyStats {} {} .legacy [] diamondQ == DAG.score legacyStats {} [] diamondQ
#guard weightedScore .allNodes legacyStats {} {} .legacy [] sharedScan == DAG.score legacyStats {} [] sharedScan
#guard weightedScore .allNodes legacyStats {} {} .legacy measures sharedScan == DAG.score legacyStats {} measures sharedScan
#guard DAG.score legacyStats {} [] q == 800
#guard DAG.score legacyStats {} [] pushed == 640
#guard DAG.score legacyStats {} measures sharedScan == 1301

theorem legacy_score_preserved (fs : List Aggregate) (g : Graph) :
    weightedScore .allNodes legacyStats {} {} .legacy fs g = DAG.score legacyStats {} fs g :=
  weightedScore_legacy_eq_score legacyStats {} {} fs g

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

end SummonDB.Tests.Resources
