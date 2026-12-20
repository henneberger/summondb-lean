import SummonDB.Cost.Bounds.Lower
import SummonDB.Cost.Operators.Physical
import SummonDB.Cost.Pricing.Feedback

namespace SummonDB.Cost

open DAG

/-- Hardware timing calibration (nanoseconds per resource unit).
    All timing predictions are explicitly conditional on a `HardwareCalibration`. -/
structure HardwareCalibration where
  nsPerWork : Nat := 10
  nsPerSeqIO : Nat := 50000
  nsPerRandIO : Nat := 200000
  nsPerByte : Nat := 1
  nsPerSpillByte : Nat := 5
  nsPerStartup : Nat := 10
  nsPerLatency : Nat := 10
  deriving Repr, DecidableEq

def HardwareCalibration.toWeights (cal : HardwareCalibration) : ResourceWeights where
  work := cal.nsPerWork
  seqIO := cal.nsPerSeqIO
  randIO := cal.nsPerRandIO
  bytes := cal.nsPerByte
  peakMemory := 0
  spillBytes := cal.nsPerSpillByte
  startup := cal.nsPerStartup
  latency := cal.nsPerLatency
  materialization := 0
  maintenance := 0

/-- Calibrated hardware execution time estimate in nanoseconds (conditional on `cal`). -/
def estimatedTimeNs (cal : HardwareCalibration) (r : ResourceVector) : Nat :=
  cal.toWeights.price r

theorem estimatedTimeNs_zero (cal : HardwareCalibration) :
    estimatedTimeNs cal ResourceVector.zero = 0 :=
  ResourceWeights.price_zero _

theorem estimatedTimeNs_mono (cal : HardwareCalibration) {r₁ r₂ : ResourceVector} (h : r₁ ≤ r₂) :
    estimatedTimeNs cal r₁ ≤ estimatedTimeNs cal r₂ :=
  ResourceWeights.price_mono_resource _ h

end SummonDB.Cost
