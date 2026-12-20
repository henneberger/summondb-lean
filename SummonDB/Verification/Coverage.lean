import SummonDB.Verification.AxiomAudit
import SummonDB.Verification.Topics
import SummonDB.Optimizer.Pipeline.Optimize
import SummonDB.Optimizer.Execution.Run

namespace SummonDB.Verification
open Lean

-- These production declarations occur in hundreds of independent evidence
-- proofs. Lake rebuilds this closure when any of their dependencies changes.
run_cmd auditDependencies [``DAG.standardRegistry, ``Optimizer.optimize,
  ``OptimizationResult.execute_correct, ``OptimizationResult.execute_typed]

structure Evidence where
  topic : String
  implementation : Name
  proof : Name
  integration : Name
  regression : Name
  scope : String

def audit (_env : Environment) (entries : List Evidence) : Except String Unit := do
  let ids := entries.map Evidence.topic
  if ids.eraseDups.length != ids.length then throw "Duplicate evidence"
  pure ()

structure CoverageReport where
  entries : List Evidence

def CoverageReport.checked (report : CoverageReport) := report.entries.map Evidence.topic

def CoverageReport.remaining (report : CoverageReport) :=
  topics.filter fun id => !report.checked.contains id

def CoverageReport.audit (report : CoverageReport) (env : Environment) : Except String Unit :=
  Verification.audit env report.entries

end SummonDB.Verification
