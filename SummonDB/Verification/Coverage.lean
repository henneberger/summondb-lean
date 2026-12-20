import SummonDB.Verification.AxiomAudit
import SummonDB.Optimizer.Pipeline.Optimize
import SummonDB.Optimizer.Execution.Run

namespace SummonDB.Verification
open Lean

-- These production declarations occur in hundreds of independent evidence
-- proofs. Lake rebuilds this closure when any of their dependencies changes.
run_cmd auditDependencies [``DAG.standardRegistry, ``Optimizer.optimize,
  ``OptimizationResult.execute_correct, ``OptimizationResult.execute_typed]

def topics : List String :=
  ((include_str "../../handoffs/coverage.md").splitOn "\n").filterMap fun line =>
    if line.startsWith "- `" && line.endsWith "`" then some ((line.drop 3).dropRight 1)
    else none

structure Evidence where
  topic : String
  implementation : Name
  proof : Name
  integration : Name
  regression : Name
  scope : String

def audit (env : Environment) (entries : List Evidence) : Except String Unit := do
  if topics.length != 509 || topics.eraseDups.length != topics.length then
    throw "Invalid topic inventory"
  let ids := entries.map Evidence.topic
  if ids.eraseDups.length != ids.length then throw "Duplicate evidence"
  let mut checked := auditState env
  for e in entries do
    if !topics.contains e.topic || e.scope.trim.isEmpty then throw s!"Invalid scope for {e.topic}"
    for n in [e.implementation, e.integration] do
      unless (env.find? n).any (fun info => info matches .defnInfo _) do
        throw s!"Expected a definition at {n} for {e.topic}"
      if !(`SummonDB).isPrefixOf n || (`SummonDB.Tests).isPrefixOf n ||
          (`SummonDB.Verification).isPrefixOf n then
        throw s!"Non-production declaration {n} for {e.topic}"
    if e.proof == e.regression then throw s!"Missing independent regression for {e.topic}"
    for n in [e.proof, e.regression] do
      unless (env.find? n).any (fun info => info matches .thmInfo _) do
        throw s!"Expected a theorem at {n} for {e.topic}"
      match checkAxioms env checked n with
      | .error msg => throw s!"{msg} for {e.topic}"
      | .ok next => checked := next

structure CoverageReport where
  entries : List Evidence

def CoverageReport.checked (report : CoverageReport) := report.entries.map Evidence.topic

def CoverageReport.remaining (report : CoverageReport) :=
  topics.filter fun id => !report.checked.contains id

def CoverageReport.audit (report : CoverageReport) (env : Environment) : Except String Unit :=
  Verification.audit env report.entries

end SummonDB.Verification
