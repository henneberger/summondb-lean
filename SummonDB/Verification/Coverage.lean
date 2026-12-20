import Lean

namespace SummonDB.Verification
open Lean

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
  let mut checked : CollectAxioms.State := {}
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
      checked := ((CollectAxioms.collect n).run env).run checked |>.2
      for ax in checked.axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throw s!"Unexpected axiom {ax} in {n} for {e.topic}"

structure CoverageReport where
  entries : List Evidence

def CoverageReport.checked (report : CoverageReport) := report.entries.map Evidence.topic

def CoverageReport.remaining (report : CoverageReport) :=
  topics.filter fun id => !report.checked.contains id

def CoverageReport.audit (report : CoverageReport) (env : Environment) : Except String Unit :=
  Verification.audit env report.entries

end SummonDB.Verification
