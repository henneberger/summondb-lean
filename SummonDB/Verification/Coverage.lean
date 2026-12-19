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
  for e in entries do
    if !topics.contains e.topic || e.scope.trim.isEmpty then throw s!"Invalid scope for {e.topic}"
    for n in [e.implementation, e.integration] do
      if !env.contains n then throw s!"Missing declaration {n}"
    for n in [e.proof, e.regression] do
      unless (env.find? n).any (fun info => info matches .thmInfo _) do
        throw s!"Expected a theorem at {n}"

end SummonDB.Verification
