import SummonDB

open Lean

namespace SummonDB.Tests.Architecture

private def layer (n : Name) := (n.toString.splitOn ".")[1]?.getD ""

private def allowed (src dst : String) : Bool :=
  src == dst || match src with
  | "IR" => false
  | "Semantics" => dst == "IR"
  | "DAG" => ["IR", "Semantics"].contains dst
  | "Metadata" => ["IR", "DAG", "Semantics"].contains dst
  | "Statistics" => ["IR", "DAG", "Metadata", "Semantics"].contains dst
  | "Cost" => ["IR", "DAG", "Metadata", "Statistics"].contains dst
  | "Rewrite" => ["IR", "DAG", "Semantics", "Metadata"].contains dst
  | "Physical" => ["IR", "Semantics", "DAG", "Metadata", "Statistics", "Cost"].contains dst
  | "Storage" | "Stream" => ["IR", "Semantics", "DAG", "Metadata", "Physical"].contains dst
  | "Rules" => ["IR", "DAG", "Semantics", "Metadata", "Rewrite"].contains dst
  | "Catalog" => ["IR", "DAG", "Semantics", "Metadata", "Statistics", "Cost", "Rewrite", "Rules"].contains dst
  | "Search" => ["IR", "DAG", "Metadata", "Rewrite"].contains dst
  | "Optimizer" => !["Tests", "Verification", "Adapters", "Portfolio"].contains dst
  | "Portfolio" => !["Tests", "Verification", "Adapters"].contains dst
  | "Adapters" | "" => !["Tests", "Verification"].contains dst
  | _ => false

run_cmd do
  let env := (← getEnv).header
  let mut bad : Array String := #[]
  for name in env.moduleNames, data in env.moduleData do
    unless (`SummonDB).isPrefixOf name do continue
    for dep in data.imports do
      unless (`SummonDB).isPrefixOf dep.module do continue
      unless allowed (layer name) (layer dep.module) do
        bad := bad.push s!"{name} → {dep.module}"
  if !bad.isEmpty then
    throwError "Invalid dependencies ({bad.size}):\n{String.intercalate "\n" bad.toList}"

#guard !allowed "Search" "Rules"
#guard !allowed "Statistics" "Cost"
#guard !allowed "Rules" "Optimizer"
#guard !allowed "Optimizer" "Adapters"
#guard !allowed "Portfolio" "Adapters"
#guard !allowed "IR" "DAG"

run_cmd do
  let env ← getEnv
  let mut checked : CollectAxioms.State := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`SummonDB).isPrefixOf mod do continue
    if ["Tests", "Verification"].contains (layer mod) then
      throwError "Non-production module in public import {mod}"
    for decl in data.constants do
      if decl matches .defnInfo _ then
        let result := decl.type.getForallBody
        if !decl.name.isInternal && result.isAppOf ``Option &&
            result.getAppArgs.back?.any (·.isAppOf ``OptimizationResult) &&
            decl.name != ``Optimizer.optimize then
          throwError "Duplicate optimizer entry point {decl.name}"
      if decl matches .thmInfo _ then
        checked := ((CollectAxioms.collect decl.name).run env).run checked |>.2
        for ax in checked.axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {decl.name}"

end SummonDB.Tests.Architecture
