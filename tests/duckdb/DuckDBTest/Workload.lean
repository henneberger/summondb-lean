import DuckDBTest.Bound
import SummonDB.Adapters.Iceberg.Rules
import SummonDB.Portfolio.DAG
import SummonDB.Portfolio.Iceberg

/-! Batch form of the native bound wire. Local scan numbers may differ
between roots. The caller binds each to a named table in one pinned catalog.
This API reports a plan, never a publishable generation or a cache hit. -/
namespace DuckDBTest.Workload
open SummonDB SummonDB.Portfolio Lean

structure Root where
  nodes : List Code
  scans : List (Nat × String)
  deriving FromJson

structure Input where
  roots : List Root
  pins : List Iceberg.Pin
  budget : Nat
  repeats : Nat
  deriving FromJson

private def bind (input : Input) : Except String (List DAG.Graph × Schemas × Stats) := do
  unless (input.pins.map (·.name)).Nodup do throw "duplicate pin"
  let mut signatures : List (String × Code) := []
  let mut graphs := #[]
  for root in input.roots do
    unless (root.scans.map Prod.fst).Nodup do throw "ambiguous local scan"
    let some graph := bindTree root.nodes | throw "invalid bound tree"
    let mut bound := #[]
    for row in root.nodes do
      if row.head? != some 0 then continue
      let 0 :: id :: count :: types := row | throw "invalid scan"
      let some name := root.scans.lookup id | throw "missing local scan binding"
      let some pin := input.pins.find? (·.name == name) | throw "missing table pin"
      unless count == pin.records && !pin.uuid.isEmpty && !pin.snapshot.isEmpty do
        throw "invalid scan pin"
      if let some old := signatures.lookup name then
        unless old == count :: types do throw "inconsistent source schema"
      else signatures := (name,count :: types) :: signatures
    for n in graph do
      match n with
      | .scan id =>
        let some k := id.toNat? | throw "invalid local id"
        let some name := root.scans.lookup k | throw "unbound source"
        bound := bound.push (.scan name)
      | .tableModify .. => throw "read-only workloads only"
      | _ => bound := bound.push n
    graphs := graphs.push bound.toList
  let sources : Schemas := fun name => do
    let _ :: ts ← signatures.lookup name | none
    ts.mapM parseType
  let some (stats,_) := statistics signatures [] | throw "invalid statistics"
  return (graphs.toList,sources,stats)

def plan (input : Input) : Except String Json := do
  let (graphs,sources,stats) ← bind input
  let some q := OptimizationRequest.ofRoots sources graphs | throw "invalid typed workload"
  let o : Optimizer := {stats, registry := Adapters.Iceberg.icebergRegistry stats}
  let some r := o.optimizeWorkload q | throw "workload optimization failed"
  let placement ← chooseShared r input.budget input.repeats
  let candidates := placement.candidates.map fun c =>
    Json.mkObj [("offset",toJson c.offset),("consumers",toJson c.consumers),
      ("estimatedBytes",toJson c.bytes),("operator",toJson (reprStr (r.plan.graph[c.offset]?.getD (.values [] []))))]
  return Json.mkObj [("roots",toJson r.plan.roots),("nodes",toJson r.plan.graph.length),
    ("baselineCost",toJson (o.objective q.plan)),("selectedCost",toJson r.cost),
    ("candidates",toJson candidates),("routes",toJson placement.decision.routes),
    ("estimatedBytes",toJson placement.decision.bytes)]

end DuckDBTest.Workload
