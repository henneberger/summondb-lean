import SummonDB.Tests.Fixtures
import SummonDB.Verification.Alternatives

namespace SummonDB.Tests.Integration
open DAG Optimizer Verification

structure Witness where
  id : String
  graph : Graph
  sources : Schemas := fun _ => some [.number]
  db : DB := Tests.db
  roots : List Nat := [0]

private def singleRegistry (r : Rule) (hr : r ∈ standardRegistry.rules) : Registry where
  rules := [r]
  unique := List.nodup_singleton r.id
  named _ h := by
    rw [List.mem_singleton.mp h]
    exact standardRegistry.named r hr

private def emptyRegistry : Registry where
  rules := []
  unique := List.nodup_nil
  named _ h := nomatch h

private def findRule? (id : String) : Option { r : Rule // r ∈ standardRegistry.rules } :=
  standardRegistry.rules.attach.find? (fun x => x.val.id == id)

def checkWitness (w : Witness) : Bool := Id.run do
  let m : MultiRoot := ⟨w.graph, w.roots⟩
  let some ⟨rRule, hr⟩ := findRule? w.id | return false
  let opt : Optimizer :=
    { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
      registry := singleRegistry rRule hr }
  let optOff : Optimizer :=
    { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
      registry := emptyRegistry }
  let req : OptimizationRequest :=
    { plan := m, sources := w.sources, physicalDepth := some 0 }
  let some r := opt.optimize req | return false
  let some off := optOff.optimize req | return false
  let some b := opt.optimize { req with strategy := .bounded 1 } | return false
  let some h := opt.optimize { req with strategy := .hep 1 } | return false
  let rows := m.eval w.db
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  return off.plan == m && off.execute w.db == rows &&
    r.execute w.db == rows && b.execute w.db == rows && h.execute w.db == rows &&
    xs.contains r.selected && xs.all (fun x => r.cost ≤ x.price) &&
    xs.any fun x => x.logical.output.dag != m && x.logical.output.dag.eval w.db == rows &&
      x.logical.output.dag.validate w.sources == m.validate w.sources

end SummonDB.Tests.Integration
