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

private def opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}

def checkWitness (w : Witness) : Bool := Id.run do
  let m : MultiRoot := ⟨w.graph, w.roots⟩
  let ids := standardRegistry.rules.map (·.id)
  let req : OptimizationRequest :=
    {plan := m, sources := w.sources, disabled := ids.erase w.id, physicalDepth := some 0}
  let some r := opt.optimize req | return false
  let some off := opt.optimize {req with disabled := ids} | return false
  let some b := opt.optimize {req with strategy := .bounded 1} | return false
  let some h := opt.optimize {req with strategy := .hep 1} | return false
  let rows := m.eval w.db
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  return off.plan == m && off.execute w.db == rows &&
    r.execute w.db == rows && b.execute w.db == rows && h.execute w.db == rows &&
    xs.contains r.selected && xs.all (fun x => r.cost ≤ x.price) &&
    xs.any fun x => x.logical.output.dag != m && x.logical.output.dag.eval w.db == rows &&
      x.logical.output.dag.validate w.sources == m.validate w.sources

end SummonDB.Tests.Integration
