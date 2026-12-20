import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def productChain : Graph :=
  [.join .inner (.const true) 0 7, .join .inner (.const true) 0 1,
   .join .inner (.const true) 1 2, .join .inner (.const true) 2 3,
   .values [.number] [[1],[2],[3],[4],[5],[6]],
   .values [.number] [[2]], .values [.number] [[1],[2],[.null]],
   .values [.number] [[4]], .values [.number] [[4],[5]]]

private def crossCase (id : String) : Witness :=
  {id, graph := productChain, roots := [0, 1, 0]}

private def starCase : Witness :=
  {id := "order.star-schema", roots := [0,1,0], graph :=
    [.join .semi (.eq (.col 0) (.col 1)) 0 5, .join .semi (.eq (.col 0) (.col 1)) 0 3,
     .join .semi (.eq (.col 0) (.col 1)) 0 1,
     .values [.number] [[1],[1],[.null],[2],[3],[4]],
     .values [.number] [[1],[1],[2],[3]],
     .values [.number] [[1],[2]],
     .values [.number] [[1]]]}

private def companionGraph (k : JoinKind) : Graph :=
  [.join .inner (.eq (.col 1) (.col 2)) 0 3, .join k (.eq (.col 0) (.col 1)) 0 1,
   .values [.number] [[1],[2],[.null]], .values [.number] [[1],[1],[.null]],
   .values [.number] [[1],[3],[.null]]]

def ordering : List Witness :=
  {id := "order.companion-sets", graph := companionGraph .inner, roots := [0,1,0]} ::
  starCase :: ["order.dp", "order.greedy", "order.genetic", "order.graph-simplify"].map crossCase

def orderingTopics : List (String × String × String) :=
  [("order.dp", "order.dp", "Interval dynamic programming for contiguous Cartesian components of three to eight inputs"),
   ("order.cardinality", "order.dp", "Use certified cardinality upper bounds to propose low-volume Cartesian join groupings"),
   ("order.greedy", "order.greedy", "Repeatedly combine the adjacent Cartesian pair with smallest estimated size"),
   ("order.genetic", "order.genetic", "Seeded population selection, crossover and mutation of adjacent Cartesian merge orders"),
   ("order.graph-simplify", "order.graph-simplify", "Constrain large Cartesian components by premerging adjacent pairs before interval DP"),
   ("order.companion-sets", "order.companion-sets", "Retarget an inner equijoin edge through the certified equivalence class of its inner join input"),
   ("order.star-schema", "order.star-schema", "Order equi-semijoin dimensions against a fact input by certified dimension size")]

#guard ordering.all checkWitness
#guard !checkWitness {id := "order.companion-sets", graph := companionGraph (.left 1)}
#guard !checkWitness {id := "order.dp", graph := companionGraph .inner}
#guard !checkWitness {id := "order.genetic", graph :=
  [.join .inner (.const true) 0 3, .join .inner (.const true) 0 1,
   .scan "a", .scan "b", .scan "c"]}

private def improves (id : String) : Bool := Id.run do
  let opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}
  let q : OptimizationRequest :=
    {plan := ⟨productChain, [0,0]⟩, sources := fun _ => some [.number],
     disabled := (standardRules.map (·.id)).erase id, physicalDepth := some 0}
  let some r := opt.optimize q | return false
  return r.certificate.complete && r.cost < opt.objective q.plan &&
    r.execute db == q.plan.eval db && r.plan.validate q.sources == q.plan.validate q.sources

#guard ["order.dp", "order.greedy", "order.genetic", "order.graph-simplify"].all improves

end SummonDB.Tests.Integration
