import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def item : Node := .scan "items"
private def point (v : Cell) : Pred := .eq (.col 0) (.lit v)
private def optional (v : Cell) : Pred := .or (.isNull (.lit v)) (point v)
private def total : AggCall := {fn := .sum (.col 0)}
private def cnt : AggCall := {fn := .count}
private def tile (sets : List (List Nat)) (i : Nat) : Node :=
  .aggregate {keys := [.col 0], sets := some sets, calls := [cnt]} i

private def sample (id : String) (graph : Graph) : Witness :=
  {id, graph, roots := [0,1,0]}

private def sink (v : Cell) : Graph :=
  [.aggregate {calls := [cnt]} 0, .filter (point 4) 2, .tableSpool 0,
   .aggregate {calls := [{cnt with filter := point v}]} 0, item]

private def bindOne (rows : Table) : Graph :=
  [.correlate .semi (.eq (.col 0) (.col 1)) none 0 2,
   .project [.col 0] 0, item, .values [.number] rows]

def reuseCases : List Witness :=
  [ sample "mat.result-cache" [.filter (point 4) 2, .tableSpool 0, .filter (point 4) 0, item]
  , sample "mat.partial" [.calc (point 4) [double] 2, .tableSpool 0, .filter (point 4) 0, item]
  , sample "mat.mv-rewrite" [.aggregate {calls := [total]} 2, .tableSpool 0,
      .aggregate {calls := [total,cnt]} 0, item]
  , sample "mat.residual-agg-factor" [.aggregate {calls := [total,cnt]} 2, .tableSpool 0,
      .aggregate {calls := [total]} 0, item]
  , sample "mat.lattice-tiles" [tile [[0],[]] 2, .tableSpool 0, tile [[0]] 0, item]
  , sample "mat.param-sink" (sink 4)
  , sample "merge.view" [.filter (point 8) 0, .tableSpool 0, .project [double] 0, item]
  , sample "mat.stream-semijoin" [.correlate .anti (.eq (.col 0) (.col 1)) none 0 1,
      item, .values [.number] [[4],[.null]]]
  , sample "mat.oppo-plan" [.filter (optional 4) 0, item]
  , sample "mat.parameterized-lookup-plan" (bindOne [[4]])
  , sample "mat.sink-coalesce" [.union true 0 1, .filter (point 4) 1,
      .filter (.gt (.col 0) (.lit 1)) 0, item] ]

#guard reuseCases.all checkWitness
#guard checkWitness (sample "mat.oppo-plan" [.filter (optional .null) 0, item])

private def noReuse (id : String) (graph : Graph) : Bool := Id.run do
  let some rule := standardRegistry.rules.find? (·.id == id) | return false
  let some plan := CertifiedPlan.check (fun _ => some [.number]) ⟨graph, List.range graph.length⟩ | return false
  return (rule.offer plan.val).isEmpty

#guard noReuse "mat.result-cache" [.filter (point 5) 2, .tableSpool 0, .filter (point 4) 0, item]
#guard noReuse "mat.partial" [.calc (point 5) [double] 2, .tableSpool 0, .filter (point 4) 0, item]
#guard noReuse "mat.mv-rewrite" [.aggregate {calls := [cnt]} 2, .tableSpool 0,
  .aggregate {calls := [total,cnt]} 0, item]
#guard noReuse "mat.residual-agg-factor" [.aggregate {calls := [total,cnt]} 2, .tableSpool 0,
  .aggregate {calls := [cnt]} 0, item]
#guard noReuse "mat.lattice-tiles" [tile [[0],[]] 2, .tableSpool 0, tile [[]] 0, item]
#guard noReuse "mat.param-sink" (sink 1)
#guard noReuse "merge.view" [.filter (point 4) 0, .tableSpool 0, item]
#guard noReuse "mat.stream-semijoin" [.correlate .anti (.const true) (some 0) 0 0, item]
#guard noReuse "mat.oppo-plan" [.filter (.or (.isNull (.lit 1)) (point 4)) 0, item]
#guard noReuse "mat.parameterized-lookup-plan" (bindOne [[1],[4]])
#guard noReuse "mat.sink-coalesce" [.union true 0 1, .filter (point 4) 1, .filter (point 5) 1,
  item, .scan "other"]

end SummonDB.Tests.Integration
