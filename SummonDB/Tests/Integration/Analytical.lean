import SummonDB.Tests.Integration.Harness
import SummonDB.Tests.Rules.Analytical.Acceptance

namespace SummonDB.Tests.Integration
open DAG Rules.Analytical.Acceptance

def analytical : List Witness :=
  (candidateWitnesses.map fun (id, graph) =>
    { id, graph, roots := [0, 1, 0], sources := analyticalSources, db := analyticalDB }) ++
  [ { id := "materialize.equiv-share", roots := [0, 1, 0], graph :=
      [.union true 0 1, .filter (.gt (.col 0) (.lit 1)) 1,
       .filter (.gt (.col 0) (.lit 1)) 1, .tableSpool 0, .scan "items"] }
  , { id := "materialize.spool-inline", roots := [0, 1, 0], graph := [.tableSpool 0, .scan "items"] }
  , { id := "materialize.snapshot", roots := [0, 1, 0], graph :=
      [.snapshot 0 1 3 0, .snapshot 0 1 3 0,
       .values [.number, .number] [[1, 3], [3, 7], [3, 7], [5, 10]]] }
  , { id := "merge.setop-reuse", roots := [0, 1, 0], graph := [.intersect true 0 0, .scan "items"] }
  , { id := "physical.exchange", roots := [0, 1, 0], graph :=
      [.exchange .broadcast 0, .exchange .single 0, .scan "items"] }
  , { id := "physical.shuffle-union", roots := [0, 1, 0], graph :=
      [.union true 0 1, .exchange .broadcast 1, .exchange .broadcast 0, .scan "items"] } ]

#guard analytical.all checkWitness

private def refuses (id : String) (graph : Graph) : Bool := Id.run do
  let some r := standardRegistry.rules.find? (·.id == id) | return false
  let some p := CertifiedPlan.check analyticalSources (.single graph) | return false
  return (r.offer p.val).isEmpty

#guard refuses "win.to-agg"
  [.window {functions := [.aggregate {fn := .count} (.rows none (some 0))]} 0, .scan "nums"]
#guard refuses "win.to-agg"
  [.window {partitionBy := [0], functions := [.aggregate {fn := .count} (.rows none none)]} 0,
   .scan "nums"]
#guard refuses "win.prune"
  [.project [.col 1] 0, .window {functions := [.rowNumber]} 0, .project [.col 0] 0, .scan "nums"]
#guard refuses "agg.distinct-to-groupby"
  [.union false 0 1, .values [] [], .values [] []]
#guard refuses "agg.groupby-elim"
  [.aggregate (distinctGroup 1) 0, .project [.col 0] 0, .scan "nums"]
#guard refuses "agg.merge-stacked"
  [.aggregate (globalGroup [.count]) 0, .aggregate (globalGroup [.sum (.col 0)]) 0, .scan "nums"]
#guard refuses "setop.join-distribute"
  [.join (.right 2) (.const false) 0 1, .union true 0 1, .scan "left", .scan "right"]
#guard refuses "setop.join-distribute"
  [.join .inner (.const true) 1 0, .union true 0 1, .scan "left", .scan "right"]
#guard refuses "setop.union-distinct"
  [.union false 0 1, .values [.number] [[1], [1]], .values [.number] [[2]]]
#guard refuses "setop.union-distinct"
  [.union false 0 1, .values [.number] [[1], [.null]], .values [.number] [[.null]]]
#guard refuses "setop.union-distinct"
  [.union false 0 1, .filter (.gt (.col 0) (.lit 15)) 1,
   .filter (.neg (.gt (.col 0) (.lit 15))) 0, .scan "left"]
#guard refuses "sort.elim"
  [.sort [{col := 0}] 0 none 0, .union true 0 1,
   .values [.number] [[1], [4]], .values [.number] [[3], [5]]]
#guard refuses "agg.filter-extract"
  [.aggregate {keys := [.col 1], calls := [{fn := .count, filter := .gt (.col 0) (.lit 15)}]} 0,
   .scan "left"]
#guard refuses "agg.filter-extract"
  [.aggregate {keys := [], calls := [{fn := .count, filter := .gt (.col 0) (.lit 15)},
    {fn := .sum (.col 0)}]} 0, .scan "left"]

#guard checkWitness {id := "sort.elim", roots := [0, 1, 0], graph :=
  [.sort [{col := 0, descending := true, nullsFirst := true}] 1 (some 2) 0,
   .values [.number] [[.null], [5], [5], [1]]]}
#guard checkWitness {id := "setop.union-distinct", roots := [0, 1, 0], graph :=
  [.union false 0 1, .values [.number] [[1], [.null]], .values [.number] [[2]]]}

#guard checkWitness { id := "agg.groupby-reorder", roots := [0, 1, 0], sources := analyticalSources,
                      db := analyticalDB, graph := [.aggregate {keys := [.col 1, .col 0], calls := []} 0,
    .sort [{col := 0}] 0 none 0, .scan "left"]}
#guard checkWitness {id := "setop.intersect-except-join", roots := [0, 1, 0], graph :=
  [.intersect false 0 1, .values [.number] [[1],[.null],[.null]], .values [.number] [[.null]]]}
#guard refuses "setop.intersect-except-join"
  [.intersect true 0 1, .values [.number] [[1],[1]], .values [.number] [[1]]]
#guard refuses "agg.groupby-reduce"
  [.aggregate {keys := [.col 0,.col 0], sets := some [[0],[1]], calls := []} 0, .scan "nums"]
#guard refuses "agg.two-phase"
  [.aggregate (globalGroup [.avg (.col 0)]) 0, .exchange .single 0, .union true 0 1,
   .scan "left", .scan "right"]
#guard refuses "agg.minmax-index" [.aggregate (globalGroup [.count]) 0, .scan "nums"]
#guard refuses "agg.scalar-aggregate-merge"
  [.join .inner (.const true) 0 1, .aggregate (globalGroup [.count]) 1,
   .aggregate (globalGroup [.count]) 1, .scan "left", .scan "right"]
#guard refuses "agg.state-class-split" [.aggregate (globalGroup [.count,.sum (.col 0)]) 0,
  .scan "nums"]
#guard refuses "agg.grouping-sets" [.aggregate (globalGroup [.count]) 0, .scan "nums"]
#guard refuses "sort.topk-repartition-pushdown"
  [.sort [{col := 0}] 0 none 0, .exchange (.hash [0]) 0, .scan "nums"]
#guard refuses "sort.order-preserving-variants"
  [.sort [{col := 0}] 0 (some 1) 0, .exchange .single 0, .scan "nums"]
#guard refuses "agg.eager" [.aggregate (distinctGroup 1) 0, .join .inner (.const true) 0 1,
  .project [.col 0] 1, .project [.col 0] 0, .scan "nums"]
#guard refuses "agg.pullup" [.join .inner (.const true) 0 2, .aggregate (distinctGroup 1) 0,
  .project [.col 0] 0, .scan "nums"]

#guard refuses "win.topn"
  [.filter (.eq (.col 1) (.lit (.num 1))) 0,
   .window {partitionBy := [0], functions := [.rowNumber]} 0,
   .project [.col 0] 0, .scan "nums"]
#guard refuses "win.topn"
  [.filter (.eq (.col 1) (.lit (.num 1))) 0,
   .window {order := [{col := 0}], functions := [.rank]} 0,
   .project [.col 0] 0, .scan "nums"]

end SummonDB.Tests.Integration
