import SummonDB.Tests.Integration.Harness
import SummonDB.Tests.Rules.Join.Wave09

namespace SummonDB.Tests.Integration
open DAG
open SummonDB.Tests.Rules.Join.Wave09

def relational : List Witness :=
  [{id := "join.outer-to-inner", graph := leftNullRejectGraph},
   {id := "join.empty-prune", graph := innerEmptyR},
   {id := "join.empty-anti-bypass", graph := antiEmptyR},
   {id := "join.cross-to-inner", graph := crossGraph},
   {id := "join.single-row-values", graph := singleRowRightGraph},
   {id := "join.semijoin-idempotence", graph := dupSemiGraph},
   {id := "join.elim-outer-unique", graph := uniqueLeftElimGraph},
   {id := "join.transitive-filter", graph := transitiveGraph},
   {id := "join.redundant-distinct", graph :=
     [.join .semi eq02 1 0, .union false 1 1, lhsNode, rhsNode], roots := [0,1,0]},
   {id := "pred.pushdown-join", graph :=
     [.filter (.gt (.col 0) (.lit 1)) 0, .join .semi eq02 0 1, lhsNode, rhsNode]},
   {id := "pred.pushdown-cte", graph :=
     [.filter (.gt (.col 0) (.lit 1)) 0, .tableSpool 0, .scan "t"], roots := [0,1,0]},
   {id := "order.bushy", graph := chainInnerGraph},
   {id := "order.outer-reorder", graph := semiChainGraph},
   {id := "order.semi-right-comm", graph := semiRightInnerGraph},
   {id := "decorrelate.unnest", graph :=
     [.correlate .semi eq02 (some 1) 0 1, lhsNode, rhsNode]},
   {id := "scalar.nonnull-simplify", graph :=
     [.filter (.and (.eq (.col 0) (.col 0)) (.notDistinct (.col 0) (.lit 5))) 0,
      .filter (.gt (.col 0) (.lit 0)) 0, .scan "t"]},
   {id := "filter.calc-merge", graph :=
     [.filter (.gt (.col 0) (.lit 4)) 0,
      .calc (.gt (.col 0) (.lit 0)) [double] 0, .scan "t"]},
   {id := "proj.compose", graph :=
     [.project [double] 0, .project [double] 0, .scan "t"]},
   {id := "proj.lift-above-sort", graph :=
     [.sort [{col := 0}] 0 (some 2) 0, .project [.col 0, double] 0, .scan "t"]},
   {id := "access.values-filter", graph :=
     [.filter (.eq (.col 0) (.lit 1)) 0, lhsNode]},
   {id := "access.prewhere-split", graph :=
     [.filter (.and (.eq (.col 0) (.lit 4)) (.gt (.col 0) (.lit 1))) 0, .scan "t"]}]

#guard relational.all checkWitness

private def additional : List Witness :=
  [{id := "join.outer-to-inner", graph := fullToLeftGraph},
   {id := "join.outer-to-inner", graph := fullToRightGraph},
   {id := "join.outer-to-inner", graph := fullToInnerGraph},
   {id := "join.elim-outer-unique", graph := uniqueInnerToSemiGraph},
   {id := "join.elim-outer-unique", graph := fkExactOneElimGraph},
   {id := "decorrelate.unnest", graph :=
     [.correlate .anti eq02 (some 1) 0 1, lhsNode, rhsNode]},
   {id := "decorrelate.unnest", graph :=
     [.correlate .inner eq02 (some 1) 0 1, lhsNode, oneNode]},
   {id := "join.redundant-distinct", graph :=
     [.join .anti eq02 1 0, .union false 1 1, lhsNode, rhsNode]},
   {id := "pred.pushdown-join", graph :=
     [.filter (.gt (.col 0) (.lit 1)) 0,
      .correlate .anti eq02 (some 1) 0 1, lhsNode, rhsNode]}]

#guard additional.all checkWitness

private def duplicateSensitive : Graph :=
  [.join .inner eq02 1 0, .union false 1 1, lhsNode, rhsNode]

#guard Id.run do
  let some r := standardRules.find? (·.id == "join.redundant-distinct") | return false
  let some p := CertifiedPlan.check (fun _ => none) (.single duplicateSensitive) | return false
  return (r.offer p.val).all (fun a => a.output.dag == p.val.dag) &&
    eval Tests.db duplicateSensitive !=
      eval Tests.db [.join .inner eq02 1 0, .union true 1 1, lhsNode, rhsNode]

end SummonDB.Tests.Integration
