import SummonDB.Tests.Integration.Harness
import SummonDB.Tests.Rules.Join.Wave09

namespace SummonDB.Tests.Integration
open DAG
open SummonDB.Tests.Rules.Join.Wave09

private def membershipInput (kind : JoinKind) : Witness :=
  {id := "expr.in-values-to-any", roots := [0,1,0], graph :=
    [.join kind (.eq (.col 0) (.col 1)) 0 1,
     .values [.number] [[2],[.null],[4],[4]], .values [.number] [[4],[4],[.null]]]}

private def spoolJoin (kind : JoinKind) : Witness :=
  {id := "pred.cte-join-filter-pushdown", roots := [0,1,2,0], graph :=
    [.join kind (.eq (.col 0) (.col 1)) 0 1, .tableSpool 1, .tableSpool 1,
     .scan "items", .values [.number] [[4],[.null]]]}

private def spoolProjection (es : List Expr) : Witness :=
  {id := "proj.costed-placement", roots := [0,1,0], graph :=
    [.project es 0, .tableSpool 0, .values [.number,.number] [[2,8],[2,8],[.null,5]]]}

private def interleavedSeries : Witness :=
  {id := "phys.interleaved-mstvf", roots := [0,1,0], graph :=
    [.project [double] 0, .tableFunctionScan (.series 1 5 2)]}

#guard eval Tests.db (membershipInput .semi).graph == [[4],[4]]
#guard eval Tests.db (spoolJoin .inner).graph == [[4,4],[4,4]]
#guard eval Tests.db (spoolProjection [.col 1]).graph == [[8],[8],[5]]
#guard eval Tests.db interleavedSeries.graph == [[2],[6],[10]]

private def noOffer (w : Witness) : Bool := Id.run do
  let some r := standardRegistry.rules.find? (·.id == w.id) | return false
  let some p := CertifiedPlan.check w.sources ⟨w.graph, w.roots⟩ | return false
  return (r.offer p.val).isEmpty

#guard noOffer (membershipInput .anti)
#guard noOffer (spoolJoin .semi)
#guard noOffer (spoolProjection [.col 0,.col 1])
#guard noOffer {interleavedSeries with graph :=
  [.project [double] 0, .tableFunctionScan (.series 1 4097 1)]}

def relational : List Witness :=
  [membershipInput .semi, spoolJoin .inner, spoolProjection [.col 1], interleavedSeries,
   {id := "join.outer-to-inner", graph := leftNullRejectGraph},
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
   {id := "pred.pushdown-agg", graph :=
     [.filter (.gt (.col 0) (.lit 1)) 0,
      .aggregate {keys := [double], calls := [{fn := .count}]} 0, lhsNode]},
   {id := "pred.pushdown-window", graph :=
     [.filter (.eq (.col 0) (.lit 1)) 0,
      .window {partitionBy := [0], order := [{col := 1}], functions := [.rowNumber, .rank]} 0,
      lhsNode], roots := [0,1,0]},
   {id := "subq.exists-limit", graph :=
     [.correlate .semi eq02 (some 1) 1 0, .sort [{col := 0}] 0 none 1, lhsNode, rhsNode],
     roots := [0,1,0]},
   {id := "subq.count-gt-zero-to-exists", graph :=
     [.join .semi (.gt (.col 2) (.lit 0)) 1 0, .aggregate (globalGroup [.count]) 1,
      lhsNode, rhsNode], roots := [0,1,0]},
   {id := "subq.sj-table-pullout", graph := [.join .semi eq02 0 1, lhsNode, oneNode]},
   {id := "subq.uncorrelated-once", graph :=
     [.correlate .semi (.eq (.col 2) (.lit 1)) (some 1) 0 1, lhsNode, rhsNode],
     roots := [0,2,0]},
   {id := "subq.magic-decorrelate", graph :=
     [.correlate .semi eq02 (some 1) 0 1, lhsNode, rhsNode], roots := [0,2,0]},
   {id := "subq.corr-in-lateral", graph :=
     [.correlate .semi eq02 (some 1) 1 0,
      .filter (.gt (.col 1) (.lit 150)) 1, lhsNode, rhsNode]},
   {id := "subq.sj-materialization", graph :=
     [.join .semi eq02 0 1, lhsNode, lhsNode], roots := [0,2,0]},
   {id := "subq.in-to-exists", graph :=
     [.join .semi eq02 0 1, lhsNode, rhsNode], roots := [0,2,0]},
   {id := "subq.delim-elim", graph :=
     [.join .semi eq02 2 0, .join .semi (predSwapSides 2 2 eq02) 2 0,
      .union false 0 0, lhsNode, rhsNode], roots := [0,2,0]},
   {id := "subq.sj-loosescan", graph :=
     [.join .semi eq02 0 1, lhsNode, .values [.number] [[1],[1],[.null],[2]]]},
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
  [{id := "subq.count-gt-zero-to-exists", graph :=
     [.join .semi (.gt (.col 2) (.lit 0)) 1 0, .aggregate (globalGroup [.count]) 1,
      lhsNode, emptyNode]},
   {id := "subq.sj-table-pullout", graph :=
     [.join .semi eq02 0 1, lhsNode, .values pairSchema [[.null, 3]]]},
   {id := "subq.exists-limit", graph :=
     [.join .anti (.const true) 1 0, .sort [{col := 0}] 0 (some 1) 1, lhsNode, rhsNode]},
   {id := "subq.uncorrelated-once", graph :=
     [.correlate .anti (.eq (.col 2) (.lit 3)) none 0 1, lhsNode, rhsNode]},
   {id := "subq.magic-decorrelate", graph :=
     [.correlate .anti eq02 (some 2) 0 1, lhsNode, rhsNode]},
   {id := "join.outer-to-inner", graph := fullToRightGraph},
   {id := "join.outer-to-inner", graph := fullToInnerGraph},
   {id := "decorrelate.unnest", graph :=
     [.correlate .inner eq02 (some 1) 0 1, lhsNode, oneNode]},
   {id := "join.redundant-distinct", graph :=
     [.join .anti eq02 1 0, .union false 1 1, lhsNode, rhsNode]},
   {id := "pred.pushdown-join", graph :=
     [.filter (.gt (.col 0) (.lit 1)) 0,
      .correlate .anti eq02 (some 1) 0 1, lhsNode, rhsNode]}]

#guard additional.all checkWitness

#guard (filterThroughGrouping.match? (.gt (.col 0) (.lit 1))
  (.aggregate {keys := [.col 0], sets := some [[0], []], calls := [{fn := .count}]} 0)).isNone
#guard (filterThroughGrouping.match? (.gt (.col 1) (.lit 1))
  (.aggregate {keys := [.col 0], calls := [{fn := .count}]} 0)).isNone

#guard !checkWitness {id := "subq.sj-loosescan", graph :=
  [.join .semi eq02 0 1, lhsNode, rhsNode]}
#guard !checkWitness {id := "subq.delim-elim", graph :=
  [.join .semi eq02 2 0, .join .semi (predSwapSides 2 2 eq02) 2 0,
   .union false 1 1, lhsNode, rhsNode]}
#guard !checkWitness {id := "subq.magic-decorrelate", graph :=
  [.correlate .anti eq02 (some 0) 0 1, lhsNode, rhsNode]}
#guard !checkWitness {id := "subq.corr-in-lateral", graph :=
  [.correlate .semi eq02 (some 0) 1 0, .filter (.gt (.col 1) (.lit 150)) 1, lhsNode, rhsNode]}
#guard !checkWitness {id := "subq.uncorrelated-once", graph :=
  [.correlate .semi eq02 (some 1) 0 1, lhsNode, rhsNode]}
#guard !checkWitness {id := "subq.sj-table-pullout", graph :=
  [.join .semi eq02 0 1, lhsNode, rhsNode]}
#guard !checkWitness {id := "subq.count-gt-zero-to-exists", graph :=
  [.join .semi (.gt (.col 2) (.lit 0)) 1 0,
   .aggregate (globalGroup [.countExpr (.col 0)]) 1, lhsNode, rhsNode]}

private def rejectWindow (p : Pred) : Bool := Id.run do
  let input : Graph :=
    [.filter p 0, .window {partitionBy := [0], functions := [.rowNumber]} 0, lhsNode]
  let some plan := CertifiedPlan.check (fun _ => none) (.single input) | return false
  let some r := standardRules.find? (·.id == "pred.pushdown-window") | return false
  return (r.offer plan.val).all fun a => a.output.dag == plan.val.dag

#guard rejectWindow (.gt (.col 1) (.lit 0))
#guard rejectWindow (.eq (.col 2) (.lit 1))

private def limitedExists (p : Pred) (off fetch : Nat) : Bool := Id.run do
  let input : Graph :=
    [.join .semi p 1 0, .sort [{col := 0}] off (some fetch) 1, lhsNode, rhsNode]
  let some plan := CertifiedPlan.check (fun _ => none) (.single input) | return false
  let some r := standardRules.find? (·.id == "subq.exists-limit") | return false
  return (r.offer plan.val).all fun a => a.output.dag == plan.val.dag

#guard limitedExists eq02 0 1
#guard limitedExists (.const true) 0 0
#guard limitedExists (.const true) 1 1

private def duplicateSensitive : Graph :=
  [.join .inner eq02 1 0, .union false 1 1, lhsNode, rhsNode]

#guard Id.run do
  let some r := standardRules.find? (·.id == "join.redundant-distinct") | return false
  let some p := CertifiedPlan.check (fun _ => none) (.single duplicateSensitive) | return false
  return (r.offer p.val).all (fun a => a.output.dag == p.val.dag) &&
    eval Tests.db duplicateSensitive !=
      eval Tests.db [.join .inner eq02 1 0, .union true 1 1, lhsNode, rhsNode]

end SummonDB.Tests.Integration
