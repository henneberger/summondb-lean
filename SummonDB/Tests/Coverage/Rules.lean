import SummonDB.Tests.Coverage.Reuse
import SummonDB.Tests.Coverage.Subquery
import SummonDB.Tests.Coverage.Analytical
import SummonDB.Tests.ArchitecturePipeline
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Integration
open DAG Rules.Join.Wave09

private def scalar (p : Pred) : Witness :=
  { id := "scalar.normalize", graph := [.filter p 0, lhsNode], roots := [0,1,0] }

private def named (id : String) (g : Graph) : Witness := {id, graph := g, roots := [0,1,0]}

private def c : Expr := .col 0

private def extraCases : List (String × Witness × String) :=
  [("pred.or-expansion", scalar (.or (.and (.gt c (.lit 1)) (.eq (.col 1) (.lit 1)))
      (.and (.gt c (.lit 1)) (.eq (.col 1) (.lit 5)))), "Factor a common conjunct in three-valued logic"),
   ("pred.nonnull-demand", named "access.values-filter"
      [.filter (.neg (.isNull c)) 0, .values [.number] [[1],[.null],[1]]],
      "Propagate a non-null restriction into VALUES retaining duplicate non-null rows"),
   ("proj.unused-cte", {id := "materialize.spool-inline", roots := [0,0], graph :=
      [.scan "live", .tableSpool 0, .scan "dead"]}, "Remove spool and its unreferenced source during compaction"),
   ("merge.cte-reuse", {id := "materialize.share", roots := [0,1,0], graph :=
     [.tableSpool 1, .tableSpool 0, lhsNode]}, "Share identical materialized CTEs across outputs"),
   ("subq.notin-antijoin", named "decorrelate.unnest"
      [.correlate .anti (.or eq02 (.or (.isNull c) (.isNull (.col 2)))) (some 1) 0 1, lhsNode, rhsNode],
      "Lower explicitly null-aware anti correlate with positive fetch"),
   ("pred.having-grouping-sets", named "pred.pushdown-agg"
     [.filter (.gt c (.lit 1)) 0,
      .aggregate {keys := [c, .col 1], sets := some [[0,1],[0],[0]], calls := [{fn := .count}]} 0, lhsNode],
     "HAVING on a key present in every grouping set"),
   ("expr.const-fold", scalar (.eq (.add (.lit 2) (.lit 3)) c), "Numeric literal addition"),
   ("expr.bool-simplify", scalar (.and (.const true) (.eq c (.lit 1))), "AND identity under SQL truth"),
   ("expr.null-simplify", named "scalar.nonnull-simplify"
     [.filter (.isNull c) 0, .filter (.gt c (.lit 0)) 0, lhsNode], "Non-null input after comparison"),
   ("expr.distinct-from-simplify", scalar (.notDistinct c (.lit .null)), "NULL-safe equality to IS NULL"),
   ("expr.contradiction", scalar (.and (.eq c (.lit 1)) (.eq c (.lit 2))), "Conflicting numeric equalities"),
   ("expr.redundant-pred", scalar (.and (.eq c (.lit 1)) (.eq c (.lit 1))), "Duplicate conjuncts"),
   ("expr.transitive-pred", scalar (.and (.eq c (.col 1)) (.eq (.col 1) (.lit 5))), "Column equivalence and literal propagation"),
   ("expr.range-merge", scalar (.and (.gt c (.lit 1)) (.gt c (.lit 3))), "Stronger strict lower bound"),
   ("expr.arith-simplify", scalar (.gt (.add c (.lit 1)) (.lit 5)), "Translate numeric comparisons"),
   ("expr.monotonic", scalar (.gt (.mul c (.lit 2)) (.lit 6)), "Positive scale preserves strict order"),
   ("pred.pullup", named "setop.factor-union"
     [.union false 0 1, .filter (.gt c (.lit 0)) 1, .filter (.gt c (.lit 0)) 0, lhsNode],
     "Common filter above duplicate elimination"),
   ("join.full-to-left", named "join.outer-to-inner" fullToLeftGraph, "Reject unmatched right rows"),
   ("join.semi-reduce", named "join.elim-outer-unique" uniqueInnerToSemiGraph, "Unique right side and left-only output"),
   ("join.elim-fk", named "join.elim-outer-unique" fkExactOneElimGraph, "Exact-one match certified on literal inputs"),
   ("subq.notexists-antijoin", named "decorrelate.unnest" [.correlate .anti eq02 (some 1) 0 1, lhsNode, rhsNode],
     "Positive fetch on anti correlate"),
   ("subq.lateral-decorrelate", named "decorrelate.unnest" [.correlate .inner eq02 none 0 1, lhsNode, rhsNode],
     "Unbounded lateral join"),
   ("subq.scalar-decorrelate", named "decorrelate.unnest" [.correlate (.left 2) eq02 (some 1) 0 1, lhsNode, oneNode],
     "Left correlate over a singleton")]

private def scheduledCases : List (String × String × String) :=
  orderingTopics ++ subqueryTopics ++ analyticalTopics ++ reuseTopics ++ [("expr.gc-substitute", "expr.gc-substitute",
    "Replace a recomputed scalar with a generated slot after checking projection lineage"),
   ("expr.cse", "expr.cse", "Compute repeated expressions once and restore output positions"),
   ("pred.pushdown-window", "pred.pushdown-window", "Filter on partition keys"),
   ("phys.distribution", "physical.exchange", "Remove redundant nested exchanges"),
   ("pred.pushdown-agg", "pred.pushdown-agg", "HAVING on computed grouping key"),
   ("stream.streamjoin-on-pushdown", "stream.streamjoin-on-pushdown", "Left input conjunct on inner join"),
   ("stream.left-join-redundant-outer-on-elim", "stream.left-join-redundant-outer-on-elim", "Eliminate duplicated left condition"),
   ("graph.edge-multiplicity-collapse", "graph.edge-multiplicity-collapse", "Repeated literal edges in distinct iteration"),
   ("pred.pushdown-join", "pred.pushdown-join", "Left filter through existence join"),
   ("pred.pushdown-cte", "pred.pushdown-cte", "Consumer filter through spool"),
   ("pred.pushdown-setop", "setop.filter-pushdown", "Ordered difference with duplicates removed"),
   ("pred.reorder", "filter.swap", "Exchange adjacent filters"),
   ("pred.join-derive", "join.transitive-filter", "Transfer constraints through equijoin"),
   ("proj.merge", "proj.compose", "Compose adjacent expression projections"),
   ("proj.late-mat", "proj.lift-above-sort", "Defer expression evaluation past slice"),
   ("join.outer-to-inner", "join.outer-to-inner", "Null rejecting filter"),
   ("join.cross-to-inner", "join.cross-to-inner", "Move filter into Cartesian join"),
   ("join.single-row-values", "join.single-row-values", "Inline singleton relation"),
   ("join.semijoin-idempotence", "join.semijoin-idempotence", "Repeated existence check"),
   ("join.elim-outer-unique", "join.elim-outer-unique", "Unused unique right side"),
   ("join.redundant-distinct", "join.redundant-distinct", "Remove right union deduplication under semi"),
   ("order.bushy", "order.bushy", "Associate inner joins without permuting rows"),
   ("order.outer-reorder", "order.outer-reorder", "Reorder nested existence joins"),
   ("subq.exists-semijoin", "decorrelate.unnest", "Lower positive-fetch semi correlate"),
   ("subq.exists-limit", "subq.exists-limit", "Remove ordering below positive fetch under existence"),
   ("merge.cte-inline", "materialize.spool-inline", "Inline read-only spool"),
   ("mat.subplan-reuse", "materialize.share", "Share identical scans"),
   ("agg.reuse", "aggregate.reuse", "Deduplicate repeated aggregate calls and restore columns"),
   ("agg.const-keys", "aggregate.const-keys", "Extract constant grouping key"),
   ("agg.function-rewrite", "aggregate.call-simplify", "Count non-null literal and simplify MIN"),
   ("setop.agg-pushdown", "aggregate.union-pushdown", "Partial aggregation on UNION ALL branches"),
   ("setop.distinct-absorption", "setop.distinct-absorption", "Outer union absorbs inner deduplication"),
   ("setop.to-filter", "setop.to-filter", "INTERSECT ALL of same-source filters"),
   ("setop.merge", "setop.factor-union", "Pull common projection above UNION ALL"),
   ("sort.key-reduce", "sort.key-reduce", "Remove repeated keys"),
   ("sort.limit-pushdown", "sort.limit-pushdown", "Bound UNION ALL children"),
   ("win.frame-optimize", "window.frame-optimize", "Simplify aggregate frame"),
   ("win.merge", "window.merge", "Combine compatible windows"),
   ("rec.unroll", "recursive.unroll-one", "Single iteration"),
   ("rec.pred-pushdown", "recursive.pred-pushdown", "Invariant filter on recursive input"),
   ("graph.redundant-label-check", "graph.redundant-label-check", "Repeated label test"),
   ("graph.filter-into-expand", "graph.seed-prune", "Push safe seed tests into bounded traversal"),
   ("phys.shuffle-union-pushdown", "phys.shuffle-union-pushdown", "Push exchange into unmatched UNION ALL child"),
   ("merge.setop-flatten", "merge.setop-flatten", "Reassociate right-nested UNION ALL in bounded steps"),
   ("proj.prune", "proj.prune", "Narrow projection through UNION ALL"),
   ("rec.cycle-elide", "rec.cycle-elide", "Check no revisits on literal bounded traversal"),
   ("proj.literal-lifting", "proj.literal-lifting", "Move constant output slots above a spool"),
   ("join.elim-self", "join.elim-self", "Unique non-null key self-join"),
   ("access.constraint-exclusion", "access.constraint-exclusion", "Filter literal union branches using certified value bounds"),
   ("expr.in-list", "expr.in-list", "Small literal semijoin to disjunction, including repeated NULLs"),
   ("expr.or-to-saop", "expr.or-to-saop", "OR of single-column equalities to existential membership against VALUES"),
   ("graph.limit-before-count", "graph.limit-before-count", "Hoist a constant projection above a bounded count threshold"),
   ("stream.eq-class-neq-dedup", "stream.eq-class-neq-dedup", "Drop duplicate negated equalities under sibling join equalities"),
   ("stream.join-state-prune", "stream.join-state-prune", "Narrow existence join inputs to referenced columns"),
   ("graph.optional-traverse-fuse", "graph.optional-traverse-fuse", "Fuse optional traversal across disjoint seed positions preserving padded rows"),
   ("stream.const-anti-join-count", "stream.const-anti-join-count", "Uncorrelated existence via global count"),
   ("mat.scan-reuse-union", "mat.scan-reuse-union", "Reuse narrowed projection under UNION ALL"),
   ("proj.expr-pushdown", "proj.expr-pushdown", "Precompute left-only join output"),
   ("graph.edge-bind-elide", "graph.edge-bind-elide", "Remove unused edge columns"),
   ("win.row-pattern-optimize", "win.row-pattern-optimize", "Single-test MATCH_RECOGNIZE becomes an ordered filter"),
   ("subq.unnest-uncollect", "subq.unnest-uncollect", "Eliminate singleton correlation from UNNEST with ordinality"),
   ("phys.asof-join", "phys.asof-join", "Descending correlated latest match with inner or null-padded result"),
   ("graph.bfs-depth-reuse", "graph.bfs-depth-reuse", "Reuse bounded distinct traversal"),
   ("access.prewhere-pushdown", "access.prewhere-split", "Stage conjunctive scan filters")]

def ruleCases : List (String × Witness × String) :=
  extraCases ++ scheduledCases.filterMap fun (topic, id, scope) =>
    (ArchitecturePipeline.allWitnesses.find? (·.id == id)).map fun w => (topic, w, scope)

#guard ruleCases.length == extraCases.length + scheduledCases.length
#guard (ruleCases.filter fun (_, w, _) => !checkWitness w).map Prod.fst == []
#guard ruleCases.all fun (topic, _, scope) => Verification.topics.contains topic && !scope.isEmpty

#guard checkWitness {id := "expr.cse", roots := [0,1,0], graph :=
  [.calc (.notDistinct c c) [double, c, double] 0, .values [.number] [[1],[.null],[1]]]}
#guard !checkWitness {id := "expr.cse", graph := [.project [c,c] 0, lhsNode]}
#guard !checkWitness {id := "expr.cse", graph := [.project [double,c] 0, lhsNode]}

#guard !checkWitness {id := "expr.or-to-saop", graph :=
  [.filter (.or (.eq c (.lit 1)) (.eq (.col 1) (.lit 2))) 0, lhsNode]}
#guard !checkWitness {id := "expr.in-list", graph :=
  [.join .anti eq02 0 1, lhsNode, .values [.number] [[1],[.null]]]}

end SummonDB.Tests.Integration
