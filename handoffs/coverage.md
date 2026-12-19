# Catalog ownership

[Dispatch guide](README.md)

These 509 assignments require separate implementation, proof, integration and regression [evidence](shared.md#return-to-the-coordinator).

## Owner 01

[01 — Relational semantics and types](01-semantics.md)

Cross-cutting work supporting every topic. Follow the proof and acceptance requirements in the assignment.


## Owner 02

[02 — Certified metadata and constraints](02-metadata.md)

1 topics

- `cost.metadata`

## Owner 03

[03 — Statistics and cardinality estimation](03-statistics.md)

6 topics

- `cost.extended-stats`
- `cost.feedback`
- `cost.histograms`
- `cost.index-dives`
- `cost.secondary-stats`
- `cost.support-functions`

## Owner 04

[04 — DAG infrastructure and sharing](04-dag.md)

Cross-cutting work supporting every topic. Follow the proof and acceptance requirements in the assignment.


## Owner 05

[05 — Resources and cost objectives](05-cost.md)

2 topics

- `cost.dop-feedback`
- `cost.memory-grant-feedback`

## Owner 06

[06 — Rewrite infrastructure and HEP](06-rewrite.md)

1 topics

- `cost.proof`

## Owner 07

[07 — Memo, dynamic programming and bounded search](07-search.md)

2 topics

- `cost.framework`
- `cost.plan-choice`

## Owner 08

[08 — Expression, predicate and projection optimization](08-scalar.md)

54 topics

- `expr.arith-simplify`
- `expr.bool-simplify`
- `expr.case-literal-lookup`
- `expr.case-simplify`
- `expr.cast-simplify`
- `expr.coalesce-into-case`
- `expr.coalesce-nonnull`
- `expr.const-fold`
- `expr.contradiction`
- `expr.cse`
- `expr.date-extract-range`
- `expr.decimal-reduce`
- `expr.distinct-from-simplify`
- `expr.func-to-subcolumn`
- `expr.gc-substitute`
- `expr.in-list`
- `expr.in-values-to-any`
- `expr.inverse-dict-lookup`
- `expr.is-bool-simplify`
- `expr.like-range`
- `expr.monotonic`
- `expr.null-simplify`
- `expr.or-to-saop`
- `expr.param-fold`
- `expr.range-merge`
- `expr.redundant-pred`
- `expr.sarg-sealing`
- `expr.spatial-index`
- `expr.transitive-pred`
- `pred.cte-join-filter-pushdown`
- `pred.having-grouping-sets`
- `pred.join-derive`
- `pred.nonnull-demand`
- `pred.or-expansion`
- `pred.pullup`
- `pred.pushdown-agg`
- `pred.pushdown-cte`
- `pred.pushdown-join`
- `pred.pushdown-project`
- `pred.pushdown-scan`
- `pred.pushdown-setop`
- `pred.pushdown-window`
- `pred.reorder`
- `pred.security-barrier`
- `proj.cached-properties`
- `proj.costed-placement`
- `proj.expr-pushdown`
- `proj.late-mat`
- `proj.literal-lifting`
- `proj.merge`
- `proj.nested-field-prune`
- `proj.prune`
- `proj.scan-cast-fn-pushdown`
- `proj.unused-cte`

## Owner 09

[09 — Join transformations and enumeration](09-joins.md)

26 topics

- `join.const-table`
- `join.cross-to-inner`
- `join.duplicate-insensitive`
- `join.elim-fk`
- `join.elim-outer-unique`
- `join.elim-self`
- `join.empty-prune`
- `join.full-to-left`
- `join.inner-unique`
- `join.outer-to-inner`
- `join.redundant-distinct`
- `join.self-join-to-aggregate`
- `join.semi-reduce`
- `join.semijoin-idempotence`
- `join.single-row-values`
- `join.skew-salt`
- `order.bushy`
- `order.cardinality`
- `order.companion-sets`
- `order.dp`
- `order.genetic`
- `order.graph-simplify`
- `order.greedy`
- `order.hints`
- `order.outer-reorder`
- `order.star-schema`

## Owner 10

[10 — Aggregation, windows, sorting and set operations](10-analytics.md)

64 topics

- `agg.auto-approx-rewrite`
- `agg.case-preaggregate`
- `agg.const-keys`
- `agg.distinct-join-components`
- `agg.distinct-reorder`
- `agg.distinct-shared-state`
- `agg.distinct-split`
- `agg.distinct-to-groupby`
- `agg.domain-restriction`
- `agg.eager`
- `agg.filter-extract`
- `agg.function-rewrite`
- `agg.fuse-functions`
- `agg.group-trim`
- `agg.groupby-elim`
- `agg.groupby-reduce`
- `agg.groupby-reorder`
- `agg.groupby-top-key`
- `agg.grouping-sets`
- `agg.grouping-sets-cascade`
- `agg.injective-key-elim`
- `agg.limited-distinct`
- `agg.measures`
- `agg.merge-stacked`
- `agg.minmax-index`
- `agg.percentile-fusion`
- `agg.pullup`
- `agg.reduce-functions`
- `agg.reuse`
- `agg.scalar-aggregate-merge`
- `agg.semi-cte-reuse`
- `agg.state-class-split`
- `agg.streaming`
- `agg.topn-pushdown`
- `agg.two-phase`
- `setop.agg-pushdown`
- `setop.distinct-absorption`
- `setop.intersect-except-join`
- `setop.join-distribute`
- `setop.merge`
- `setop.to-filter`
- `setop.union-distinct`
- `setop.union-streaming`
- `sort.elim`
- `sort.incremental`
- `sort.interesting-orders-fsm`
- `sort.key-reduce`
- `sort.limit-pushdown`
- `sort.local-sort-widen`
- `sort.order-preserving-variants`
- `sort.ordered-append`
- `sort.split-span-union`
- `sort.subquery-drop`
- `sort.topk-repartition-pushdown`
- `sort.topn`
- `win.frame-optimize`
- `win.join-pushdown`
- `win.merge`
- `win.prune`
- `win.row-number-virtual-column`
- `win.row-pattern-optimize`
- `win.sum-to-sum0`
- `win.to-agg`
- `win.topn`

## Owner 11

[11 — Decorrelation, recursion and shared computation](11-reuse.md)

66 topics

- `mat.batch-rollup`
- `mat.lattice-tiles`
- `mat.mv-rewrite`
- `mat.oppo-plan`
- `mat.optimized-plan-forcing`
- `mat.param-sink`
- `mat.parameterized-lookup-plan`
- `mat.partial`
- `mat.plan-cache`
- `mat.psp-multi-plan`
- `mat.residual-agg-factor`
- `mat.result-cache`
- `mat.scan-reuse-union`
- `mat.sink-coalesce`
- `mat.stream-semijoin`
- `mat.subplan-reuse`
- `merge.cte-inline`
- `merge.cte-reuse`
- `merge.setop-flatten`
- `merge.sql-function-inline`
- `merge.view`
- `rec.cycle-elide`
- `rec.direction`
- `rec.distinct`
- `rec.invariant-build-side`
- `rec.key-state-join`
- `rec.late-mat`
- `rec.magic-sets`
- `rec.ordered-queue`
- `rec.pred-pushdown`
- `rec.reach`
- `rec.schema-shape-reduce`
- `rec.semi-naive`
- `rec.unroll`
- `rec.using-key`
- `subq.any-all`
- `subq.batched-apply`
- `subq.cache`
- `subq.checked-output`
- `subq.coroutine`
- `subq.corr-in-lateral`
- `subq.correlate-topn-to-rank`
- `subq.cost-based-unnest`
- `subq.count-gt-zero-to-exists`
- `subq.delim-elim`
- `subq.exists-limit`
- `subq.exists-semijoin`
- `subq.hashed-subplan`
- `subq.in-to-exists`
- `subq.lateral-decorrelate`
- `subq.limit1-to-minmax`
- `subq.magic-decorrelate`
- `subq.mark-join`
- `subq.mat-vs-exists`
- `subq.notexists-antijoin`
- `subq.notin-antijoin`
- `subq.or-apply-multiplexer`
- `subq.scalar-decorrelate`
- `subq.sj-dupsweedout`
- `subq.sj-firstmatch`
- `subq.sj-loosescan`
- `subq.sj-materialization`
- `subq.sj-table-pullout`
- `subq.table-to-derived`
- `subq.uncorrelated-once`
- `subq.unnest-uncollect`

## Owner 12

[12 — Physical implementation and access paths](12-physical.md)

78 topics

- `access.agg-pushdown`
- `access.auto-transient-index`
- `access.bitmap`
- `access.composite-literal-probes`
- `access.constraint-exclusion`
- `access.custom-index-method`
- `access.deferred-seek`
- `access.derived-keys`
- `access.distance-index-scan`
- `access.dml-pushdown`
- `access.fulltext`
- `access.icp`
- `access.index-extensions`
- `access.index-only`
- `access.index-scan`
- `access.inverted-index-scan`
- `access.join-pushdown`
- `access.partial-index`
- `access.partition-prune`
- `access.prewhere-pushdown`
- `access.projection-rewrite`
- `access.remote-pushdown`
- `access.row-group-reorder`
- `access.sample`
- `access.search-index`
- `access.seek-scan`
- `access.skip-scan`
- `access.table-scan-redirection`
- `access.tid-scan`
- `access.topn-pushdown`
- `access.zigzag-join`
- `access.zonemap`
- `phys.adaptive`
- `phys.aqe-skew-split`
- `phys.asof-join`
- `phys.async-udf`
- `phys.batch-mode-rowstore`
- `phys.bka-mrr`
- `phys.bloom-autoindex`
- `phys.build-side`
- `phys.compressed-materialization`
- `phys.cooperative-scheduling`
- `phys.dataflow-dag-reorder`
- `phys.deadlock-breakup`
- `phys.distributed-lookup-join`
- `phys.distribution`
- `phys.dynamic-broadcast-leaf`
- `phys.factorized-rows`
- `phys.hash-join-buffering`
- `phys.hash-skew`
- `phys.inequality-join`
- `phys.interleaved-mstvf`
- `phys.join-algo`
- `phys.join-miss-unwind`
- `phys.lazy-final`
- `phys.locality-optimized-search`
- `phys.lookup-join`
- `phys.materialize-inner`
- `phys.memoize`
- `phys.memoize-antijoin`
- `phys.multiple-input`
- `phys.onepass-dml`
- `phys.output-requirements`
- `phys.parallel`
- `phys.partition-independent-exec`
- `phys.partitionwise`
- `phys.perfect-hash-agg`
- `phys.perfect-hash-join`
- `phys.right-semi-join`
- `phys.runtime-filter`
- `phys.secondary-engine`
- `phys.shuffle-coalesce`
- `phys.shuffle-local-read`
- `phys.shuffle-union-pushdown`
- `phys.spatial-join`
- `phys.spool-deadlock-guard`
- `phys.stats-range-partitioning`
- `phys.vectorize`

## Owner 13

[13 — Columnar and storage optimization](13-storage.md)

94 topics

- `col.adaptive-cracking`
- `col.adaptive-dop`
- `col.adaptive-scan-ramp`
- `col.agg-breadth-first-pruning`
- `col.agg-runtime-filter`
- `col.agg-table-elim`
- `col.and-restriction-pushdown`
- `col.ann-result-cache`
- `col.array-dict-grouper`
- `col.bit-sliced-range`
- `col.bitmap-index`
- `col.bitpacked-simd`
- `col.bkd-range-skip`
- `col.blockloader-expr-pushdown`
- `col.bloom-skip`
- `col.candidate-list-algebra`
- `col.clp-log-compression`
- `col.cluster-group-prune`
- `col.colocated-shard`
- `col.count-inclusion-exclusion`
- `col.date-trunc-query-tags`
- `col.deferred-search-verify`
- `col.delete-vector-push`
- `col.dict-agg`
- `col.dict-filter`
- `col.dict-join`
- `col.dict-text-index`
- `col.direct-text-index-read`
- `col.esql-sampled-stats`
- `col.filter-decompose-expr`
- `col.fk-oid-join-index`
- `col.for-const-fold`
- `col.front-coded-dict`
- `col.fsst-term-dict-filter`
- `col.fst-prefix-skip`
- `col.fts-mvcc-segments`
- `col.global-dict`
- `col.global-late-mat`
- `col.h3-geospatial-index`
- `col.index-only-predicate`
- `col.index-or-docvalues-choice`
- `col.index-sort-early-term`
- `col.inverted-index-distinct`
- `col.inverted-skip`
- `col.io-coalesce`
- `col.join-filter-correlate`
- `col.json-regex-coalesce`
- `col.late-decode`
- `col.lookup-reverse-pullup`
- `col.lucene-bulk-lookup`
- `col.metadata-agg`
- `col.min-competitive-topn`
- `col.mitosis-mergetable`
- `col.monomorphic-specialize`
- `col.or-dfa-acceptor-fusion`
- `col.order-index`
- `col.packed-template-dict`
- `col.page-index-prune`
- `col.part-filter-miss-cache`
- `col.partitioned-valueset-semijoin`
- `col.pk-short-circuit`
- `col.pre-eval-group-rewrite`
- `col.prewhere-stage`
- `col.projection-chain`
- `col.quantized-vector-rescore`
- `col.query-condition-cache`
- `col.recent-rows-block`
- `col.rle-exec`
- `col.rollup-rewrite`
- `col.segment-topn-prune`
- `col.shard-segment-prune`
- `col.short-circuit-agg`
- `col.simd-teddy-multipath`
- `col.sort-key-prefix`
- `col.sparsity-metadata-count`
- `col.star-tree`
- `col.streaming-preagg`
- `col.strimps`
- `col.striped-ef-token-filter`
- `col.subcolumn-prune`
- `col.synthetic-source`
- `col.tablet-query-cache`
- `col.term-dict-facet-pushdown`
- `col.text-match-merge`
- `col.time-bucket-counts`
- `col.topn-early-term`
- `col.topn-metric-first`
- `col.topn-prefilter`
- `col.topn-runtime-filter`
- `col.tsdb-post-agg-dim-extract`
- `col.vector-ann-filter`
- `col.virtual-column-pushdown`
- `col.vkey-join`
- `col.window-skew-split`

## Owner 14

[14 — Graph specialization through relational operators](14-graph.md)

42 topics

- `graph.anchor`
- `graph.anonymous-chain-fuse`
- `graph.bfs-depth-reuse`
- `graph.cartesian-index-seek`
- `graph.cartesian-to-join`
- `graph.collect-distinct`
- `graph.count-store`
- `graph.cypher-to-sql`
- `graph.degree-lookup`
- `graph.delta-mxm`
- `graph.eager`
- `graph.edge-bind-elide`
- `graph.edge-multiplicity-collapse`
- `graph.expand-into`
- `graph.expand-order`
- `graph.filter-into-expand`
- `graph.id-seek`
- `graph.into-vs-all-heuristic`
- `graph.label-infer`
- `graph.label-scan-join`
- `graph.limit-before-count`
- `graph.matrix-traverse`
- `graph.merge-specialize`
- `graph.multi-label-scan`
- `graph.optional-elim`
- `graph.optional-traverse-fuse`
- `graph.or-leaf`
- `graph.ordered`
- `graph.path-mat-elide`
- `graph.qpp-boundary-predicates`
- `graph.qpp-to-varexpand`
- `graph.redundant-label-check`
- `graph.rel-uniqueness`
- `graph.selective-path-nfa`
- `graph.shortest-fixed-length`
- `graph.shortest-path`
- `graph.split-trail`
- `graph.triadic`
- `graph.tx-batching`
- `graph.undirected-union`
- `graph.varlen-anchor-promotion`
- `graph.varlength-prune`

## Owner 15

[15 — Streaming and incremental execution](15-stream.md)

73 topics

- `stream.anti-join-zero-count`
- `stream.append-only-promotion`
- `stream.arrangement-aware-delta`
- `stream.async-lookup`
- `stream.changelog-infer`
- `stream.changelog-normalize-pushdown`
- `stream.child-array-agg-rollup`
- `stream.const-anti-join-count`
- `stream.dag-filter-relax-cse`
- `stream.dag-subjoin-cse`
- `stream.dedup`
- `stream.dedup-append-fast`
- `stream.derived-distinct-flatten`
- `stream.distinct-on-dedup`
- `stream.distinct-topn-upsert-agg`
- `stream.duplicate-changes`
- `stream.early-late-fire`
- `stream.eq-class-neq-dedup`
- `stream.equi-join-first-order`
- `stream.filtered-agg-pushdown`
- `stream.fk-join-and-upsert-align`
- `stream.incremental`
- `stream.interval-join-convert`
- `stream.interval-join-time-bound`
- `stream.join-state-layout`
- `stream.join-state-prune`
- `stream.left-join-redundant-outer-on-elim`
- `stream.local-global`
- `stream.minibatch`
- `stream.monotonic-agg-collapse`
- `stream.multi-join`
- `stream.multi-query-dag-fusion`
- `stream.ndu-resolve`
- `stream.nondet-time-rewrite`
- `stream.noop-update-filter`
- `stream.or-join-to-union`
- `stream.param-sink-lift`
- `stream.project-join-fusion`
- `stream.same-param-eq-transitivity`
- `stream.self-join-edge-pred-simplify`
- `stream.signed-union-cancel`
- `stream.skew-agg-split`
- `stream.skew-join-split`
- `stream.skew-salted-agg`
- `stream.skew-salted-distinct`
- `stream.skew-salted-join`
- `stream.skew-salted-minibatch`
- `stream.split-distinct`
- `stream.stat-distinct-strategy`
- `stream.stat-hybrid-rollup`
- `stream.stat-join-order`
- `stream.stat-join-ttl`
- `stream.stat-mat-cut`
- `stream.stat-preagg-lookup`
- `stream.stat-window-topn`
- `stream.state-ttl`
- `stream.streamjoin-on-pushdown`
- `stream.subplan-reuse`
- `stream.subq-stream-lower`
- `stream.temporal-join`
- `stream.temporal-sort`
- `stream.temporal-versioned-join`
- `stream.threshold-elision`
- `stream.topn`
- `stream.union-all-pre-agg`
- `stream.union-distinct-dedup`
- `stream.upsert-key`
- `stream.vdbe-compiled-ivm`
- `stream.watermark-pushdown`
- `stream.window-agg`
- `stream.window-join`
- `stream.window-tvf-fusion`
- `stream.window-tvf-pane-share`
