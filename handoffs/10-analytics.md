# 10 — Aggregation, windows, sorting and set operations

Own analytical logical transformations and their interaction with duplicate and ordering requirements.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 3 release](README.md#queue).

## Ownership

- `SummonDB/Rules/Aggregate/`
- `SummonDB/Rules/Window/`
- `SummonDB/Rules/Sort/`
- `SummonDB/Rules/SetOperation/`
- `SummonDB/Tests/Rules/Analytical/`

Read Rules/Aggregate/{Partial,Union}.lean, Rules/SetOperation/PushDown.lean and Semantics/{Aggregates,Windows,Ordering,Sets}.lean. Compare AggTwoPhase, DistinctTopK, InterestingOrders and WinFrameTopN.

Use 01’s semantics and 02’s keys, dependencies and ordering. Agree with 09 on aggregate-join interchange. Own transformations rooted at analytical operators. Send predicate-related evidence to 08 and physical requirements to 12.

## Implementation sequence

1. Generalize partial aggregation, eager grouping, filtered calls, distinct expansion and aggregate simplification. Preserve non-NULL counts and sums for AVG. Implement grouping sets and dependency-based key reduction.
2. Add sort removal and sharing, limit and offset composition, ordered append, Top-N pushdown, partition ranking, window fusion and redundant frame removal. Propagate ordering and tie requirements.
3. Implement set-operation flattening, distribution, duplicate elimination, empty cases and predicate movement. Distinguish bag subtraction and intersection from distinct variants.
4. Generate coordinated alternatives for shared aggregate inputs, partial rollups, join fan-out and common window specifications. Leave cross-query materialization selection to 11 and search to 07.

## Proof and regression gates

Prove aggregate state combination and grouping semantics including empty global groups. Establish exact order or the required weaker contract for every frame and sort rule. Prove output schema restoration.

Test all-NULL partitions, uneven partial sizes, repeated grouping sets, filtered distinct aggregates, ties at the fetch boundary, descending NULL order, ROWS versus RANGE, duplicated input roots and UNION ALL feeding multiple aggregate consumers.

## Build and return

Build the specific modules you change. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Rules.Aggregate.Union SummonDB.Rules.SetOperation.PushDown
lake build SummonDB.Tests.Rules.Analytical.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-10). Include the exported interface other workers can consume and every outstanding obligation.
