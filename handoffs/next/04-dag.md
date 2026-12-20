# 04 DAG identity, compaction and dependency reuse

Own the full area under the [shared contract](shared.md), including [inventory 04](../coverage.md#owner-04) with cross-cutting laws supporting every topic. Use ColumnPrune, Rewrite and 14-mat as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/DAG/`
- `SummonDB/Tests/GraphCore/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with DAG/Compaction/Roots, Prune, Dependencies/Edges, Identity/Targets, Traversal/Indexed, Replacement/Core and Equivalence. Existing trim and prune do not by themselves prove dense renumbering.

## Implementation and proof obligations

Implement a live-node translation for dense compaction. Rewrite relative inputs and all ordered roots consistently. Prove validity, output equality, preservation of repeated roots and stability on a second compaction.

Extend shared dependency and consumer reasoning to identify unaffected nodes beyond a common suffix. Give 02 and 06 a map and a transport law for cached values. Keep metadata and search imports out of DAG. Coordinate schema preservation with 02.

## Acceptance and measurement

Include no roots, repeated nonzero roots, shared descendants, a dead prefix, a bypassed root and invalid input. Compare tabulated outputs before and after each edit.

Report retained slots, remapped edges and visited nodes for a fan-out diamond and a deep chain. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.GraphCore.Acceptance
git diff --check -- SummonDB/DAG/ SummonDB/Tests/GraphCore/
```
