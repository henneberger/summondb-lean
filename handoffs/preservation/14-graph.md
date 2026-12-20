# 14 Relational graph specialization

Follow the [shared contract](shared.md) and own all 42 [assigned topics](../coverage.md#owner-14). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Rules/Graph/
- Tests/Graph/

## First milestone

Audit Anchor, BoundedReuse, Pruning and Registry against the catalog semantics. Distinguish frontier reuse from path enumeration. Prove exact ordered results for one guarded seed or transition specialization through repeatUnion.

## Implementation and proof obligations

Extend anchor selection, label elimination, expansion pruning, bounded reuse and direction choices through relational operators. Track edge multiplicity, NULLs, iteration bounds and seed identity. A direction change requires an order proof when encounter order is observable. Identify missing path-history or shortest-path semantics explicitly.

## Interfaces

Use 11 recursion laws and 08 predicate facts. Check overlap with existing recursive.empty-seed and recursive.unroll-one before proposing any graph registration. Share equivalent implementations. Give 03 fan-out data and 00 distinct witnesses.

## Acceptance and measurement

Compare each finite depth on self loops, cycles, duplicate edges, disconnected seeds and a shared root. Include a path rejected early that would qualify later. Measure eligible edges, frontier sizes and reused expansions.

```sh
lake build SummonDB.Tests.Graph.Acceptance
```
