# 09 Join reduction, propagation and join ordering

Own the full area under the [shared contract](shared.md), including [inventory 09](../coverage.md#owner-09) with 26 assigned topics. Use OuterToInner, JoinElim, JoinOrder and catalog 06-join and 07-order as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Rules/Join/`
- `SummonDB/Rules/JoinOrder/`
- `SummonDB/Tests/Rules/Join/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Rules/Join/Registry and Reduce, DAG/Equivalence/Consumers, Metadata/Lineage and predicate transport. Existing join.reduce handles selected cases.

## Implementation and proof obligations

Prove a new guarded reduction such as rejecting padded outer rows under a filter. Derive null rejection from local predicate semantics and preserve surviving row order. Include a predicate accepting NULL as a negative case.

Develop unique-side elimination, transitive filter placement and finite join-order alternatives. Restore column positions and discharge every live consumer observation. Keep bag-only permutations out of exact outputs until a context theorem closes the gap. Give 12 physical eligibility examples.

## Acceptance and measurement

Test NULL keys, many-to-many duplicates, padded outer output, self joins with distinct occurrences, a later LIMIT and shared build sides. Compare small alternative sets with 00.

Compare legal orders and rejected rearrangements on small chains and diamonds. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Rules.Join.Acceptance
git diff --check -- SummonDB/Rules/Join/ SummonDB/Rules/JoinOrder/ SummonDB/Tests/Rules/Join/
```
