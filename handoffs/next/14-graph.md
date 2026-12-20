# 14 Relational graph specialization

Own the full area under the [shared contract](shared.md), including [inventory 14](../coverage.md#owner-14) with 42 assigned topics. Use ReachDirection, ReachExists, GraphExpandOpt and 16-graph as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Rules/Graph/`
- `SummonDB/Tests/Graph/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Rules/Graph/Reachability and Rules/Recursion/Registry. recursive.impossible is registered. Share general iteration with 11 and predicate laws with 08.

## Implementation and proof obligations

Derive a guarded seed or transition pruning result on repeatUnion. Prove the seed, iteration count, duplicate policy and ordered frontier are preserved by induction. Include a counterexample for pruning a path that can later qualify.

Use canonical cached facts where sufficient and request additional transfer facts from 02. Add bounded expansion reuse and anchor specialization. Keep recursive applications relational. Expose a separate fragment to 00 without editing 11’s registry. Give 03 fan-out fixtures.

## Acceptance and measurement

Test cycles, self loops, disconnected components, duplicate edges, zero depth, NULL keys and one seed shared across outputs. Compare each finite depth with direct evaluation.

Count frontier rows and eligible expansions by depth on cyclic and disconnected inputs. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Graph.Acceptance
git diff --check -- SummonDB/Rules/Graph/ SummonDB/Tests/Graph/
```
