# 14 — Graph specialization through relational operators

Implement graph-oriented optimizations that can be justified by relational schemas, joins and iteration.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 4 release](README.md#queue).

## Ownership

- `SummonDB/Rules/Graph/`
- `SummonDB/Tests/Graph/`

Inspect reference GraphExpandOpt, GraphLabelOpt, ReachDirection, RecTrailReduce, ShortestPath and IR/GraphRelational. Create Rules/Graph/Reachability.lean as the first rule module under the existing Rules target.

Use 11’s recursion, 09’s joins, 02’s constraints and 03’s fan-out estimates. Request missing primitives through the coordinator. Keep the IR free of graph-pattern ASTs and domain-specific logical nodes.

## Implementation sequence

1. Relate graph identity, labels, endpoints, edge direction and path multiplicity to explicit relational columns and constraints. Identify the legal relational fragment for every graph ID.
2. Implement endpoint restriction, orientation choices, expansion reduction, label and schema pruning, reachability, early existence checks and path-state minimization.
3. Specialize repeated expansion, shortest-path and traversal variants only with precise path semantics, stopping conditions and result observation. Feed alternatives into the existing optimizer.
4. Use certified metadata for legality and estimates for ranking. For unsupported graph behavior, record the smallest missing semantic premise and a counterexample. Give generic improvements to 09 or 11.

## Proof and regression gates

Prove relational equivalence and preserve path identity, direction, multiplicities and terminability. A reachability proof does not establish path-count equivalence. Require explicit assumptions for shortest-path early exit.

Test parallel edges, self-loops, cycles, zero-length paths, disconnected components, reversed direction, ties, repeated endpoints and multiple consumers of one expansion. Compare direct relational execution across small enumerated graphs.

## Build and return

Build the specific modules you change. Use the existing SummonRules target. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Rules.Graph.Reachability
lake build SummonDB.Tests.Graph.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-14). Include the exported interface other workers can consume and every outstanding obligation.
