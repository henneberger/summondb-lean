# 07 — Memo, dynamic programming and bounded search

Evolve the existing DP engine into the single search implementation for exact and bounded optimization.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 2 release](README.md#queue).

## Ownership

- `SummonDB/Search/`
- `SummonDB/Tests/Search/`

Read Search/{DP,Exploration,Memo,Budget,Selection,DAG}.lean and the current Optimizer/Plan.lean guarantees. Inspect Verification/Exhaustive.lean as a small reference. Compare reference Memo and MaterializationSearch.

Use the interfaces from 04–06. Consume alternatives from 09, 11 and 12. Search must compile independently of concrete rule sets and cost formulas. Send public result and configuration changes to the coordinator.

## Implementation sequence

1. Specify a finite legal alternative space and its reachability relation. Extend the current memo with proved equivalence groups, required properties, delivered properties, dependency versions, sharing context and materialization decisions.
2. Implement cached exploration, property enforcement requests, incumbent reuse, greedy initialization, best-first scheduling, Pareto frontiers and branch and bound. Preserve alternatives with different downstream sharing effects.
3. Use one exploration kernel with explicit policy for width, depth, candidate, application and memory budgets. Model external cancellation by a resumable prefix. Retain the best feasible incumbent and expose explored counts, completeness and any certified bounds.
4. Prove sound selection, input fallback under feasibility, completeness of exact enumeration and minimal modeled cost. Require admissibility for pruning. Include unexplored and discarded branches when reporting a gap. Return unknown if evidence was lost.

## Proof and regression gates

Prove incumbent monotonicity for resumed prefixes of the same search. Avoid asserting monotonicity across unrelated beam widths. Define zero-optimum gap behavior. Preserve historical schedule-subsequence theorems on their original domain.

Test every small legal DAG against enumeration with the coordinator. Include duplicate states, ties, zero budget, infeasibility, a shared producer that defeats local minima and a temporarily more expensive path that wins later. Measure memo hit rate and expanded alternatives.

## Build and return

Create the test module below in your owned test directory.

```sh
lake build SummonSearch
lake build SummonDB.Tests.Search.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-07). Include the exported interface other workers can consume and every outstanding obligation.
