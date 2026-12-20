# 07 Memo search, pruning and budgets

Own the full area under the [shared contract](shared.md), including [inventory 07](../coverage.md#owner-07) with 2 assigned topics. Use Memo, InterestingOrders and 18-cost as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Search/`
- `SummonDB/Tests/Search/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Search/Exploration/Alternatives, Exploration/Kernel, Memo/Key, Pruning/Partition and Certificate/Metrics. Use DP.Reaches and DP.choose. DP.solve and Path are legacy verification code.

## Implementation and proof obligations

Prove finite-choice coverage and complete-cost agreement for a sufficient beam width, strengthening existing results where needed. Add a resumable budget to the same kernel with a theorem relating resumed and uninterrupted exploration.

Track discarded and pending branches. Prove admissible pruning, feasible incumbent, bound validity and honest gaps including zero optima. Maintain deterministic ties and memo identity. Accept abstract scores from 00 without importing Cost, Physical or Rules. Supply oracle cases.

## Acceptance and measurement

Cover detours, tied scores, missing bounds, a zero optimum, repeated roots, exhausted width and a wider beam that loses. Report unique states, price calls and cache hits.

Compare unique frontiers, generated candidates, memo hits, score calls and retained prices. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Search.Acceptance
git diff --check -- SummonDB/Search/ SummonDB/Tests/Search/
```
