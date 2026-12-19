# 07 — Memoized alternatives and bounded search

Follow the [shared contract](shared.md) and reconcile [inventory section 07](../coverage.md#owner-07). Start independent audits now. Integration depends on 04 identity, 05 price and 06 candidates.

## Exclusive write scope

- `SummonDB/Search/`
- `SummonDB/Tests/Search/`

## Implementation sequence

1. Inspect Search/Exploration, Memo, Budget and Certificate. Record the exact scheduled-subsequence theorem and the states retained after each pass.
2. Extend the existing Path and state transition to finite alternative sets. Cache scores across successive frontiers under the full plan, requirements and cost context. Preserve ties and sharing-sensitive alternatives.
3. Add certified pruning and resumable work budgets. Track abandoned branches and retain a feasible incumbent. Prove exact minimality, bounded reachability and honest gap reporting. Give 00 small inputs for the oracle.

## Acceptance

Cover detours, tied scores, missing bounds, a zero optimum, repeated roots, exhausted width and a wider beam that loses. Report unique states, price calls and cache hits.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Search.Acceptance
git diff --check -- SummonDB/Search/ SummonDB/Tests/Search/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
