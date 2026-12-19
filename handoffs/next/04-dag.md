# 04 — DAG compaction and incremental caches

Follow the [shared contract](shared.md) and reconcile [inventory section 04](../coverage.md#owner-04). Start independent audits now. Integration depends on Phase 0.

## Exclusive write scope

- `SummonDB/DAG/`
- `SummonDB/Tests/GraphCore/`

## Implementation sequence

1. Inspect DAG/MultiRoot, Replacement, Reachability and Traversal. Identify repeated suffix lookups and the mapping between offsets and stable node IDs.
2. Compact unreachable slots with one certified translation for all input references and requested roots. Prove validity, output equality, root multiplicity and stability under repeated compaction.
3. Provide 06 and 07 with dependency invalidation and a keyed cache interface. Prove unchanged nodes retain valid cached results after edits. Measure work on wide fan-out and deep chains.

## Acceptance

Include no roots, repeated nonzero roots, shared descendants, a dead prefix, a bypassed root and invalid input. Compare tabulated outputs before and after each edit.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.GraphCore.Acceptance
git diff --check -- SummonDB/DAG/ SummonDB/Tests/GraphCore/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
