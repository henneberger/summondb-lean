# 11 — Reuse, decorrelation and recursive rewrites

Follow the [shared contract](shared.md) and reconcile [inventory section 11](../coverage.md#owner-11). Start independent audits now. Integration depends on 02 constraints, 04 compaction and 06 alternatives.

## Exclusive write scope

- `SummonDB/Rules/Decorrelation/`
- `SummonDB/Rules/Recursion/`
- `SummonDB/Rules/Materialization/`
- `SummonDB/Tests/Rules/Reuse/`

## Implementation sequence

1. Trace Rules/Materialization/Share and Recursion/ZeroLimit. Distinguish identical expressions from correlated occurrences and materialized snapshots.
2. Add guarded decorrelation, safe spool reuse and recursive simplifications with explicit binding maps, iteration bounds and duplicate semantics. Share reusable recursive lemmas with 14.
3. Send shared versus recomputed choices to 07. Include build, maintenance and consumer demand through 05. Preserve consumers outside the rewritten region.

## Acceptance

Exercise repeated outer bindings, empty inner results, zero depth, duplicate paths, stale views and two output roots with incompatible filters. Prove equality for each ordered output.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Rules.Reuse.Acceptance
git diff --check -- SummonDB/Rules/Decorrelation/ SummonDB/Rules/Recursion/ SummonDB/Rules/Materialization/ SummonDB/Tests/Rules/Reuse/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
