# 11 Reuse, decorrelation and recursive simplification

Own the full area under the [shared contract](shared.md), including [inventory 11](../coverage.md#owner-11) with 66 assigned topics. Use CountDecorrelate, MagicSets, RecPushdown and 14-mat as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Rules/Decorrelation/`
- `SummonDB/Rules/Recursion/`
- `SummonDB/Rules/Materialization/`
- `SummonDB/Tests/Rules/Reuse/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Rules/Materialization/Share and Registry, Recursion/ZeroLimit and Registry. Existing materialize.share and recursive.zero already have witnesses. 14 owns graph-specific cases.

## Implementation and proof obligations

Generalize sharing across equivalent producers after reference remapping or prove a guarded decorrelation. Preserve binding scope and explain why repeated occurrences remain distinct when required.

Extend spool reuse, snapshot validity, correlation elimination and generic iteration laws. Compare shared versus recomputed alternatives via the common candidate path. Supply 14 with seed and iteration facts and 05 with demand examples. Preserve unrelated consumers.

## Acceptance and measurement

Exercise repeated outer bindings, empty inner results, zero depth, duplicate paths, stale views and two output roots with incompatible filters. Prove equality for each ordered output.

Measure shared instructions, reuse counts, recomputation and retained outputs. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Rules.Reuse.Acceptance
git diff --check -- SummonDB/Rules/Decorrelation/ SummonDB/Rules/Recursion/ SummonDB/Rules/Materialization/ SummonDB/Tests/Rules/Reuse/
```
