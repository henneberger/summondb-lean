# 02 Certified facts and incremental analysis

Own the full area under the [shared contract](shared.md), including [inventory 02](../coverage.md#owner-02) with 1 assigned topics. Use CandidateKeys and 18-cost/cost.metadata as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Metadata/`
- `SummonDB/Tests/Metadata/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Metadata/Cache/Plan, Cache/Refresh, Properties/Core, Schema/Inference, Constraints/Empty and Lineage/Projection. Analysis already fuses schema, row bound, width, predicate and duplicate facts.

## Implementation and proof obligations

Derive a sound projected key or non-null property from local operators and give a consumer a lookup theorem. Separate unconditional derivations from supplied constraints with explicit DB hypotheses.

Extend the same transfer infrastructure to equality classes, functional dependencies and match bounds. Preserve Analysis.refresh_eq, lookup_sound and existing clients. Provide 09 with multiplicity evidence and 06 with schema transport. Avoid a second full traversal.

## Acceptance and measurement

Cover nullable keys, conflicting constraints, missing sources, two consumers with different projections and an empty but typed relation. Compare combined and independent transfer counts.

Compare refresh and rebuild on changed prefixes and shared suffixes, recording derived entries. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Metadata.Acceptance
git diff --check -- SummonDB/Metadata/ SummonDB/Tests/Metadata/
```
