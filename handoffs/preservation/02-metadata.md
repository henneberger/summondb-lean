# 02 Certified analysis and cache validity

Follow the [shared contract](shared.md) and own the [assigned topic](../coverage.md#owner-02). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Metadata/Cache/
- Metadata/Properties/
- Metadata/Constraints/
- Metadata/Lineage/
- Metadata/Cardinality/
- Tests/Metadata/

## First milestone

Use Analysis.lookup_eq and the schema property from 01 to prove Analysis.lookup_schema_sound. A successful cached schema at any node must describe its evaluated table given DB.Conforms. Keep unconditional lookup_sound available for existing facts.

## Implementation and proof obligations

Check Cache/Constrained, Properties/Fused, Keys, MatchBounds, Equivalence and NonNull against the actual source premises. Prove projection remapping, join weakening under null extension and grouping key preservation where valid. Expose one fact lookup per consumer. Prove refresh agreement after insertion, replacement and compaction, including shifted indices and shared descendants.

## Interfaces

01 owns Metadata/Schema and conformance. Publish facts for 08, 09 and 10 with premises explicit. Give 06 a cached validation equivalence. Do not authorize an unconditional transformation from a user declaration alone.

## Acceptance and measurement

Compare cached and fresh facts for a shared diamond, duplicate nullable keys, an outer join with missing matches and a stale declaration. Measure nodes recomputed after one leaf edit.

```sh
lake build SummonDB.Tests.Metadata.Acceptance
```
