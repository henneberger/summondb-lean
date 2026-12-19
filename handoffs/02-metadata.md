# 02 — Certified metadata and constraints

Make guaranteed facts available to every rule and planner through one derivation framework.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 1 release](README.md#queue).

## Ownership

- `SummonDB/Metadata/`
- `SummonDB/Tests/Metadata/`

Read Metadata/{Properties,Derivation,Schema}.lean and DAG/Traversal.lean. Compare CandidateKeys, PlanProperties, InterestingOrders and PhysicalProperties in the reference optimizer.

Consume 01’s schema and observation laws and 04’s IDs. Publish facts to 03, 06, 08–12. Keep estimated dependencies and selectivities with 03. The coordinator connects metadata to optimizer entry points.

## Implementation sequence

1. Extend the existing Property and derive_related machinery. Specify explicit database assumptions for primary keys, composite foreign keys, uniqueness, CHECK predicates and declared nullability.
2. Derive output schemas, occurrence-aware lineage, candidate keys, functional dependency closure, constants, ranges, equality classes, uniqueness and cardinality bounds. Handle unknown facts conservatively.
3. Transfer ordering, partitioning and distribution through projection, filtering, joins, exchanges, grouping, windows and set operations. Preserve distinctions between unique rows and nullable unique keys.
4. Derive demand across all consumers. Recompute affected properties after certified graph edits using 04’s invalidation interface. Provide small proof-producing queries for rule authors.

## Proof and regression gates

Prove each transfer against evaluation under its precise assumptions and lift it through the DAG. Prove incremental derivation agrees with a fresh traversal. Demonstrate that estimated statistics cannot establish a guaranteed key.

Test self-joins, projections that drop part of a key, duplicate-preserving unions, outer-join null extension, empty tables, partial foreign keys, nullable uniqueness and conflicting ordering demands. Include a diamond where only one branch loses a key.

## Build and return

Create the test module below in your owned test directory.

```sh
lake build SummonMetadata
lake build SummonDB.Tests.Metadata.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-02). Include the exported interface other workers can consume and every outstanding obligation.
