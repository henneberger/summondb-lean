# 12 — Physical implementation and access paths

Own physical implementation alternatives and access-path selection evidence. Preserve the closed relational operator set.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 3 release](README.md#queue).

## Ownership

- `SummonDB/Physical/`
- `SummonDB/Rules/Physical/`
- `SummonDB/Rules/Access/`
- `SummonDB/Tests/Physical/`

Read Semantics/{Joins,Ordering,Aggregates}.lean and Cost/Operators/Relational.lean. Inspect the reference PhysicalProperties, PhysicalDesign, IR/Access and Materialize/PhysicalSearch. Create Physical/Join.lean as the first implementation module.

Use 01’s refinement contract, 02’s delivered properties, 05’s prices and 07’s selection engine. Publish a scan and residual interface to 13 and supply access measurements to 03. Keep the coordinator responsible for planner assembly.

## Implementation sequence

1. Prove nested-loop, hash, merge and index-lookup implementations against eligible join kinds. Track key semantics, duplicate buckets, residuals, unmatched rows, order restoration and spill behavior.
2. Implement scan alternatives including sequential, index, covering and bitmap access. Require verified index invariants, freshness and residual evaluation. Expose eligible probe counts and ordering.
3. Build hash and ordered aggregation, external sort, bounded heaps, partitioning, distribution exchange and parallel alternatives. State which memory, order and distribution requirements each satisfies.
4. Return candidates with proofs, resource counters and capability requirements. Provide legal fallbacks when an access structure or backend law is unavailable. Delegate storage internals to 13.

## Proof and regression gates

Prove logical refinement for each supported algorithm and eligibility condition. Check proof obligations against the actual candidate used by planning. Prove the observable order when required.

Test repeated build keys, NULL keys, collisions, empty outer sides, descending order, residual predicates, memory pressure, missing indexes and a shared build. Cross-check results against logical execution and report measured operation counts.

## Build and return

Build the specific modules you change. Confirm the coordinator registered your new directory in Lake before starting. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Physical.Join
lake build SummonDB.Tests.Physical.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-12). Include the exported interface other workers can consume and every outstanding obligation.
