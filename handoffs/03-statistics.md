# 03 — Statistics and cardinality estimation

Own statistical collection, validation, estimation and propagation over the shared DAG.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 1 release](README.md#queue).

## Ownership

- `SummonDB/Statistics/`
- `SummonDB/Tests/Statistics/`

Start with Statistics/{Distributions,Collection,Cardinality,Propagation,Selectivity}.lean. Review the two Statistics.lean files and the histogram, skew and join estimation code in Optimize/Cost.lean.

Use 02 for guarantees and 04 for occurrence identity. Publish estimates and certified intervals to 05 and 07. Request index observations from 12 and storage observations from 13. Use 05’s calibration interface for runtime feedback.

## Implementation sequence

1. Replace global column-position lookup with source, occurrence and output-column identity. Carry provenance, sampling method, freshness, widths, partitions and uncertainty. Retain existing defaults when evidence is absent.
2. Implement exact counts, non-NULL NDV, extrema, frequency maps, heavy hitters and skew. Add equi-width and equi-depth histograms, sketches, composite distributions, correlation, overlap and join fan-out.
3. Propagate estimates through every operator. Cover correlated predicates, outer joins, grouping sets, limits, recursive bounds, parameter distributions and shared inputs. Make each fallback explicit.
4. Integrate workload, sampling, index probes and runtime feedback. Check stale, contradictory or missing input. Bound output where certified facts permit it. Keep statistical dependencies separate from schema laws.

## Proof and regression gates

Prove exact collection against table semantics. Prove interval containment under stated premises and estimator arithmetic against its specification. State the distribution assumptions behind accuracy claims. Preserve the existing row-estimate independence from cost weights.

Test zero rows, all NULL, one hot key, disjoint keys, self-joins, correlated columns, inconsistent NDV, stale data and overflow-sized counts. Compare estimates against actual counts on deterministic fixtures and report error separately from proofs.

## Build and return

Create the test module below in your owned test directory.

```sh
lake build SummonStatistics
lake build SummonDB.Tests.Statistics.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-03). Include the exported interface other workers can consume and every outstanding obligation.
