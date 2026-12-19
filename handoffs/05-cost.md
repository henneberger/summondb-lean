# 05 — Resources and cost objectives

Own every operator price, resource dimension, aggregation rule and objective used to compare alternatives.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 2 release](README.md#queue).

## Ownership

- `SummonDB/Cost/`
- `SummonDB/Tests/Resources/`

Read Cost/{Resources,Model,Objectives}.lean and Cost/Operators/. Inspect reference Factorization/Cost.lean, Optimize/Cost.lean and PhysicalProperties.lean.

Consume 03’s statistics and 04’s sharing information. Publish price and bound contracts through the coordinator to 07 and 12. Agent 15 supplies state behavior and 13 supplies storage counters. Keep resource pricing here.

## Implementation sequence

1. Extend Weights and Estimate with CPU, sequential and random I/O, memory, spill, bytes moved, serialization, startup, latency, materialization and maintenance. Establish units, exact arithmetic and rounding policies.
2. Implement one local formula per logical or physical operation. Model build and probe work separately and account for parallel startup, exchange and spill thresholds. Preserve compatibility with the existing scalar score.
3. Aggregate additive work, peak live memory and critical path latency with their correct composition laws. Charge a shared build once, each reader separately and duplicated builds independently. Model amortized workloads and maintenance.
4. Implement constrained, weighted and Pareto objectives, memory grants, parallelism feedback and lower bounds. Expose the conditions under which pruning is admissible and retain incomparable alternatives.

## Proof and regression gates

Prove accounting against specified operation counts, resource nonnegativity, conditional monotonicity, objective ordering and lower-bound admissibility. Relate cost propagation to Statistics.Cardinality. Keep hardware timing conditional on calibration.

Test a shared diamond versus two selective copies, constrained memory forcing spill, concurrent branches, high startup with small fetch, zero-cost plans, ties and extreme weights. Include a case where a locally cheaper implementation loses globally.

## Build and return

Create the test module below in your owned test directory.

```sh
lake build SummonCost
lake build SummonDB.Tests.Resources.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-05). Include the exported interface other workers can consume and every outstanding obligation.
