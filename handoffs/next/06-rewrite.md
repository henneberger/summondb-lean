# 06 Certified alternatives and HEP scheduling

Own the full area under the [shared contract](shared.md), including [inventory 06](../coverage.md#owner-06) with 1 assigned topics. Use Passes, Batches and 18-cost/cost.proof as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Rewrite/`
- `SummonDB/Tests/Rewrite/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Rewrite/Contracts/Plan, Alternatives/Core, Registry/Core, Scheduling/HEP, Traversal and Proofs/Cached. Typed empties and per-target expansion already exist.

## Implementation and proof obligations

Add a certified HEP stopping report distinguishing a stable round from fuel exhaustion. Prove agreement with Registry.saturate for the same rounds and that stability implies unchanged scheduled output.

Develop dependency-aware reapplication using 04 and cached schemas from 02. Justify safe skips or retain the original scan. Extend reusable refinement and schema combinators for local families. Keep Rule.offer finite and preserve thenDo composition. Send counters to 00.

## Acceptance and measurement

Check false filters and UNKNOWN joins over typed inputs, grouped passes, a two-cycle, exhausted fuel, invalid replacements and a shared consumer. Prove a fixed-point report implies a stable round.

Measure matcher calls, attempted alternatives and actual changed nodes for repeated rounds. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Rewrite.Acceptance
git diff --check -- SummonDB/Rewrite/ SummonDB/Tests/Rewrite/
```
