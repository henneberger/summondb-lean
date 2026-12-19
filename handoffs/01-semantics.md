# 01 — Relational semantics and types

Own the meaning of every scalar and relational operation. Extend the current closed types and evaluators while keeping every downstream proof tied to a single denotation.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 1 release](README.md#queue).

## Ownership

- `SummonDB/IR/`
- `SummonDB/Semantics/`
- `SummonDB/Tests/Semantics/`

Start with IR/Types/Row.lean, IR/Types/Schema.lean, IR/Relational/Node.lean and Semantics/{Values,Nulls,Evaluation,Joins,Windows}.lean. Inspect the reference IR/Bag, Null and Equivalence modules for edge cases.

Coordinate changes to constructors with 04 and all exhaustive matches through the coordinator. Send schema laws to 02, expression laws to 08 and aggregate laws to 10. The coordinator owns the IR umbrella and graph-level observation adapters.

## Implementation sequence

1. Audit the existing 23 node constructors, arguments and result shapes. Identify restricted semantics for correlation, iteration, matching, updates and table functions. Define the supported fragment for each in executable checks.
2. Specify exact numeric conversion, decimal scale, invalid casts, division, temporal comparisons, collation and nested values. Distinguish invalid references from SQL NULL. Preserve the distinction between unknown and false through negation and filtering.
3. Complete aggregate empty-input behavior, filtered and ordered calls, grouping sets, tie handling, partitioning and window frames. Share the same expression semantics across every operator.
4. Define reusable equivalence and refinement laws for exact sequences, bags, sets, order modulo ties and explicit assumptions. Prove which consumers preserve each relation.

## Proof and regression gates

Provide compositional proofs for casts, NULL logic and operator observations. Preserve exact equality for any consumer observing input order. Demonstrate why a bag proof alone cannot discharge an order-sensitive pass.

Test NULL times zero, self-comparison, duplicate NULL keys, empty outer sides, nonempty zero-column relations, empty global aggregates, tied rank boundaries, invalid offsets and duplicate updates. Check overlapping frames and termination of bounded recursion.

## Build and return

Create the test module below in your owned test directory.

```sh
lake build SummonIR SummonSemantics
lake build SummonDB.Tests.Semantics.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-01). Include the exported interface other workers can consume and every outstanding obligation.
