# 01 Semantic type preservation

Read the [shared contract](shared.md). Own Semantics/Typing/, Metadata/Schema/ including Inference.lean, Metadata/Schema.lean and Tests/Typing/. Coordinate any private helpers outside these paths with 00. Publish conformance first. 02 owns cache corollaries, 06 owns certified plans and 00 owns public imports and execution.

## Required theorem chain

Use IR/Types/Schema and the actual evaluator. Expose Table.Conforms rows s as rows.all s.accepts = true. Define DB.Conforms db sources by requiring every declared table to conform to its declared schema. Relate outputs to schemas positionally with List.Forall₂ Table.Conforms. Empty tables can conform to a nonempty schema. Keep the existing NULL policy.

1. Prove row width, indexed lookup, concatenation, NULL padding, projection and membership transport. Generalize successful Option mapM inference paired with runtime map. Reuse it for projections, window columns and roots. Share existing order and membership lemmas.
2. Prove Cell.type_sound, Expr.type_sound and project_sound for successful inference and accepted input rows. Cover collection element types, literal rejection, arithmetic and column bounds. Establish the predicate and aggregate premises needed by operators. Prove WindowFn.type_sound against WindowFn.run with conforming input and current row. Cover lag, lead, out-of-range defaults, frames and numeric or NULL aggregate results.
3. Prove DAG.Node.schema_sound by exhaustive cases on Node.schema and Node.exec. Assume DB.Conforms and alignment of every successfully inferred input with its table. Factor operator lemmas for grouping masks and empty groups, join padding and as-of joins, set multiplicities, collection expansion, sequence matching, repeatUnion and modifications. Induct over recursive accumulator and delta. Preserve exact widths for empty and padded outputs.
4. Instantiate DAG.Property (Option Schema) with Node.schema sources, requires equal to DB.Conforms against sources, and holds requiring conformance for each successful inference. Use Property.correct from Metadata/Properties/Core and the checkedSchemasFrom success equation. Do not introduce another graph traversal.
5. Prove both validation statements below. The single-output result is a corollary for the existing validator. Keep optimization exclusively multi-root. Hand 02 the property theorem and 06 the multi-root result.

```lean
theorem DAG.validate_sound (hdb : db.Conforms sources)
    (h : DAG.validate sources g = some s) :
    (DAG.eval db g).all s.accepts = true

theorem DAG.MultiRoot.validate_sound (hdb : db.Conforms sources)
    (h : m.validate sources = some ss) :
    List.Forall₂ Table.Conforms (m.eval db) ss
```

Treat the signatures as targets, with implicit parameters declared in context. If a case fails, reduce it to an executable counterexample and fix the inference contract or coordinate a semantic correction with 00. Avoid admitting extra assumptions that exclude a valid node.

## Acceptance

Build a Tests/Typing/Acceptance.lean suite exercising malformed declared data, unreferenced sources, invalid offsets, nullable arrays, duplicate roots in nontrivial order, shared producers, no roots and empty grouped inputs. Check the public theorem types and report all axiom sets.

```sh
lake build SummonDB.Tests.Typing.Acceptance
```
