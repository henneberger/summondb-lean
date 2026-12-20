# Pending rule coverage tests

These 173 files were moved out of `SummonDB/Tests/Coverage/Rules/`
because they do not compile against the current API. Because they sit
outside the `SummonTests` glob (`SummonDB.Tests.+`), `lake build` no
longer builds them. The full list is in `Coverage/Rules/PENDING.txt`.

Common causes: API drift (`Expansion.run`/`preserves`/`ext`, `Frame.sliced`,
`Rule.focus`, `Node.eval`, `MultiRoot.step`/`toGraph`, `Registry.create`,
storage helpers like `Query.hitIds`, `Posting.ids`, `BloomSegment.ofRows`),
missing `sound`/`regression` declarations, and `#eval`/`#guard` on private
definitions. `GraphCollectDistinct` and `MergeSqlFunctionInline` crash Lean
with exit code 139, likely a stack overflow.

To restore a test, fix it so that it compiles with no `sorry` and no
`native_decide` and genuinely exercises `Optimizer.optimize` + `r.execute`.
Then `git mv` it back to `SummonDB/Tests/Coverage/Rules/` and add its
`evidence` to `SummonDB/Tests/Coverage.lean`.
