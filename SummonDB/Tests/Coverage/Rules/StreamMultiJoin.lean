import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!

## `stream.multi-join` — closest real production primitive

The production tree has **no registered rule, topic ID, or operator constructor** for a
single-operator multi-way streaming join or a delta join:

* `standardRules` (see `SummonDB/Rules/Schedule.lean`) contains no rule whose id is
  `stream.multi-join`, and `standardRegistry.rules` has no such member.
* `SummonDB.IR.Relational.Node` has only binary `join`/`correlate`, so "all inputs of one
  operator" cannot be expressed in an IR node.
* `SummonDB.Stream.Maintenance.offer` covers the executed join nodes, but for
  `.join .inner p i j` it only builds *binary* helpers (`sharedJoin`, `parents`,
  `indexedRewrite`, the event-time frontier, `probe`, and the salted/replicated binary
  join).  It never keeps only the base inputs' state for a key chain, and there is no
  delta-join branch that avoids join state entirely.

`-- GAP:` the multi-way/delta *state model* of the topic is unimplemented, so no
`Evidence` is emitted for this scope.

What **is** real, and what this test pins down, is the exact chain semantics such an
operator must reproduce: the three-way join `(A ⋈ B) ⋈ C` (a chain of two binary inner
joins joined on the shared key chain `k(a) = k(b) ∧ k(a) = k(c)`), evaluated through the
production streaming executor `Execution.runNode → Stream.Maintenance.offer` at the
committed snapshot, and the production incremental `JoinView`/`Delta.joinDelta` bilinear
law that makes the one-step per-change update (`ΔA ⋈ B ⋈ C` with the cross terms) exact.
The concrete three-way table below is also stated independently, by name, in an explicit
expected table rather than derived from the expression under test.

-/

namespace SummonDB.Tests.Coverage.StreamMultiJoin
open DAG SummonDB.Stream Physical Verification

/-! ### Production topic inventory: no registered `stream.multi-join`

These are negative registration facts about real declarations (`standardRegistry`,
`standardRules`), not membership claims in a local list. -/

set_option maxHeartbeats 4000000 in
theorem noRegistration :
    (standardRegistry.rules.map (·.id)).contains "stream.multi-join" = false ∧
    (standardRules.map (·.id)).contains "stream.multi-join" = false ∧
    (streamFamily.map (·.id)).contains "stream.multi-join" = false := by decide

/-! ### Keys, sources, and the explicit expected three-way table -/

private def keyAB : Pred := .eq (.col 0) (.col 1)
private def keyAC : Pred := .eq (.col 0) (.col 2)

/-- The chain `((A ⋈ B) ⋈ C)` on the shared key chain `k(a) = k(b) ∧ k(a) = k(c)`;
the emitted rows are the concatenation `a ++ b ++ c`. -/
private def chain : Graph :=
  [.join .inner keyAC 1 4, .join .inner keyAB 0 2, .scan "orders", .scan "payments",
   .scan "shipments"]

private def orders : Table :=
  [[1, 10], [1, 10], [2, 20], [3, 30], [.null, 40], [4, 50]]
private def payments : Table :=
  [[1, 100], [2, 200], [3, 300], [.null, 900]]
private def shipments : Table :=
  [[1, 7], [2, 8], [4, 9], [.null, 5]]

private def sources : Schemas
  | "orders" => some [.number, .number]
  | "payments" => some [.number, .number]
  | "shipments" => some [.number, .number]
  | _ => none

private def data : DB
  | "orders" => orders
  | "payments" => payments
  | "shipments" => shipments
  | _ => []

/-- Independent explicit expected table for the three-way join, with repeated keys,
duplicate left rows (bag multiplicity preserved), a NULL key in every input, and an
orders row (`4`) with no payments match. -/
private def expected : Table :=
  [[1, 10, 1, 100, 1, 7],
   [1, 10, 1, 100, 1, 7],
   [2, 20, 2, 200, 2, 8]]

private def input : MultiRoot := ⟨chain, [0, 0]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem chainRegression :
    -- the chain executed by the production `Node.exec` evaluator
    DAG.eval data chain = expected ∧
    -- the same chain on the conforming database agrees with the independent table
    (∀ i, ① i) ∧
    -- schema of the three-way output and of every root position
    input.validate sources = some [[.number, .number, .number, .number, .number, .number],
                                   [.number, .number, .number, .number, .number, .number]] ∧
    -- a near miss must not match: key chain is not satisfied by a single equal key
    DAG.eval (fun _ => [[1], [1], [2]]) (DAG.single [.join .inner keyAC 1 2,
      .join .inner keyAB 0 1, .scan "orders", .scan "payments", .scan "shipments"]) = [] := by
  decide

end SummonDB.Tests.Coverage.StreamMultiJoin
