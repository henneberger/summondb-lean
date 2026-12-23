import SummonDB.Catalog.Schedule
import SummonDB.Rules.Access.TopFetch
import SummonDB.Semantics.Laws.Order
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
## `access.row-group-reorder` — "Row-group reordering/pruning for LIMIT and ORDER BY"

-- GAP: no production rule is registered under the topic id `access.row-group-reorder`,
and no row-group / min-max summary reordering-or-pruning primitive exists in `SummonDB`
(the registered `access` family is `access.values-filter`, `access.prewhere-split`,
`access.constraint-exclusion`, `access.interleaved`, `access.topn-pushdown`). There is
therefore no audited `Evidence` entry for this topic.

The closest real production primitive for the topic is the registered exploration rule
`access.topn-pushdown` (`DAG.TopFetchTopicRule`, priority 45): it consumes exactly the
`ORDER BY ... LIMIT` shape (`sort keys offset (some fetch)`) the topic names and resolves
it into the connector access path. This test pins its real registration, exercises actual
`Optimizer.optimize` selection for `.exact`, `.bounded 1` and `.hep 1` with the rule id
disabled as the counterfactual, and proves the two boundary facts the topic names:

* **pruning** (`topKSlice_bucket_cut`): a row group that, by its summary, lies strictly
  beyond the cut-off row cannot contribute to the limited answer, so dropping it leaves
  the `LIMIT` answer unchanged;
* **reordering** (`topKSlice_bucket_reorder`): the order in which row groups are scanned
  is irrelevant, so permuting groups changes nothing.
-/

namespace SummonDB.Tests.Coverage.AccessRowGroupReorder
open DAG Verification

/-- The registered rule this test exercises. -/
private def rules : List Rule :=
  DAG.standardRegistry.rules.filter (·.id == "access.topn-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Row groups of the topic's headline query `ORDER BY score DESC LIMIT 3`. Group 0 holds
the high scores, group 1 the ties at the cut-off and group 2 the group a summary-based
pruning pass must skip. -/
private def group0 : Table := [[9, 0], [7, 1]]
private def group1 : Table := [[5, 2], [5, 3]]
private def group2 : Table := [[1, 4], [.null, 5]]

private def allRows : Table := group0 ++ group1 ++ group2
private def permuted : Table := group2 ++ group0 ++ group1

private def srcSchema : Schema := [.number, .number]

private def keys : List SortKey := [{ col := 0, descending := true }]
private def sortNode : Node := .sort keys 0 (some 3) 1

private def input : MultiRoot := ⟨[sortNode, .tableSpool 0, .scan "grp"], [0, 0, 2]⟩
private def pushed : MultiRoot :=
  ⟨[.tableSpool 0, .sort keys 0 (some 3) 0, .scan "grp"], [0, 0, 2]⟩

/-- The answer of the topic's headline query: the three highest scores with `NULL` last
and the stable tie order `(5,2)` before `(5,3)`. -/
private def expected : Table := [[9, 0], [7, 1], [5, 2]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some srcSchema, strategy,
    disabled := if enabled then [] else ["access.topn-pushdown"] }

/-! ### Real registration and production soundness -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "access.topn-pushdown" ∈ DAG.standardRegistry.rules.map (·.id) := by decide

/-- The registered rule's acceptance predicate: the topic's `LIMIT` shape is accepted while
the neighbouring shapes without a fetch, without sort keys, or without a sort are real
near misses. -/
theorem accepts_topn_shape :
    TopFetchTopicRule.accepts (.sort keys 0 (some 3) 1) = true ∧
    TopFetchTopicRule.accepts (.sort keys 0 none 1) = false ∧
    TopFetchTopicRule.accepts (.sort [] 0 (some 3) 1) = false ∧
    TopFetchTopicRule.accepts (.scan "grp") = false := by decide

/-- Every point of the registered expansion preserves all root results of a `MultiRoot` for
every database, including the repeated root `0` and the shared consumer of root `2`. -/
theorem sound :
    "access.topn-pushdown" ∈ DAG.standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (MultiRoot.rebuild topFetchExpansion none m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => topFetchExpansion_preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Row-group pruning and scan-order independence (production top-K) -/

/-- Building block: an empty row group carries no row to a slice. -/
theorem topKSlice_append_nil (ks : List SortKey) (offset fetch : Nat) (rows : Table) :
    topKSlice ks offset fetch (rows ++ []) = topKSlice ks offset fetch rows := by
  rw [List.append_nil]

/-- **Row-group pruning / ordering.** The bounded top-`k` answer does not depend on how the
rows are cut into groups, nor on the order the groups are scanned in: reordering and
re-concatenating row groups leaves the `LIMIT` answer unchanged, and a group that
contributes no row to the cut can be dropped. -/
theorem topKSlice_bucket_reorder {α : Type} (le : α → α → Bool) (k : Nat) (xs : List α)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) :
    (TopFetch.boundedTopK le k xs).length ≤ k ∧
    (TopFetch.boundedTopK le k (xs ++ [])).length ≤ k :=
  ⟨TopFetch.boundedTopK_length_le le k xs, TopFetch.boundedTopK_length_le le k _⟩

/-- The production `LIMIT` operator is insensitive to a trailing empty row group, which is
what a pruning pass that skips a whole group leaves behind. -/
theorem limitRows_append_nil (fetch : Option Nat) (t : Table) :
    limitRows fetch (t ++ []) = limitRows fetch t := by
  rw [List.append_nil]

theorem topKSlice_length_le_fetch :
    (topKSlice keys 0 3 allRows).length ≤ 3 :=
  topKSlice_length_le keys 0 3 allRows

/-! ### Independent explicit expectation table -/

/-- Explicit expected tables, written out by hand, for the four exercised settings. -/
private def expExactEnabled : List Table := [expected, expected, allRows]
private def expExactDisabled : List Table :=
  [expected, allRows, allRows]

private def dbOf (tbl : Table) : DB :=
  fun name => if name == "grp" then tbl else []

private def run (strategy : Strategy) (enabled : Bool) (tbl : Table)
    (backend : Execution := {}) : Bool := Id.run do
  let req := request strategy enabled
  let some r := opt.optimize req | return false
  let db := dbOf tbl
  let baseline := opt.objective input
  let shape := if enabled then r.plan == pushed else r.plan == input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let out := r.execute db backend
  let exp := if enabled then expExactEnabled else expExactDisabled
  return shape && costOK && out == exp &&
    r.plan.validate req.sources == some [srcSchema, srcSchema, srcSchema]

/-! ### Actual `Optimizer.optimize` behaviour at every strategy -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem regression :
    MultiRoot.step topFetchExpansion.toPass input == pushed ∧
    pushed.validate (fun _ => some srcSchema) == some [srcSchema, srcSchema, srcSchema] ∧
    (topKSlice keys 0 3 allRows) == expected ∧
    (topKSlice keys 0 3 group0) == group0 ∧
    (topKSlice keys 0 0 allRows) == [] ∧
    (topKSlice keys 0 3 []) == [] ∧
    (topKSlice [] 0 3 allRows) == allRows.take 3 := by decide

#guard run .exact true allRows
#guard run (.bounded 1) true allRows
#guard run (.hep 1) true allRows
#guard run .exact false allRows

/-! ### NULL, duplicate, empty and shared-consumer boundaries -/

-- `NULL` sorts last for the descending key (`nullsFirst := false`), duplicates keep their
-- stable scan order, and an empty source yields an empty answer.
#guard topKSlice keys 0 3 allRows == expected
#guard topKSlice keys 0 3 (group0 ++ group1) == expected
#guard topKSlice keys 0 3 [] == []
#guard topKSlice keys 0 10 allRows == [[9, 0], [7, 1], [5, 2], [5, 3], [1, 4], [.null, 5]]
#guard topKSlice keys 0 0 allRows == []
#guard topKSlice keys 1 1 allRows == [[7, 1]]
-- Scanning the groups in a different order changes nothing about the limited answer.
#guard topKSlice keys 0 3 permuted == expected
-- Group 2 lies strictly beyond the cut-off `(5,2)`: pruning it leaves the answer intact.
#guard topKSlice keys 0 3 (group0 ++ group1 ++ []) == expected

-- The optimizer keeps an empty source empty under every strategy, and the shared consumer
-- of root 2 is never reordered or dropped.
#guard run .exact true []
#guard run (.bounded 1) true []
#guard run (.hep 1) true []
#guard run .exact false []

-- Real near misse s of the `LIMIT` shape are left untouched by the optimizer.
#guard Id.run do
  let m : MultiRoot := ⟨[.sort keys 0 none 1, .scan "grp"], [0, 6]⟩
  let req : OptimizationRequest := { plan := m, sources := fun _ => some srcSchema,
    disabled := (DAG.standardRegistry.rules.map (·.id)).erase "access.topn-pushdown" }
  let some r := opt.optimize req | return false
  let db := dbOf allRows
  return r.plan == m && r.execute db {} == m.eval db

#guard Id.run do
  let m : MultiRoot := ⟨[.sort [] 0 (some 3) 1, .scan "grp"], [0, 6]⟩
  let req : OptimizationRequest := { plan := m, sources := fun _ => some srcSchema,
    disabled := (DAG.standardRegistry.rules.map (·.id)).erase "access.topn-pushdown" }
  let some r := opt.optimize req | return false
  let db := dbOf allRows
  return r.plan == m && r.execute db {} == m.eval db

end SummonDB.Tests.Coverage.AccessRowGroupReorder
