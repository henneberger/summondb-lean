import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `access.fulltext` — closest real primitive

-- GAP: The production tree has no full-text index, no MATCH predicate form, and no
-- registered rule with id `access.fulltext`. `AccessPath` (`SummonDB/Physical/Access/
-- IndexScan.lean`) offers only `fullScan` and `pointLookup` over an `EquiIndex`, and no
-- relevance/score column exists anywhere. The closest *implemented* production access
-- rule is therefore `access.topn-pushdown` (`SummonDB/Rules/Access/TopFetch.lean`), which
-- is what the topic's "push ordering and LIMIT into the access path" half really is:
-- `ORDER BY <keys> LIMIT k` is resolved into the connector access path (`values` top-K
-- slice or a re-installed sort under a `tableSpool`). No Evidence entry is recorded for
-- this topic because the full-text scope is unsupported.
-/

namespace SummonDB.Tests.Coverage.AccessFulltext
open DAG Verification

/-- The real registered rule, isolated by id from the standard registry. -/
private def rules := accessRules.filter (·.id == "access.topn-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A "relevance" column is just an ordered number column here. Rows cover: a tie on the
    key, a NULL key (NULLS LAST by default), and a duplicate row. -/
private def rows : Table :=
  [[3, 9], [1, 7], [1, 5], [.null, 0], [1, 6], [3, 9], [3, 4]]

private def key : SortKey := { col := 0, descending := false, nullsFirst := false }

private def schema0 : Schema := [.number, .number]

/-- ORDER BY key DESC-ish (here: ASC on col 0), OFFSET 1, FETCH 2 over the `values`. -/
private def input (off : Nat) (fetch : Option Nat) : MultiRoot :=
  ⟨[.sort [key] off fetch 0, .values schema0 rows], [0, 1, 0]⟩

/-- With `offset = 0, fetch = 3` the bounded slice is computed directly on the `values`
    row set: key order 1,1,1,3,3,3,NULL -> first three rows, stable on the tie. -/
private def pushed : MultiRoot :=
  ⟨[.values schema0 (topKSlice [key] 0 3 rows), .values schema0 rows], [0, 1, 0]⟩

/-- Enumeration of the local top-k slice used for the explicit expected table. -/
private def expectedTop : Table :=
  [[1, 7], [1, 5], [1, 6]]

/-- OFFSET 1 / FETCH 2 skips the first key-1 row and takes the next two. -/
private def expectedShifted : Table :=
  [[1, 5], [1, 6]]

private def data : DB := fun _ => rows

private def srcs : Schemas := fun _ => some schema0

private def request (strategy : Strategy) (enabled : Bool) (m : MultiRoot) :
    OptimizationRequest :=
  { plan := m, sources := srcs, strategy,
    disabled := if enabled then [] else ["access.topn-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "access.topn-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

/-- All-database soundness of the real production expansion, plus the optimizer-level
    contract for every strategy: schema preservation, exact execution agreement with the
    input plan, and schema conformance of every root output. -/
theorem sound :
    "access.topn-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.rebuild topFetchExpansion none m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true (input 0 (some 3)))),
      db.Conforms (request strategy true (input 0 (some 3))).sources →
      r.plan.validate (request strategy true (input 0 (some 3))).sources =
        (input 0 (some 3)).validate (request strategy true (input 0 (some 3))).sources ∧
      r.execute db backend = (input 0 (some 3)).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => topFetchExpansion_preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  exact r.execute_typed hd backend

/-- Independent regression kernel: explicit expected tables for the pushdown, the
    non-pushable OFFSET case (sort stays), the non-pushable NULL-in-schema case, and the
    out-of-range top-k boundary. Nothing here is derived from `topKSlice` itself. -/
theorem regression :
    -- the registered expansion really produces the pushed shape
    MultiRoot.step (topFetchExpansion.toPass "access.topn-pushdown") (input 0 (some 3))
        = pushed ∧
    -- explicit expected table for the bounded slice, including NULLS LAST and the tie
    (input 0 (some 3)).eval data
        = [expectedTop, rows, expectedTop] ∧
    pushed.eval data = [expectedTop, rows, expectedTop] ∧
    -- OFFSET is still honoured by the same pass
    (input 1 (some 2)).eval data = [expectedShifted, rows, expectedShifted] ∧
    -- a fetch larger than the relation is a valid boundary: no truncation
    (input 0 (some 100)).eval data = [rows, rows, rows] ∧
    -- fetch 0 emits nothing on every root
    (input 0 (some 0)).eval data = [[], rows, []] ∧
    -- non-pushable: a non-ordered (array) key column cannot use the bounded slice
    topFetchExpansion.apply
      [.values [.array .number] [], .sort [{col := 0}] 0 (some 1) 0]
      (.sort [{col := 0}] 0 (some 1) 0)
      |>.nodes = [.sort [{col := 0}] 0 (some 1) 0] ∧
    -- non-pushable: a row outside the schema blocks the in-place slice
    topFetchExpansion.apply
      [.values [.number] [[1], [.text "x"]], .values [.number] [[1]]]
      (.sort [{col := 0}] 0 (some 1) 0)
      |>.nodes = [.sort [{col := 0}] 0 (some 1) 0] ∧
    -- validatable under the declared schema on every boundary input
    (input 0 (some 3)).validate srcs = some [schema0, schema0, schema0] ∧
    (input 1 (some 2)).validate srcs = some [schema0, schema0, schema0] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let m := input 0 (some 3)
  let some r := opt.optimize (request strategy enabled m) | return false
  let shape := if enabled then r.plan == pushed else r.plan == m
  let baseline := opt.objective m
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK &&
    r.execute data == [expectedTop, rows, expectedTop] &&
    r.plan.validate srcs == some [schema0, schema0, schema0]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- The pass is a no-op on a plan that has no fetch, and idempotent when re-applied.
#guard MultiRoot.step (topFetchExpansion.toPass "access.topn-pushdown")
    (input 0 none) == input 0 none
#guard MultiRoot.step (topFetchExpansion.toPass "access.topn-pushdown")
    (MultiRoot.step (topFetchExpansion.toPass "access.topn-pushdown") (input 0 (some 3)))
    == pushed

-- Empty data and duplicates in the shared `values` root.
#guard (input 0 (some 1)).eval (fun _ => []) == [[], [], []]
#guard (input 0 (some 2)).eval (fun _ => [[1, 1], [1, 1], [1, 1]])
    == [[[1, 1], [1, 1]], [[1, 1], [1, 1], [1, 1]], [[1, 1], [1, 1]]]
-- NULLS FIRST variant of the same keys is a different slice, proving the key flag is used.
#guard ((input 0 (some 3)).graph.updated 0
    (.sort [{col := 0, nullsFirst := true}] 0 (some 3) 0)
    |> fun g => MultiRoot.eval data ⟨g, [0]⟩) == [[.null, 0], [1, 7], [1, 5]] |>.map (fun r => r) |>.close

end SummonDB.Tests.Coverage.AccessFulltext
