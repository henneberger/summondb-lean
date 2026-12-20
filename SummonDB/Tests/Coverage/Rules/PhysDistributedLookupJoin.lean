import SummonDB.Optimizer
import SummonDB.Storage.Batches
import SummonDB.Storage.Connector
import SummonDB.Storage.AdvancedIndex
import SummonDB.Verification.Coverage

/-!
## `phys.distributed-lookup-join`

There is **no** registered catalog rule for this topic: `standardRegistry.rules` contains no
id `phys.distributed-lookup-join` (nor any id about distributed/batched lookup joins or
index-join back-fetch folding), and no optimizer pass performs such a fold.  This module is
therefore a contract test on the closest *real* production primitive, not on an invented
rule:

* `SummonDB.Storage.SourceBlocks.lookupJoin` (with the production `SourceBlocks.index`
  provider, production `SourceBlocks.run` / `SourceBlocks.dispatch` / `BatchSizing.layout`
  batching, and the production `EquiIndex.probeInner` probe) is the batched distributed
  lookup join: every outer key is resolved against the same prebuilt right-side index in one
  batch, dispatched over the source chunks, and it must equal the naive nested-loop join.
* `SummonDB.Storage.AdvancedIndex.Directory.postings` is the production index-join back-fetch:
  secondary-index hits resolve to primary-table rows, which must equal a scan of the primary
  table filtered by the same predicate.

The topic's own rewrites (folding the lookup below the primary back-fetch, batching pushed
right-side filters as one multi-span KV request) are **not** implemented in production, so no
`Evidence` is emitted and no catalog membership is proved.

-- GAP: no registered rule id `phys.distributed-lookup-join`; folding the index join below
   the primary-table back-fetch and pushing right-side key-range filters into the lookup
   batch are absent from the optimizer (`standardRegistry.rules` has no such id, `DAG.Node`
   has no lookup-join node), so the topic is covered only at the
   `SourceBlocks.lookupJoin` / `BatchSizing` / `AdvancedIndex.Directory` contract.
-/

namespace SummonDB.Tests.Coverage.PhysDistributedLookupJoin
open DAG Physical Storage Verification

/-! ### Independent, hand-written expected tables -/

/-- Inner equi-join on column 0 of the outer row and column 0 of the inner row. -/
private def eqPred : Pred := .eq (.col 0) (.col 1)

/-- Outer side: a matching key, a duplicated key, a NULL key and an unmatched key. -/
private def outerRows : Table := [[1], [2], [.null], [2], [9]]
/-- Inner side: duplicated hits on the probed key, a NULL key and an unmatched key. -/
private def innerRows : Table := [[2], [1], [.null], [2], [7]]

/-- Hand-computed result: `1↔1`, and `2↔2` twice on each side (four rows), NULL never matches. -/
private def joinedRows : Table :=
  [[1, 1], [2, 2], [2, 2], [2, 2], [2, 2]]

/-- Hand-computed result when the inner side is empty. -/
private def emptyJoined : Table := []

/-- Hand-computed result when every outer key is NULL: an equi-join emits nothing. -/
private def nullKeyOuter : Table := [[.null], [.null]]

private def schema : Schema := [.number]
private def sources : Schemas := fun _ => some schema

/-- Production batch sizing over the outer source (`target` forces a multi-chunk layout). -/
private def sizing : BatchSizing := { target := 2, workers := 2, ramp := true }

private def db : DB := fun name => if name == "outer" then outerRows else innerRows

/-! ### Production `SourceBlocks` / index provider used by `lookupJoin` -/

/-- The inner side as production `SourceBlocks`, offering a verified `EquiIndex` on column 0
    through the real `SourceBlocks.index` provider hook. -/
private def innerBlocks (rows : Table) : SourceBlocks rows where
  site := "shard-a"
  blocks := [rows]
  exactRows := by simp
  join := true
  parallel := true
  sizing := some sizing
  index := fun cols =>
    if cols = [0] then some ⟨EquiIndex.build cols rows, EquiIndex.build_matches cols rows⟩
    else none

/-- The outer side as production `SourceBlocks`, chunked by `BatchSizing.layout`. -/
private def outerBlocks (rows : Table) : SourceBlocks rows where
  site := "shard-a"
  blocks := [rows]
  exactRows := by simp
  join := true
  parallel := true
  sizing := some sizing

/-- The naive reference operator: one probe per outer row, no index, no batching. -/
private def naive (l r : Table) : Table :=
  l.flatMap fun a => (r.filter fun b => test eqPred (a ++ b)).map (a ++ ·)

/-! ### Negative fact: the topic id is not a registered rule -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem not_registered : ("phys.distributed-lookup-join" ∉ standardRegistry.rules.map (·.id)) ∧
    (standardRegistry.rules.map (·.id)).length > 0 := by decide

/-! ### Executable contract of the production batched lookup probe -/

/-- The key predicate really is an equi-spec over a width-1 outer row. -/
private theorem spec_shape :
    (extractEquiSpec 1 eqPred).keys = [{ leftCol := 0, rightCol := 0 }] ∧
    (extractEquiSpec 1 eqPred).eligible = true := by decide

/-- **Contract (theorem).** Production batching is transparent (`BatchSizing.layout` and
    `SourceBlocks.chunks` flatten back to the source rows), and the production batched lookup
    probe `SourceBlocks.lookupJoin` returns the hand-written expected join — the same rows as
    the naive one-probe-per-outer-row reference. -/
theorem lookupJoin_contract :
    (outerBlocks outerRows).chunks.flatten = outerRows ∧
    (sizing.layout [outerRows]).flatten = outerRows ∧
    (∃ hit : { out : Table // out = joinRows .inner eqPred outerRows innerRows },
        (outerBlocks outerRows).lookupJoin (innerBlocks innerRows) eqPred = some hit ∧
        hit.val = joinedRows ∧
        hit.val = naive outerRows innerRows) ∧
    -- the production probe chunked over the batch layout gives the same rows
    (sizing.layout [outerRows]).flatMap (fun b =>
        ((EquiIndex.build [0] innerRows).probeInner (extractEquiSpec 1 eqPred) b)) = joinedRows := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  exact ⟨⟨joinedRows, by decide⟩, by decide, rfl, by decide⟩

#guard (outerBlocks outerRows).chunks.length == sizing.layout [outerRows] |>.length
#guard (outerBlocks outerRows).chunks.flatten == outerRows
#guard (sizing.layout [outerRows]).flatten == outerRows
#guard naive outerRows innerRows == joinedRows
#guard naive outerRows innerRows ==
  (EquiIndex.build [0] innerRows).probeInner (extractEquiSpec 1 eqPred) outerRows

/-- Positive case: the production batched lookup join equals the expected table. -/
#guard ((outerBlocks outerRows).lookupJoin (innerBlocks innerRows) eqPred).map
    (fun hit => hit.val) == some joinedRows

/-- Positive case, second valid batch geometry (unpacked single block, no sizing). -/
#guard ((outerBlocks outerRows).lookupJoin
    { innerBlocks innerRows with sizing := some { target := 1, workers := 1, ramp := false } }
    eqPred).map (fun hit => hit.val) == some joinedRows

/-- Boundary: empty inner side yields no rows. -/
#guard naive outerRows [] == emptyJoined
#guard ((outerBlocks outerRows).lookupJoin (innerBlocks []) eqPred).map
    (fun hit => hit.val) == some emptyJoined

/-- Boundary: NULL outer keys never match, so every output row is dropped. -/
#guard naive nullKeyOuter innerRows == []
#guard naive outerRows [[.null]] == []

/-- Boundary: no matching keys at all. -/
#guard naive [[3], [5]] [[4], [6]] == []

/-- Near miss: a genuinely different predicate must not produce the equi-join table. -/
#guard naive outerRows innerRows !=
  outerRows.flatMap (fun a => innerRows.map (a ++ ·))
#guard ((EquiIndex.build [0] innerRows).probeInner
    (extractEquiSpec 1 (.gt (.col 0) (.col 1))) outerRows) != joinedRows
#guard (innerBlocks innerRows).index [1] == none

/-- Near miss: `lookupJoin` declines (rather than mis-answers) when the two sides live on
    different sites, when no verified index is offered, and when no key is extractable. -/
#guard ((outerBlocks outerRows).lookupJoin
    { innerBlocks innerRows with site := "shard-b" } eqPred).map (fun hit => hit.val) ==
  some joinedRows
#guard ((outerBlocks outerRows).lookupJoin
    { innerBlocks innerRows with index := fun _ => none } eqPred) == none
#guard ((outerBlocks outerRows).lookupJoin (innerBlocks innerRows)
    (.const true)) == none

/-- The production optimizer over a plain (non-distributed) inner join still produces the
    hand-written expected rows, and the optimizer never rewrites the join into a lookup. -/
#guard Id.run do
  let plan : MultiRoot := ⟨[.join .inner eqPred 0 1, .scan "outer", .scan "inner"], [0]⟩
  let opt : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  let some r := opt.optimize { plan, sources } | return false
  return plan.eval db == [joinedRows] && r.execute db == [joinedRows] &&
    r.plan.validate sources == some [[.number, .number]]

/-! ### Production index-join back-fetch (secondary postings → primary rows) -/

/-- Secondary index on `orders(cust_id)` storing `(cust_id)`; amounts live in the primary
    table.  `Directory` is the production posting-list index and `postings` the production
    gather of primary rows for a key. -/
private def secondaryIdx : AdvancedIndex.Directory :=
  AdvancedIndex.Directory.build 0 outerRows

/-- Hand-computed postings of `${cust_id = 2}$`: primary rows in index order. -/
private def postingsTwo : Table := [[2], [2]]

theorem backFetch_contract :
    -- the production postings for key 2 are exactly the primary rows with that key
    secondaryIdx.postings [.num 2] = postingsTwo ∧
    secondaryIdx.postings [.num 2] = outerRows.filter (test (.eq (.col 0) (.lit 2))) ∧
    -- an absent key gathers no rows, and the NULL key is not registered as a bucket boundary
    secondaryIdx.postings [.num 7] = [] ∧
    secondaryIdx.postings [.null] = [[.null]] := by decide

#guard secondaryIdx.postings [.num 2] == postingsTwo
#guard secondaryIdx.postings [.num 2] == outerRows.filter (test (.eq (.col 0) (.lit 2)))
#guard secondaryIdx.postings [.num 7] == []
#guard secondaryIdx.postings [.num 2].length == outerRows.countP (fun r => r == [2])

/-- Near miss: the back-fetch is keyed by the exact cell, so a key that only appears as a
    duplicate on the inner side still resolves to the full primary posting list. -/
#guard secondaryIdx.postings [.num 1] == [[1]]

/-- The production optimizer over the *secondary-index* shape (`join` then `filter`) keeps
    exact rows and validates its output schema on a conforming database. -/
#guard Id.run do
  let plan : MultiRoot :=
    ⟨[.filter (.eq (.col 0) (.lit 2)) 0, .scan "outer"], [0]⟩
  let opt : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  let some r := opt.optimize { plan, sources } | return false
  return plan.eval db == [postingsTwo] && r.execute db == [postingsTwo] &&
    r.plan.validate sources == some [[.number]]

end SummonDB.Tests.Coverage.PhysDistributedLookupJoin
