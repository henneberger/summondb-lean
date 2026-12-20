import SummonDB.Optimizer
import SummonDB.Storage.Connector
import SummonDB.Verification.Coverage

/-!

# `pred.pushdown-scan` — pushing a filter into the table scan access method

`pred.pushdown-scan` is **not** a registered logical rewrite: no rule id in
`standardRegistry.rules` mentions it (`notRegistered` below), and the production
behaviour of this topic lives in the **connector / source-ability layer**, not in the
logical rewrite layer:

* `SummonDB.Storage.Connector.offload` advertises the node to the remote site that owns
  the source blocks, gated on the source *abilities* (`SourceBlocks.filter`,
  `SourceBlocks.project`, `SourceBlocks.join`, a non-empty `SourceBlocks.site`).
* `SummonDB.Storage.Connector.localOffer` is the local fallback: it runs the filter
  against the certified source blocks instead of against a materialised table.
* `SummonDB.Storage.SourceBlocks.run` is the "fewer rows scanned" step: the filter is
  applied per block, after the certified `SourceBlocks.chunks` layout is chosen.

Every offered result carries its own correctness proof (`out = n.exec db get`), and
`SummonDB.Execution.runNode` is the production dispatcher that consumes
`Connector.offer` and whose `runNode_correct` theorem turns those proofs into
`runNode … = n.exec db get`.

The access-method path therefore only decides *where* rows are filtered. Its contract is
exercised below against the real `Execution` backend: offered rows, dispatched rows and
materialised rows must all agree with the filter and scan semantics of the plan.
No `Evidence` entry is emitted for this topic (see the `-- GAP:` note at the end).

-/

namespace SummonDB.Tests.Coverage.PredPushdownScan
open DAG Optimizer Verification SummonDB.Storage

/-! ## Fixtures -/

private def scanName : String := "t"

/-- `t` holds a duplicate, a NULL, a row below the threshold and a row above it. -/
private def table : Table := [[1], [4], [4], [.null], [9]]

private def db : DB := fun _ => table

/-- Block layout of `t` that respects the filter boundary: `1` is in the skipped block,
`4`, `4` and `9` are in the scanned one, and the NULL row sits in its own block. -/
private def blocks : List Table := [[[1]], [[4], [4], [9]], [[.null]]]

/-- The pushed filter: `t.x > 3`. -/
private def p : Pred := .gt (.col 0) (.lit 3)

/-- A near-miss predicate that the remote site does not accept. -/
private def q : Pred := .gt (.col 0) (.lit 100)

private def sources : Schemas := fun _ => some [.number]

/-- The source blocks of `t`, certified against `table`. -/
private def src : SourceBlocks table :=
  ⟨"site", blocks, by decide, true, true, false, false, none⟩

/-- Same rows, but the source refuses to do any filtering itself. -/
private def noFilter : SourceBlocks table := ⟨src with filter := false⟩

/-- Same rows and abilities, but the source has no site name, so nothing can be offloaded
to it. -/
private def noSite : SourceBlocks table := ⟨src with site := ""⟩

/-- The offloadable connector: `remote` is the certified site that owns the blocks and it
returns the already-filtered rows for the predicate it accepts. -/
private def connector : Connector where
  source := fun rows => if rows = table then some src else none
  remote := fun site _ get n =>
    match n with
    | .filter r i =>
      if h : site = "site" ∧ r = Pred.gt (.col 0) (.lit 3) then
        some ⟨(get i).filter (test r), by rw [Node.exec]; exact congrArg _ h.2⟩
      else none
    | _ => none

/-- The connector that can filter locally but has no remote site. -/
private def localOnly : Connector := ⟨connector with remote := fun _ _ _ _ => none⟩

/-- A connector that has no source blocks at all for `t`. -/
private def blind : Connector := ⟨connector with source := fun _ => none⟩

private def backendOf (c : Connector) : Execution := {connector := some c}

private def evConnector : Execution := backendOf connector
private def evLocalOnly : Execution := backendOf localOnly
private def evBlind : Execution := backendOf blind

/-- The plan under test: the filter above a scan of `t`, with a repeated root and a root
on the unfiltered scan. -/
private def filterScan : MultiRoot := ⟨[.filter p 0, .scan scanName], [0, 1, 0]⟩

/-- Independently computed expectation for the pushed-down filter: the rows of `t` with
`x > 3`. The NULL row fails `> 3` (unknown is rejected); the duplicate is preserved. -/
private def expectedRows : Table := [[4], [4], [9]]

/-- Root order and repeated roots of `filterScan` evaluated on `t`. -/
private def expected : List Table := [expectedRows, table, expectedRows]

/-- What the filter node itself computes, without any connector. -/
private def plain : Table := table.filter (test p)

/-! ## 1. Registration: this topic has no logical rule -/

private def ruleIds : List String := standardRegistry.rules.map (·.id)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem notRegistered : ruleIds.contains "pred.pushdown-scan" = false := by decide

/-! ## 2. The pushed-down result is exactly the filter result -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem blockRun :
    (src.run (·.filter (test p)) rfl (by intros; simp)).val = expectedRows ∧
    (src.run (·.filter (test p)) rfl (by intros; simp)).val = table.filter (test p) ∧
    ([[1]].filter (test p)).isEmpty = true ∧
    blocks.flatten = table ∧
    (src.chunks).flatten = table := by
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  exact src.flatten_chunks

/-- `t` really does contain rows the pushed filter drops: the pushdown is a reduction, not
an identity. -/
#guard expectedRows.length < table.length
#guard plain == expectedRows
#guard ([[1]].filter (test p)) == []

/-! ## 3. `Connector.offload` / `.localOffer` / `.offer` with abilities -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Positive**: the site is named and the source advertises the `filter` ability, so
`offload` hands the filter to the remote site, and the rows handed back are the filter
result. -/
theorem offload_accepts :
    (connector.offload db (fun _ => table) (.filter p 0)).isSome = true ∧
    (connector.offload db (fun _ => table) (.filter p 0)).map (fun out => out.val) =
      some expectedRows := by
  decide

/-- **Negative boundary 1 (ability)**: with `SourceBlocks.filter = false` the connector
refuses to take the filter, so no rows leave the access method through that path. -/
theorem offload_refuses_without_filterAbility :
    (connector.offload db (fun _ => noFilter) (.filter p 0)).isNone = true := by
  unfold Connector.offload
  simp [connector, noFilter]

/-- **Negative boundary 2 (site)**: with an empty `SourceBlocks.site` the offload target is
unknown and nothing is advertised to a remote site. -/
theorem offload_refuses_without_site :
    (connector.offload db (fun _ => noSite) (.filter p 0)).isNone = true := by
  unfold Connector.offload
  simp [connector, noSite]

/-- **Negative boundary 3 (node kind)**: a scan node has no `refs`, so the connector never
claims a remote source for the scan itself. -/
theorem offload_refuses_scan :
    (connector.offload db (fun _ => table) (.scan scanName)).isNone = true := by
  unfold Connector.offload
  simp [Node.refs]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- **Local fallback**: the local offer filters the certified blocks exactly when the
source advertises the `filter` ability, a site with no remote still filters the blocks,
and the ability gate is not bypassed. -/
theorem offer_uses_source_blocks :
    (connector.offer db (fun _ => table) (.filter p 0)).map (fun out => out.val) =
      some expectedRows ∧
    (localOnly.offer db (fun _ => table) (.filter p 0)).map (fun out => out.val) =
      some expectedRows ∧
    (localOnly.offer db (fun _ => noFilter) (.filter p 0)).isNone = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- **Near miss**: a predicate the remote site does not accept is not offloaded, yet the
local block path still returns the correct filtered table; the unpushed table is visibly
different from the pushed one, so the pushdown saves scanned rows. -/
theorem near_miss_predicate :
    (connector.offload db (fun _ => table) (.filter q 0)).isNone = true ∧
    (connector.offer db (fun _ => table) (.filter q 0)).map (fun out => out.val) =
      some (table.filter (test q)) ∧
    table.filter (test q) = [] ∧
    expectedRows.length < table.length ∧
    table ≠ expectedRows := by
  decide

/-! ## 4. The production dispatcher: `Execution.runNode` equals `Node.exec` -/

/-- **Integration soundness** for any backend state and any node: whatever a connector
offers, the row set the production dispatcher returns is the row set the IR node denotes,
for every database and every node of the plan. -/
theorem runNode_agrees (x : Execution) (pol : Policy) (offset : Nat) (d : DB)
    (get : Nat → Table) (n : Node) :
    x.runNode pol offset d get n = n.exec d get :=
  Execution.runNode_correct x pol offset d get n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Concrete instantiation of the dispatcher on the pushed filter: with the connector,
through the local block path, and with no connector at all. -/
theorem runNode_concrete :
    evConnector.runNode {} 0 db (fun _ => table) (.filter p 0) = expectedRows ∧
    evLocalOnly.runNode {} 0 db (fun _ => table) (.filter p 0) = expectedRows ∧
    ({} : Execution).runNode {} 0 db (fun _ => table) (.filter p 0) = expectedRows ∧
    expectedRows = table.filter (test p) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Negative**: a connector whose `source` is `none` offers nothing, so the dispatcher
falls back to the batch path and still returns the same rows. -/
theorem blind_connector_falls_back :
    (blind.offer db (fun _ => table) (.filter p 0)).isNone = true ∧
    evBlind.runNode {} 0 db (fun _ => table) (.filter p 0) = expectedRows ∧
    (blind.source table).isNone = true := by
  decide

/-! ## 5. Backend-level contract of the whole plan -/

/-- The dispatcher and the materialising backend agree with the declared expectation for
the filter-above-scan plan, through the connector, through the local block path, through a
connector with no source, and with no connector at all: root order, the repeated root and
the unfiltered scan root are preserved. -/
private def checkBackend (x : Execution) : Bool :=
  x.runNode {} 0 db (fun _ => table) (.filter p 0) == expectedRows &&
    x.materialize {} db filterScan.graph 0 == expected

#guard checkBackend evConnector
#guard checkBackend evLocalOnly
#guard checkBackend evBlind
#guard checkBackend ({} : Execution)

/-- A database that stores the pre-filtered table must not be confused with the original
database: the expectation table above is pinned to `filterScan`'s own evaluation. -/
private def prefilteredDB : DB := fun _ => expectedRows

#guard filterScan.eval db == expected
#guard filterScan.eval prefilteredDB == [expectedRows, expectedRows, expectedRows] &&
  filterScan.eval prefilteredDB ≠ expected
#guard filterScan.validate sources == some [[.number], [.number], [.number]]

-- GAP: `pred.pushdown-scan` has no registered logical rule, so the topic cannot be audited
-- through `Verification.Evidence`. The connector contract above
-- (`Connector.offload` / `Connector.offer` / `SourceBlocks.run` /
-- `Execution.runNode_correct`) is the real production primitive for this topic; no
-- Evidence entry is emitted.

end SummonDB.Tests.Coverage.PredPushdownScan
