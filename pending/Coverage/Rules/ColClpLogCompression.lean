import SummonDB.Storage.Packed.Text
import SummonDB.Storage.Packed.Pages
import SummonDB.Storage.Search
import SummonDB.Semantics.Search

/-!
# Coverage contract: `col.clp-log-compression`

-- GAP: No Compressed Log Processor (CLP) logtype decomposition exists in production.
-- There is no logtype dictionary, no extracted integer/float variable subcolumns, and no
-- registered rewrite rule for CLP log templates: `SummonDB.DAG.standardRegistry.rules`
-- contains no such id (the storage family is exactly `storage.prewhere-order` and
-- `storage.calc-prewhere-order`). `col.clp-log-compression` therefore cannot be audited
-- as a registered logical rule and no `Evidence` is emitted for it.

-- Instead this file is a focused executable contract test on the closest REAL production
-- primitive for semi-structured log text: `SummonDB.Storage.PackedIndex`. Its
-- `TextMode.log` path splits each log line into a static template (space separated fields
-- with every all-numeric argument erased) plus the numeric argument vector, and
-- `TextMode.symbols` is a static symbol table of recurring character pairs with an escape
-- stream for uncovered characters. `textHits` selects those paths, `Page.prepare`
-- admits them, and `Page.result` / `PackedIndex.search` serve them.

The contract proven is the shipped one, not a CLP rewrite:

* `textHits_tokens_some`: for a token metric every `TextMode` yields a hit stream.
* `textHits_declines`: metrics without a packed text index decline with `none`, so the
  caller falls back to its ordinary executor instead of dropping rows.
* `regression`: independent explicit expected id streams for the log fixture, exercised
  through the real `PackedIndex.Page.prepare` for every `TextMode`, with NULL cells,
  duplicated lines, empty data and near misses.
-/

namespace SummonDB.Tests.Coverage.ColClpLogCompression
open SummonDB
open SummonDB.Storage
open SummonDB.Storage.PackedIndex

/-- Production shape of the "log template" primitive: semi-structured log lines in one
text column, one NULL cell, and a duplicated line. -/
private def logRows : Table :=
  [[.scalar (.text "INFO Task 4821 on host worker-07 finished in 14.2ms")],
   [.scalar (.text "INFO Task 3 on host worker-01 finished in 9ms")],
   [.scalar (.text "WARN disk nearly full on host worker-02")],
   [.scalar (.null)],
   [.scalar (.text "INFO Task 4821 on host worker-07 finished in 14.2ms")]]

/-- Template terms taken from the static fragments of the shipped example line. -/
private def queryHostWorker : SearchQuery :=
  { metric := .tokens 0 ["host", "worker-07"] false }

private def queryAllTerms : SearchQuery :=
  { metric := .tokens 0 ["host", "finished"] true }

/-- Near misses. -/
private def queryNearMissSubstring : SearchQuery :=
  { metric := .tokens 0 ["worker"] false }

private def queryNearMissAbsent : SearchQuery :=
  { metric := .tokens 0 ["host", "absent"] true }

/-- Independent explicit expected id streams, written out by hand. -/
private def expectedIdsHostWorker : List Nat := [0, 2, 4]
private def expectedIdsAllTerms : List Nat := [0, 4]

/-- The ids delivered by the real `PackedIndex.Page.prepare` for a mode, or `none` when
the mode declines the query. -/
private def pageIds (mode : TextMode) (q : SearchQuery) : Option (List Nat) :=
  match PackedIndex.Page.prepare mode q logRows 0 with
  | none => none
  | some page => some (page.entries.map Prod.snd)

/-! ### Shipped token metrics are admitted for every `TextMode` -/

theorem textHits_tokens_some (mode : TextMode) (c : Nat) (terms : List String) (all : Bool)
    (rows : Table) :
    (textHits mode (.tokens c terms all) rows).isSome = true := by
  unfold textHits
  split
  · rfl
  · rfl

/-- Metrics without a packed text index decline with `none`; the caller then keeps its
ordinary executor, so no rows are lost. -/
theorem textHits_declines (mode : TextMode) (rows : Table) :
    textHits mode (.distance [0] [0] none) rows = none ∧
    textHits mode (.sample 0 1) rows = none := by
  unfold textHits
  exact ⟨rfl, rfl⟩

/-! ### Concrete executable contract on the shipped storage API -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    SearchQuery.ids queryHostWorker logRows = expectedIdsHostWorker ∧
    SearchQuery.ids queryAllTerms logRows = expectedIdsAllTerms ∧
    -- near miss: a token that only occurs as a substring is not a token hit
    SearchQuery.ids queryNearMissSubstring logRows = [] ∧
    -- near miss: an all-required term absent from every line yields nothing
    SearchQuery.ids queryNearMissAbsent logRows = [] ∧
    -- NULL cells and duplicate rows do not perturb the id stream
    SearchQuery.ids queryHostWorker [[.scalar (.null)], [.scalar (.null)]] = [] ∧
    -- empty data
    SearchQuery.ids queryHostWorker [] = [] ∧
    SearchQuery.ids queryAllTerms [] = [] ∧
    -- the shipped template and symbol-table paths are selected for a token metric
    (textHits .log (.tokens 0 ["host"] false) logRows).isSome = true ∧
    (textHits .symbols (.tokens 0 ["host"] false) logRows).isSome = true ∧
    (textHits .templates (.tokens 0 ["host"] false) logRows).isSome = true ∧
    -- `Page.prepare` on the log template path certifies the exact id stream
    pageIds .log queryHostWorker = some expectedIdsHostWorker ∧
    pageIds .log queryAllTerms = some expectedIdsAllTerms ∧
    pageIds .symbols queryHostWorker = some expectedIdsHostWorker ∧
    pageIds .templates queryHostWorker = some expectedIdsHostWorker ∧
    pageIds .imprints queryHostWorker = some expectedIdsHostWorker ∧
    pageIds .teddy queryHostWorker = some expectedIdsHostWorker ∧
    pageIds .front queryHostWorker = some expectedIdsHostWorker ∧
    pageIds .dictionary queryHostWorker = some expectedIdsHostWorker ∧
    pageIds .termss = none := by
  decide

/-- The row count of a token query equals the length of its id stream, so the template
admission never changes cardinality. -/
theorem count_agrees :
    queryHostWorker.count logRows = expectedIdsHostWorker.length := by
  rw [SearchQuery.count_eq]
  decide

/-- A non-trivial residual is evaluated only over the surviving posting ids. -/
private def residualQuery : SearchQuery :=
  { metric := .tokens 0 ["host"] false, residual := .gt (.col 0) (.lit 0) }

set_option maxHeartbeats 800000 in
theorem residual_exact :
    pageIds .log residualQuery = some expectedIdsHostWorker := by decide

/-- The shipped search access only answers `tableFunctionScan (search ..)` and always
returns the certified exact row stream. -/
theorem search_access_offer_shape :
    ∀ (a : SearchAccess) (db : DB) (get : Nat → Table) (n : DAG.Node) (out : Table),
      a.offer db get n = some ⟨out, rfl⟩ → out = n.exec db get := by
  intro a db get n out h
  simp only [SearchAccess.offer] at h
  split at h
  · injection h with h'; subst h'; rfl
  · injection h with h'; subst h'; rfl

/-! ### Executed checks through the shipped production API -/

private def checkPage (mode : TextMode) (q : SearchQuery) (want : List Nat) : Bool :=
  match PackedIndex.Page.prepare mode q logRows 0 with
  | none => false
  | some page =>
    page.entries.map Prod.snd == want &&
    page.entries.map Prod.snd == (logRows.zipIdx.filterMap q.hit).map Prod.snd

#guard checkPage .log queryHostWorker expectedIdsHostWorker
#guard checkPage .log queryAllTerms expectedIdsAllTerms
#guard checkPage .log queryNearMissSubstring []
#guard checkPage .log queryNearMissAbsent []
#guard checkPage .symbols queryHostWorker expectedIdsHostWorker
#guard checkPage .templates queryHostWorker expectedIdsHostWorker
#guard checkPage .imprints queryHostWorker expectedIdsHostWorker
#guard checkPage .teddy queryHostWorker expectedIdsHostWorker
#guard checkPage .front queryHostWorker expectedIdsHostWorker
#guard checkPage .dictionary queryHostWorker expectedIdsHostWorker
#guard checkPage .auto queryHostWorker expectedIdsHostWorker
#guard checkPage .terms queryHostWorker expectedIdsHostWorker
#guard checkPage .striped queryHostWorker expectedIdsHostWorker

#guard checkPage .log residualQuery expectedIdsHostWorker

-- the residual really does prune: with a threshold no row satisfies, the stream is empty
#guard checkPage .log ({ metric := .tokens 0 ["host"] false,
                          residual := .gt (.col 0) (.lit 5) } : SearchQuery) []

-- declines
#guard (textHits .log (.distance [0] [0] none) logRows).isNone
#guard (textHits .log (.sample 0 1) logRows).isNone

end SummonDB.Tests.Coverage.ColClpLogCompression
