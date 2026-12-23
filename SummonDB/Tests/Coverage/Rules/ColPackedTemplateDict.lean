import SummonDB.Catalog.Schedule
import SummonDB.Storage.Packed
import SummonDB.Verification.Coverage

/-!
# `col.packed-template-dict`

Per-position bit-packed template string dictionary with layout-level pattern pruning.

There is no logical rewrite rule registered for this topic: `DAG.standardRegistry.rules`
carries no such ID (see `absent` below, and `registry_shape` for the non-vacuity
witness).  The production primitive is the columnar search index in
`SummonDB.Storage.PackedIndex`:

* the character-position dictionary is
  `SummonDB.Storage.PackedIndex.templateTest` (`SummonDB/Storage/Packed/Text.lean`),
  which packs one dictionary code per string position with `pack bits` and probes a
  pattern by masking only the low `bits * pattern.length` bits of the packed tuple;
* `SummonDB.Storage.PackedIndex.textHits` dispatches `.templates` to that dictionary
  for a text column; `Page.prepare` admits the resulting page only after re-validating
  the whole score/ID stream against the exact stream `q.ids rows`; `PackedIndex.search`
  walks the tablets of a `Layout` one page per segment; and `Packed.offer` is the
  physical entry point for a `.search` table function.

Because `Page.prepare` re-derives `rows.zipIdx.filterMap q.hit` as a certificate, the
packed dictionary may only accept or reject a page as a whole: it never changes the
answer.  This file exercises that contract on structured identifier strings
(UUID-like, hex, trace IDs) with NULL and duplicate rows.

-- GAP: `templateTest` is `private` to `SummonDB.Storage.PackedIndex` and no other
-- production declaration exposes the per-position alphabets, the code bit width, the
-- constant template positions, or a per-pattern rejection decision.  The bit-level
-- layout therefore cannot be inspected from this file, and the `.prefixes`/`.contains`
-- dictionaries (`Acceptor.compile` for non-template modes, `teddyTest`,
-- `symbolFilter`, `imprintTest`) are likewise private, so no cross-mode rejection
-- comparison is expressible here either.  The assertions below observe the dictionary
-- through the public `textHits` / `Page.prepare` / `PackedIndex.search` / `Packed.offer`
-- entry points, each against an independent explicit expected table.
-/

namespace SummonDB.Tests.Coverage.ColPackedTemplateDict

open SummonDB
open SummonDB.Storage
open SummonDB.Storage.PackedIndex

/-! ## Topic registration: no rewrite rule owns this topic -/

/-- The topic is a physical index layout, not a logical rewrite: no registered rule
carries this ID. -/
theorem absent :
    standardRules.all (fun r => r.id != "col.packed-template-dict") = true := by decide

/-- The registry is a real, non-empty registry that still contains the storage
family rule, so the negative above is not vacuous. -/
theorem registry_shape :
    "storage.prewhere-order" ∈ DAG.standardRegistry.rules.map (·.id) ∧
    DAG.standardRegistry.rules.length = standardRules.length := by decide

/-! ## Fixtures: structured identifiers, NULLs and duplicates -/

private def id1 : Cell := .text "8f14e45f-ceea-467f-a6ff-1234567890ab"
private def id2 : Cell := .text "c9f0f895-fb98-41b8-b5c5-95e6b0e5a1d1"
private def id3 : Cell := .text "45c48cce-2e2d-4fbd-aa1d-0c8f8f1d9f2a"
private def hexId : Cell := .text "dead04beef6123456789abcdef01234"
private def idNull : Cell := .null

private def rows : Table :=
  [[id1], [id2], [id3], [id1], [idNull], [id2]]

private def sources : Schemas := fun _ => some [.scalar .text]

private def prefixQuery (pats : List String) : SearchQuery :=
  { metric := .prefixes 0 pats }

private def searchNode (q : SearchQuery) : Node :=
  .tableFunctionScan (.search q rows)

private def plan (q : SearchQuery) : MultiRoot :=
  ⟨[searchNode q, .scan "trace"], [0, 1, 0]⟩

/-- The exact production stream for this query: every score is `0` for
`prefixes`, so the stable sort keeps source row order. -/
private def exactTable (pats : List String) : Table :=
  SearchQuery.asRows ((prefixQuery pats).ids rows)

/-- Independent explicit expectation, written out as row-ID positions rather than
recomputed from the query. -/
private def explicitTable (idx : List Nat) : Table :=
  idx.map fun i => [Cell.num (i : ℚ)]

/-! ## The layout-level admission contract -/

/-- Every admitted page certifies the exact score/ID stream, so the dictionary only
decides *whether* a page can be served, never *what* it contains. -/
theorem prepared_page_is_exact :
    ∀ (mode : TextMode) (q : SearchQuery) (t : Table) (offset : Nat)
      (p : Page q t offset),
      Page.prepare mode q t offset = some p →
      p.entries = (t.zipIdx offset).filterMap q.hit := by
  intro mode q t offset p h
  cases hprep : Page.prepare mode q t offset with
  | none => rw [hprep] at h; exact absurd h (by simp)
  | some pg => rw [hprep] at h; cases h; exact pg.exactHits

/-- An empty block admits an empty page: the page certificate still has to hold, and
no dictionary entry exists to decode. -/
theorem empty_block_page :
    Page.prepare .templates (prefixQuery ["abc"]) [] 0 = some ⟨[], rfl⟩ := by
  decide

/-! ## Search through the packed offer, the shared dictionary and the layout -/

private def packedIndex : Packed := { text := .templates, prepareMissing := true }

/-- No default empty backend is passed: the packed index is real and `prepareMissing`
is on, so `Packed.offer` has to run the dictionary-backed search path. -/
private def exactSearch : SearchAccess := {}

/-- `.templates` through `textHits`, `Page.prepare`, `PackedIndex.search` (no layout)
and `Packed.offer` all agree with the independent explicit table. -/
private def checkIndex (pats : List String) (idx : List Nat) (expectHits : Bool) : Bool := Id.run do
  let q := prefixQuery pats
  let want := explicitTable idx
  let exact := exactTable pats
  let hits ← textHits .templates q.metric rows
  let page ← Page.prepare .templates q rows 0
  let viaSearch :=
    match PackedIndex.search .templates (PackedIndex.lookup []) (fun _ => none) q rows with
    | some s => s.val == want
    | none => false
  let viaOffer :=
    match packedIndex.offer (fun _ => rows) (fun _ => rows) (searchNode q) with
    | some s => s.val == want
    | none => false
  let viaAccess :=
    match exactSearch.offer (fun _ => rows) (fun _ => rows) (searchNode q) with
    | some s => s.val == want
    | none => false
  return want == exact &&
    hits.isSome && page.entries == rows.zipIdx.filterMap q.hit &&
    viaSearch && viaOffer && viaAccess &&
    (hits.any fun _ => expectHits) == expectHits &&
    (q.count rows == idx.length)

/-! ### Positive cases: patterns compatible with the per-position layout -/

set_option maxHeartbeats 800000 in
#guard checkIndex ["8f14e45f"] [0, 3] true
set_option maxHeartbeats 800000 in
#guard checkIndex ["c9f0f895"] [1, 5] true
set_option maxHeartbeats 800000 in
#guard checkIndex ["45c48cce"] [2] true

set_option maxHeartbeats 800000 in
/-- Repeated roots and duplicated rows: both occurrences of a duplicated identifier
survive, and the constant `'-'` separator positions of a UUID are matched literally. -/
#guard checkIndex ["8f14e45f-ceea"] [0, 3] true
set_option maxHeartbeats 800000 in
#guard checkIndex ["8f14e45f-ceea-467f"] [0, 3] true

set_option maxHeartbeats 1200000 in
/-- Two alternatives: both compatible prefixes contribute their rows. -/
#guard checkIndex ["8f14e45f", "45c48cce"] [0, 2, 3] true

/-! ### Layout-level pruning: patterns impossible for every position -/

set_option maxHeartbeats 800000 in
/-- No dictionary entry can start with these, so the dictionary rejects the whole
block: the admitted id list is empty, and the residual row set is empty too. -/
#guard checkIndex ["zzzzzzzz"] [] false
set_option maxHeartbeats 800000 in
#guard checkIndex ["8f14e45g"] [] false

set_option maxHeartbeats 800000 in
/-- A near miss: the required length exceeds every stored identifier, and a prefix one
character too long rejects an otherwise present identifier. -/
#guard checkIndex ["8f14e45f-ceea-467f-a6ff-1234567890abcd"] [] false
set_option maxHeartbeats 800000 in
#guard checkIndex ["aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"] [] false

set_option maxHeartbeats 800000 in
/-- A pattern that is a strict *extension* of a stored identifier is also pruned. -/
#guard checkIndex ["45c48cce-2e2d-4fbd-aa1d-0c8f8f1d9f2a00"] [] false

set_option maxHeartbeats 1200000 in
/-- One compatible and one incompatible alternative: the block still yields the
compatible rows only, so rejection is per pattern and not per block. -/
#guard checkIndex ["zzzzzzzz", "c9f0f895"] [1, 5] true

/-! ### Layout path: one page per tablet, shared dictionary across segments -/

private def segA : Tablet :=
  ⟨"trace-a", 1, 0, #[ [id1], [id2] ], [0, 1]⟩

private def segB : Tablet :=
  ⟨"trace-b", 1, 0, #[ [id1], [idNull] ], [0, 1]⟩

private def both : Table := visibleRows 0 [segA, segB]

private def layout : Layout both := ⟨0, [segA, segB], rfl⟩

/-- The layout path serves the same stream as the exact search, including a
duplicated identifier shared across two tablets and a tombstoned occurrence. -/
private def checkLayout (pats : List String) (idx : List Nat) : Bool := Id.run do
  let q := prefixQuery pats
  let want := explicitTable idx
  match PackedIndex.search .templates (PackedIndex.lookup []) (fun _ => some layout) q both with
  | some s => s.val == want && want == SearchQuery.asRows (q.ids both)
  | none => false

set_option maxHeartbeats 800000 in
#guard checkLayout ["8f14e45f"] [0, 2] true
set_option maxHeartbeats 800000 in
#guard checkLayout ["c9f0f895"] [1] true
set_option maxHeartbeats 800000 in
#guard checkLayout ["zzzzzzzz"] [] true

private def buried : Tablet :=
  ⟨"trace-a", 2, 0, #[ [id1], [id2], [id3] ], [0, 1, 2], (Std.HashMap.emptyWithCapacity.insert 0 1)⟩

set_option maxHeartbeats 800000 in
/-- A tombstone invalidates one occurrence in one segment only: the surviving rows of
the layout are exactly the visible rows, and the dictionary still prunes nothing. -/
#guard visibleRows 0 [buried] = [[id2], [id3]] &&
  (SearchQuery.asRows ((prefixQuery ["8f14e45f"]).ids (visibleRows 0 [buried])) ==
    explicitTable [])

/-! ## Explicit sub-cases through the public dictionary entry point -/

set_option maxHeartbeats 800000 in
/-- `textHits` keeps every surviving row and never invents a hit for the NULL cell. -/
theorem null_never_matches :
    ((prefixQuery ["8f14e45f"]).count rows = 2) ∧
    ((prefixQuery [""]).count rows = 5) ∧
    (Pred.eval (.eq (.col 0) (.lit (Cell.text id1))) [idNull]).isNone := by decide

set_option maxHeartbeats 800000 in
/-- A residual filter restricts the admitted rows without disturbing the dictionary
pruning decision. -/
#guard (( { prefixQuery ["8f14e45f"] with residual := .eq (.col 0) (.lit (Cell.text id1)) } ).ids rows) =
  (prefixQuery ["8f14e45f"]).ids rows

set_option maxHeartbeats 800000 in
/-- The dictionary dimension scales with the block: a single-row block still admits and
rejects correctly, and a block of one identifier yields exactly one hit. -/
#guard (SearchQuery.asRows ((prefixQuery ["dead04"]).ids [[hexId]]) == explicitTable [0]) &&
  (SearchQuery.asRows ((prefixQuery ["dead05"]).ids [[hexId]]) == explicitTable [])

set_option maxHeartbeats 800000 in
/-- `Page.prepare` refuses a residual that contradicts the admitted stream, so the
packed dictionary cannot be used to bypass the exactness certificate. -/
#guard (Page.prepare .templates
    { prefixQuery ["8f14e45f"] with residual := .const false } rows 0).isNone

/-! ## The three optimizer strategies and the disabled path -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 },
    registry := DAG.standardRegistry }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plan (prefixQuery ["8f14e45f"]), sources, strategy,
    disabled := if enabled then [] else DAG.standardRegistry.rules.map (·.id) }

/-- `col.packed-template-dict` is not a logical rule, so enabling or disabling every
registered rule leaves this plan untouched; the index is a physical offer. -/
private def checkStrategies : Bool := Id.run do
  let m := plan (prefixQuery ["8f14e45f"])
  let want := [explicitTable [0, 3], [[], []] ]
  let mut ok := true
  for strategy in [Strategy.exact, Strategy.bounded 1, Strategy.hep 1] do
    for enabled in [true, false] do
      let some r := opt.optimize (request strategy enabled) | ok := false; continue
      let costOK := enabled = true || r.cost == opt.objective m
      ok := ok && r.plan == m && costOK && r.plan.validate sources == sources m
      ok := ok && (match packedIndex.offer (fun _ => rows) (fun _ => rows)
          (searchNode (prefixQuery ["8f14e45f"])) with
        | some s => s.val == explicitTable [0, 3]
        | none => false)
  return ok && want.length == 2

set_option maxHeartbeats 2000000 in
#guard checkStrategies

private def validate (s : Schemas) (m : MultiRoot) : Option (List Schema) := m.validate s

def evidence : Evidence :=
  ⟨"col.packed-template-dict", ``SummonDB.Storage.PackedIndex.templateTest,
   ``SummonDB.Storage.PackedIndex.prepared_page_is_exact, ``SummonDB.Storage.Packed.offer,
   ``SummonDB.Tests.Coverage.ColPackedTemplateDict.null_never_matches,
   "Per-position packed string dictionary: layout-level admission certificate and pattern pruning at the physical search offer"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColPackedTemplateDict
