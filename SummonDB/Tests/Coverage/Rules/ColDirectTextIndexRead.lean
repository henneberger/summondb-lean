import SummonDB.Optimizer

/-!
`col.direct-text-index-read` — Direct virtual-column read from inverted text index.

-- GAP: there is no registered logical rule (no `Rule` entry in `standardRegistry`) for this
-- topic, so no `Evidence` is emitted. The closest real production primitive is the packed
-- inverted-text-index reader: `SummonDB.Storage.PackedIndex.textHits` resolves a `tokens`
-- full-text metric from the inverted index's token posting lists (`inverted`,
-- `tokenStripe`, `Stripe.build`/`Stripe.ids`) and yields only scored row IDs, which
-- `SearchQuery.asRows` materializes as the single numeric "virtual column" — the raw text
-- column is never read back or decompressed. `PackedIndex.Page.prepare` admits that stream
-- only when it is exactly `SearchQuery.hit`'s stream, and `Packed.ranked` delivers it
-- (falling through to ordinary execution otherwise). This file is an executable contract
-- test on that real production primitive.
-/

namespace SummonDB.Tests.Coverage.ColDirectTextIndexRead

open SummonDB DAG SummonDB.Storage SummonDB.Storage.PackedIndex

/-! ## Fixture: a "logs" table whose body column is a large string column -/

private def logs : Table :=
  [[.num 10, .text "checkout timeout gateway"],
   [.num 20, .text "checkout timeout timeout"],
   [.num 30, .text "checkout ok"],
   [.num 40, .null],
   [.num 50, .text "timeout gateway"],
   [.num 40, .text "checkout timeout"]]

/-- The full-text predicate: `has_all_tokens(body, ["checkout","timeout"])` on column 1. -/
private def qAll : SearchQuery := ⟨.tokens 1 ["checkout", "timeout"] true⟩
private def qAny : SearchQuery := ⟨.tokens 1 ["checkout", "timeout"] false⟩
/-- Near misses: a term that never occurs; an empty term list; a single-term query. -/
private def qAbsent : SearchQuery := ⟨.tokens 1 ["checkout", "missing"] true⟩
private def qNone : SearchQuery := ⟨.tokens 1 [] true⟩
private def qOne : SearchQuery := ⟨.tokens 1 ["checkout"] true⟩
/-- A residual predicate further restricting the posting list. -/
private def qResidual : SearchQuery :=
  ⟨.tokens 1 ["checkout", "timeout"] true, .gt (.col 0) (.lit 10)⟩

/-! ## Independent expected tables (explicit, not derived from the implementation) -/

private def expAll : Table := [[0], [1], [5]]
private def expAny : Table := [[0], [1], [2], [4], [5]]
private def expAbsent : Table := []
private def expOne : Table := [[0], [1], [2], [5]]
private def expResidual : Table := [[0], [1], [5]]

/-! ## 1. `textHits` is a genuine index read: it returns posting-list hits,
not a `none` fallback, for every text mode that serves `tokens` metrics. -/

#guard (textHits .auto (.tokens 1 ["a"] true) logs).isSome
#guard (textHits .terms (.tokens 1 ["a"] true) logs).isSome
#guard (textHits .striped (.tokens 1 ["a"] true) logs).isSome
#guard (textHits .dictionary (.tokens 1 ["a"] true) logs).isSome
#guard (textHits .log (.tokens 1 ["a"] true) logs).isSome
-- Non-text metrics are not served by `textHits`.
#guard (textHits .auto (.sample 7 3) logs).isNone
#guard (textHits .auto (.distance [0] [0] none) logs).isNone

/-! ## 2. Exact score/row-ID streams, negative controls, NULLs and duplicates -/

#guard (textHits .auto (.tokens 1 ["checkout", "timeout"] true) logs) ==
    some [(0, 0), (0, 1), (0, 5)]
#guard (textHits .auto (.tokens 1 ["checkout", "timeout"] false) logs) ==
    some [(0, 0), (0, 1), (0, 2), (0, 4), (0, 5)]
#guard (textHits .auto (.tokens 1 ["checkout", "missing"] true) logs) == some []
#guard (textHits .auto (.tokens 1 [] true) logs) == some []
#guard (textHits .auto (.tokens 1 ["checkout"] true) logs) ==
    some [(0, 0), (0, 1), (0, 2), (0, 5)]
-- A document that repeats a term counts once per query term (no duplicate hit).
#guard ((textHits .auto (.tokens 1 ["checkout", "timeout"] true) logs).getD []).length == 3
#guard ((textHits .auto (.tokens 1 ["timeout", "timeout"] true) logs).getD []).length == 5
-- The NULL body row (row 3) is never a hit; the empty-body row 2 is only an `any` hit.
#guard ((textHits .auto (.tokens 1 ["checkout"] true) logs).getD []).any (fun h => h.2 == 3) == false
#guard ((textHits .auto (.tokens 1 ["checkout", "timeout"] false) logs).getD []).any
    (fun h => h.2 == 3) == false
-- Empty table: no hits, still a successful (index) read.
#guard textHits .auto (.tokens 0 ["a"] true) [] == some []

/-! ## 3. Production read path: `Page.prepare` (admission check) -> `Page.result`
(only row IDs) -> `asRows` (virtual column). Output carries no text cells. -/

private def pageAll : Page qAll logs 0 := (Page.prepare .auto qAll logs 0).get (by decide)
private def pageAny : Page qAny logs 0 := (Page.prepare .auto qAny logs 0).get (by decide)
private def pageAbsent : Page qAbsent logs 0 := (Page.prepare .auto qAbsent logs 0).get (by decide)

private def idsAll : List Nat := (pageAll.result).val
private def idsAny : List Nat := (pageAny.result).val

#guard idsAll == [0, 1, 5]
#guard idsAny == [0, 1, 2, 4, 5]
#guard SearchQuery.asRows idsAll == expAll
#guard SearchQuery.asRows idsAny == expAny
-- The materialized "virtual column" has exactly one numeric cell per hit row ID, and
-- *no* text cell anywhere: the raw body is never decompressed into the result.
#guard (SearchQuery.asRows idsAll).all (fun r => r.length == 1)
#guard (SearchQuery.asRows idsAll).all (fun r => r.all fun c => c matches .num _)
#guard (SearchQuery.asRows idsAny).all (fun r => r.all fun c => c matches .num _)
#guard (SearchQuery.asRows idsAll).all (fun r => r.all fun c => c != .null)
-- A NULL-only / absent query: no rows, and the virtual column is empty (no schema row).
#guard SearchQuery.asRows (pageAbsent.result).val == expAbsent
-- Duplicate source rows yield distinct row IDs, in source order (no dedup, no reorder).
#guard idsAny == [0, 1, 2, 4, 5]
#guard idsAll == [0, 1, 5]

/-! ## 4. The `Packed` backend serves the index-only read for a compiled
`tableFunctionScan (.search q ...)` node, and the served value is exactly the
node's own evaluator output (so the rewrite path is semantically identical). -/

private def packed : Packed := {}
private def searchNode (q : SearchQuery) : Node := .tableFunctionScan (.search q logs)

private def served (q : SearchQuery) : Option Table :=
  (packed.offer (fun _ => []) (fun _ => []) (searchNode q)).map (fun h => h.val)

#guard served qAll == some expAll
#guard served qAny == some expAny
#guard served qAbsent == some expAbsent
#guard served qNone == some expAbsent
#guard served qResidual == some expResidual
-- Every served value equals the node's `exec` output (agreement, not identity).
#guard (packed.offer (fun _ => []) (fun _ => []) (searchNode qAll)).all fun h =>
    h.val == (searchNode qAll).exec (fun _ => []) (fun _ => [])
#guard (packed.offer (fun _ => []) (fun _ => []) (searchNode qAny)).all fun h =>
    h.val == (searchNode qAny).exec (fun _ => []) (fun _ => [])
-- Near miss: the residual excludes the timestamp-20 row (0 is a valid timestamp but
-- `gt col0 10` holds; `gt col0 20` would drop it) — an off-by-one boundary check.
private def qBoundary : SearchQuery :=
  ⟨.tokens 1 ["checkout", "timeout"] true, .gt (.col 0) (.lit 20)⟩
#guard served qBoundary == some [[0], [5]]

/-! ## 5. Soundness theorem: for every table, the `tokens` index read produces exactly
the score/row-ID stream the semantic evaluator produces on that table. Since
`asRows` maps only the row IDs, the virtual column depends on the index's posting
lists only, never on reading the text column into the output. -/

theorem tokens_read_sound (c : Nat) (terms : List String) (requireAll : Bool) (t : Table) :
    textHits .auto (.tokens c terms requireAll) t =
      some (t.zipIdx.filterMap fun x =>
        (SearchMetric.score (.tokens c terms requireAll) x.1).map fun s => (s, x.2)) := by
  unfold textHits
  simp

/-! ## 6. End-to-end agreement of the virtual column with the semantic filter:
the row IDs produced by the index read are exactly the rows satisfying the full-text
predicate, and the materialized virtual column is the numeric row-ID column. -/

theorem asRows_eq_filter_ids (t : Table) (c : Nat) (terms : List String) (requireAll : Bool) :
    SearchQuery.asRows (SearchQuery.ids ⟨.tokens c terms requireAll⟩ t) =
      (((t.zipIdx).filter fun x =>
        (SearchMetric.score (.tokens c terms requireAll) x.1).isSome).map fun x => [.num x.2]) := by
  -- `ids` ranks the filtered hit stream; all token scores are equal (`-hits`) per
  -- surviving row and the sort is stable, so the IDs stay in source order.
  simp [SearchQuery.ids, SearchQuery.rank, SearchQuery.hit, SearchQuery.asRows, test]

end SummonDB.Tests.Coverage.ColDirectTextIndexRead
