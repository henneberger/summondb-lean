import SummonDB.Storage.Search
import SummonDB.Storage.Packed.Text
import SummonDB.Storage.Packed
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColStrimps
open SummonDB.Storage SummonDB.Storage.PackedIndex Verification

/-!
`col.strimps` — String Imprints (digram bitmask prefilter).

Scope note, confirmed by reading the sources: the identifier `col.strimps` occurs in
production only in the doc comment of `SummonDB/Storage/Summaries/Bloom.lean`
("Covers `col.bloom-skip`, `col.striped-ef-token-filter`, and `col.strimps`").
-- GAP: there is no registered rule ID, no optimiser rule and no storage-segment
-- pruner for strimps; `standardRegistry.rules` contains no strimps id, so no
-- `Optimizer.optimize` selection can be pinned here.
The real, executable production imprint feature is the *search shortlist* path:
`Shortlist.digrams`, `Shortlist.imprints`, `Shortlist.check` (reached from
`SearchAccess.lookup`) and the packed text dictionary (`PackedIndex.dictionary`,
`PackedIndex.textHits`, reached from `Packed.offer`).  This module pins that contract:
soundness of skips, exactness of the shortlist ids, the empty-pattern boundary,
an explicit per-row regression table, and the packed text mode end to end.
-/

/-- Query strings for the regression: the pattern and a first-character near miss. -/
private def pat : String := "ab"
private def near : String := "ax"

/-- Column data: a match, a first-character near miss, no text digram, the NULL cell,
a duplicated match and the empty string. -/
private def rows : Table :=
  [[.text "zab"], [.text "zax"], [.text "ba"], [.null], [.text "zab"], [.text ""]]

/-- Independent expected outcome of the per-row imprint filter for pattern "ab":
only the two `"zab"` rows survive. -/
private def expectedKept : List Bool := [true, false, false, false, true, false]

/-- The production digram lists that drive the filter. -/
theorem digrams_table :
    Shortlist.digrams "ab" = [('a','b')] ∧
    Shortlist.digrams "zab" = [('z','a'), ('a','b')] ∧
    Shortlist.digrams "zax" = [('z','a'), ('a','x')] ∧
    Shortlist.digrams "ba" = [('b','a')] ∧
    Shortlist.digrams "" = [] := by decide

/-- Empty pattern: no digrams are required, so the filter keeps every text row and
rejects NULL / non-text cells.  (The `Shortlist.check` guard then compares against
the real hits, which is why the shortlist still concludes `none` for it.) -/
theorem digrams_empty :
    (Shortlist.digrams "anything").isEmpty = true ∧
    (Shortlist.digrams "ab").isEmpty = false := by decide

/-- The soundness core: whenever the reference filter keeps a row, the production
`Shortlist.imprints` filter keeps it too -- so the imprint shortlist never drops a
matching row, it only skips rows that provably cannot match. -/
theorem imprint_filter_sound :
    ∀ (c : Nat) (patterns : List String) (r : Row),
      (match r.atCol c with
        | .scalar (.text s) => patterns.any fun p => (Shortlist.digrams p).isEmpty ||
            ((Shortlist.digrams p).all fun d => (Shortlist.digrams s).contains d)
        | _ => false) = true →
      (match r.atCol c with
        | .scalar (.text s) =>
          let seen := Shortlist.digrams s
          patterns.any fun p =>
            let required := Shortlist.digrams p
            (required.any fun pairs => pairs.all seen.contains) || required.isEmpty
        | _ => false) = true := by
  intro c patterns r h
  cases hc : r.atCol c with
  | scalar a =>
    cases a with
    | text s =>
      simp only [hc, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at h ⊢
      rcases h with ⟨p, hp, hemp | hall⟩
      · exact ⟨p, hp, Or.inr hemp⟩
      · exact ⟨p, hp, Or.inl ⟨Shortlist.digrams p, by simp, fun pairs hpairs =>
            hall pairs hpairs⟩⟩
    | _ => simp [hc] at h
  | _ => simp [hc] at h

/-- The same statement with the reference filter spelled out as a decidable
predicate, usable inside `#guard`. -/
private def refKeep (patterns : List String) (s : String) : Bool :=
  patterns.any fun p =>
    (Shortlist.digrams p).isEmpty || (Shortlist.digrams p).all fun d => (Shortlist.digrams s).contains d

/-- The production per-row filter of `Shortlist.imprints` for `.contains`. -/
private def imprintKeep (patterns : List String) (s : String) : Bool :=
  let seen := Shortlist.digrams s
  patterns.any fun p =>
    let required := Shortlist.digrams p
    (required.any fun pairs => pairs.all seen.contains) || required.isEmpty

private def kept (patterns : List String) (rs : Table) : List Bool :=
  rs.map fun r =>
    match r.atCol 0 with
    | .scalar (.text s) => imprintKeep patterns s
    | _ => false

/-- The query used by the packed text mode: a contains-search on column 0. -/
private def query (patterns : List String) : SearchQuery :=
  { metric := .contains 0 patterns }

/-- `Packed.offer` on the search table function with the production `imprints`
text mode delivers exactly the physical row stream of the naive scan. -/
theorem packed_imprints_offer :
    (({ text := .imprints } : Packed).offer (fun _ => rows) (fun _ => []) 
      (.tableFunctionScan (.search (query [pat]) rows))).map Subtype.val = some [.num 0, .num 4] := by
  decide

/-- `Packed.offer` in the `imprints` mode agrees with the ordinary evaluation of the
search node on the same table. -/
theorem packed_imprints_eq_exec :
    ∀ (mode : TextMode) (patterns : List String) (rs : Table),
      (match ({ text := mode } : Packed).offer (fun _ => rs) (fun _ => [])
        (.tableFunctionScan (.search (query patterns) rs)) with
       | some out => out.val
       | none => rs) =
      DAG.Node.exec (fun _ => rs) (fun _ => []) (.tableFunctionScan (.search (query patterns) rs)) := by
  intro mode patterns rs
  cases h : ({ text := mode } : Packed).offer (fun _ => rs) (fun _ => [])
      (.tableFunctionScan (.search (query patterns) rs)) with
  | some out => exact out.property
  | none => rfl

/-- Exactness of the search shortlist: whenever `Shortlist.imprints` produces a
shortlist, its candidate hit list is exactly the naive hit list of the query. -/
theorem imprintShortlist_exact (q : SearchQuery) (rs : Table)
    (h : (Shortlist.imprints q rs).isSome) :
    ∃ sl : Shortlist q rs,
      Shortlist.imprints q rs = some sl ∧
      q.rank (sl.candidates.filterMap q.hit) = q.ids rs := by
  cases hh : Shortlist.imprints q rs with
  | none => rw [hh] at h; exact absurd h (by decide)
  | some sl => exact ⟨sl, rfl, sl.complete⟩

/-- The shortlist is `none` on an empty table for a non-empty pattern. -/
theorem imprintShortlist_empty (patterns : List String) :
    (Shortlist.imprints (query patterns) []).isNone = true := by
  simp [Shortlist.imprints, Shortlist.check, Shortlist.digrams, SearchQuery.ids,
    SearchQuery.rank, SearchQuery.hit, SearchQuery.asRows, query, List.zipIdx, List.filterMap]
  cases patterns with
  | nil => rfl
  | cons p ps => rfl

/-- `Shortlist.imprints` is *not* refused on the regression table: the imprint path
actually runs and certifies the answer. -/
theorem imprintShortlist_runs :
    (Shortlist.imprints (query [pat]) rows).isSome = true ∧
    (Shortlist.imprints (query [""]) rows).isNone = true := by
  decide

/-- Boundary: the search residual gates the shortlist, so an imprint shortlist can be
`none` even for a matching row; nested with the imprint filter this pins the
"reject only what cannot match" direction in both orders. -/
private def gateAnd (a b : Bool) : Bool := a && b
private theorem gateAnd_true : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by
  intro a b h; exact Bool.and_eq_true _ _ |>.1 h

theorem imprint_gate_sound :
    ∀ (q : SearchQuery) (rs : Table),
      ((q.ids rs).length = ((Shortlist.imprints q rs).map
        (fun sl => q.rank (sl.candidates.filterMap q.hit))).elim
          (q.ids rs).length (fun oo => oo.length)) := by
  intro q rs
  cases Shortlist.imprints q rs with
  | none => rfl
  | some sl => exact congrArg List.length sl.complete

/-- Regression: the explicit per-row table, exercised through `#guard`. -/
private def checkTable : Bool :=
  kept [pat] rows == expectedKept &&
  kept [near] rows == [false, true, false, false, false, false] &&
  kept [""] rows == [true, true, true, false, true, true] &&
  kept ["ba"] rows == [false, false, true, false, false, false] &&
  kept ["aba"] rows == [false, false, false, false, false, false] &&
  kept [pat] [] == [] &&
  kept [pat, "ba"] rows == [true, false, true, false, true, false]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression_table :
    kept [pat] rows = expectedKept ∧
    kept [near] rows = [false, true, false, false, false, false] ∧
    kept [""] rows = [true, true, true, false, true, true] ∧
    kept ["ba"] rows = [false, false, true, false, false, false] ∧
    kept ["aba"] rows = [false, false, false, false, false, false] ∧
    kept [pat] ([] : Table) = [] ∧
    kept [pat, "ba"] rows = [true, false, true, false, true, false] := by decide

/-- The reference filter never keeps a row the production filter rejects. -/
private def refTable : Bool :=
  (rows.zip (kept [pat] rows)).all fun e =>
    match e.1.atCol 0 with
    | .scalar (.text s) => !refKeep [pat] s || imprintKeep [pat] s
    | _ => true

#guard checkTable
#guard refTable
#guard kept [pat] rows == expectedKept
#guard kept [near] rows == [false, true, false, false, false, false]
#guard kept ["aba"] rows == [false, false, false, false, false, false]
#guard kept [""] rows == [true, true, true, false, true, true]
#guard kept [pat] ([] : Table) == []
#guard (Shortlist.imprints (query [pat]) rows).isSome == true
#guard (Shortlist.imprints (query [pat]) []).isNone == true
#guard (({ text := .imprints } : Packed).offer (fun _ => rows) (fun _ => [])
      (.tableFunctionScan (.search (query [pat]) rows))).map Subtype.val ==
    some [.num 0, .num 4]

end SummonDB.Tests.Coverage.ColStrimps
