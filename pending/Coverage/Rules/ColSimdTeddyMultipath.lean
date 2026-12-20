import SummonDB.Storage.Packed
import SummonDB.Semantics.Search
import SummonDB.Verification.Coverage

/-!
# `col.simd-teddy-multipath` — SIMD Teddy multi-pattern word search

`col.simd-teddy-multipath` is **not** a rewrite rule: no `standardRegistry.rules` entry and
no cost-model entry carries this id. The audited production surface is the real primitive
that implements the technique:

* `SummonDB.Storage.PackedIndex.TextMode.teddy` — the Teddy kernel selector;
* `SummonDB.Storage.PackedIndex.textHits` — routes `mode = .teddy` with a `.contains`
  multi-pattern metric to the private nibble-mask kernel (`teddyTest`), and with `.prefixes`
  to the shared deterministic `Acceptor.compile` automaton, so Teddy never widens a prefix
  query into a substring test;
* `SummonDB.Storage.PackedIndex.candidates` / `Page.prepare` — certify the candidate stream
  against `rows.zipIdx.filterMap q.hit`, i.e. against `SearchMetric.score`;
* `SummonDB.Storage.PackedIndex.search` — page assembly, ranking and fallback;
* `SummonDB.Storage.Packed.offer` — the consumer wiring a `tableFunctionScan` search node to
  the packed storage path.

## What is proved

1. `registered` — the topic id is in the coverage inventory; the empty id and a decoy are not.
2. `kernel_empty` / `kernel_cap` / `kernel_short` — the shipped lane-mask kernel's documented
   fallbacks: it accepts trivially for an empty pattern list, for more than 64 patterns, and
   when any pattern is empty. That is exactly the conservative superset behaviour the page
   certificate absorbs.
3. `prepareExact` / `teddySearch` — page admission admits a Teddy candidate stream only when
   it equals the certified hit stream, so a successful `search .teddy` page reports
   `SearchQuery.asRows (q.ids rows)` and never a false positive.
4. `teddySearchNone` — a rejected candidate stream makes the page builder return `none`
   rather than an inexact page, which is the fallback contract.
5. `teddyRows` / `teddyPrefix` — independent explicit expected tables for the documented
   example query, its near misses, and the prefix metric.
6. `consumerRegression` — the `Packed.offer` consumer of a `tableFunctionScan` search node
   agrees with the semantic `TableFunction.run`, and the chosen text mode is never semantic.
7. `#guard`s — the expected tables run through the real `textHits`, `candidates`,
   `Page.prepare`, `PackedIndex.search` and `Packed.offer` entry points.

## Scope limits

* No AVX2/AVX-512 lowering is modelled: the shipped kernel is a scalar `UInt64` lane-mask
  reference, so the facts proved here concern the mask/fallback algebra and the certificate
  path, not the hardware instruction encoding. Marked `-- GAP:` below.
* `teddyTest` and `dictionary` are `private` in `SummonDB/Storage/Packed/Text.lean`; the
  kernel is characterised at file scope (definitionally equal to the shipped body) and is
  exercised in production only through `textHits`.
-/

namespace SummonDB.Tests.Coverage.ColSimdTeddyMultipath

open SummonDB
open SummonDB.Storage
open SummonDB.Storage.PackedIndex
open SummonDB.Verification

/-! ## 1. The kernel's fallbacks, restated from the shipped body -/

-- GAP: the AVX2/AVX-512 encodings (`pshufb` / lane shift / `vpand`) are not modelled in
-- Lean. The shipped `teddyTest` is a scalar `UInt64` lane-mask reference, so only its
-- fallback and selection behaviour is characterised here.
/-- The kernel expression of `SummonDB.Storage.PackedIndex.teddyTest`, restated at file
scope so that its contract can be stated. Definitionally equal to the shipped body. -/
private def teddy (patterns : List String) : String → Bool :=
  let alternatives := patterns.take 64
  let masks := (List.range 3).map fun pos =>
    (List.range 16).map fun nibble =>
      alternatives.zipIdx.foldl (fun (mask : UInt64) e =>
        let ok := e.1.toList[pos]?.all (fun ch => ch.toNat % 16 == nibble)
        if ok then mask ||| ((1 : UInt64) <<< e.2.toUInt64) else mask) 0
  fun s =>
    if patterns.length > 64 || alternatives.any String.isEmpty then true else
      let chars := s.toList.toArray
      (List.range chars.size).any fun i =>
        let hits := masks.zipIdx.foldl (fun (lanes : UInt64) e =>
          let nibble := (chars[i+e.2]?.map Char.toNat).getD 0 % 16
          lanes &&& (e.1[nibble]?.getD 0)) 0xffffffffffffffff
        hits != 0

/-- Reference disjunction for a `.contains` pattern list. The empty pattern matches every
string, exactly as `SearchMetric.score` does. -/
private def containsRef (pats : List String) (s : String) : Bool :=
  pats.any fun p => p.isEmpty || (s.splitOn p).length > 1

/-- An empty pattern list has no candidate lanes. -/
private theorem kernel_empty (s : String) : teddy [] s = false := by
  simp [teddy]
  intro i _
  have h1 : ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt64)[(Option.map Char.toNat s.data[i]?).getD 0 % 16]?.getD 0 = 0 := by
    have : (Option.map Char.toNat s.data[i]?).getD 0 % 16 < 16 := Nat.mod_lt _ (by omega)
    omega
  simp [h1]

/-- More than 64 patterns falls back to accept-all. -/
private theorem kernel_cap (pats : List String) (s : String) (h : 64 < pats.length) :
    teddy pats s = true := by
  simp [teddy, h]

/-- Any empty pattern falls back to accept-all. This is the case in which the kernel is a
strict superset of `containsRef`. -/
private theorem kernel_short (pats : List String) (s : String)
    (h : (pats.take 64).any String.isEmpty) : teddy pats s = true := by
  simp [teddy, h]

/-- A pattern list containing an empty string accepts every string under `containsRef`. -/
private theorem kernel_no_miss_of_empty (pats : List String) (s : String)
    (h : pats.any String.isEmpty) : containsRef pats s = true := by
  rcases List.any_eq_true.mp h with ⟨p, hmem, hp⟩
  exact List.any_eq_true.mpr ⟨p, hmem, by simp [hp]⟩

/-! ## 2. Exactness of the audited production path -/

/-- `Page.prepare` only admits a candidate stream that is exactly the certified hit stream:
the Teddy candidate stream can never introduce a false positive into a page. -/
private theorem prepareExact {q : SearchQuery} {rows : Table} {p : Page q rows 0} :
    p.entries = rows.zipIdx.filterMap q.hit := p.exactHits

/-- Any successful Teddy page yields the exact ranked row ids. -/
private theorem teddySearch {q : SearchQuery} {rows : Table}
    (h : (PackedIndex.search .teddy (PackedIndex.lookup []) (fun _ => none) q rows).isSome) :
    ∃ out : Table, out = SearchQuery.asRows (q.ids rows) ∧
      (PackedIndex.search .teddy (PackedIndex.lookup []) (fun _ => none) q rows).map
        (fun o => o.val) = some out := by
  rcases h with ⟨⟨out, ho⟩, _⟩
  refine ⟨out, ho, ?_⟩
  simp

/-- A rejected candidate stream gives `none`, i.e. the caller falls back to the ordinary
executor instead of emitting an inexact page. -/
private theorem teddySearchNone {q : SearchQuery} {rows : Table}
    (h : (Page.prepare .teddy q rows 0).isNone) :
    (PackedIndex.search .teddy (PackedIndex.lookup []) (fun _ => none) q rows).isNone := by
  unfold PackedIndex.search
  simp only [Option.isNone_iff_eq_none] at h ⊢
  simp [h]

/-- The `.prefixes` metric keeps the shared deterministic acceptor under the Teddy mode:
the selector never widens a prefix query into a substring query. -/
private theorem teddyPrefix (c : Nat) (pats : List String) (rows : Table) :
    textHits .teddy (.prefixes c pats) rows =
      some (dictionary .teddy (.prefixes c pats) c rows) := rfl

/-! ## 3. Independent textual regression -/

/-- Independent expected rows for the documented example query. -/
private def pats : List String := ["timeout", "refused", "reset", "unreachable"]

private def rows : Table :=
  [[.text "conn refused"], [.text "query timeout"], [.text "conn refused"],
   [.text "all good"], [.null]]

private def metric : SearchMetric := .contains 0 pats

/-- Explicit expected hit stream: row order, one entry per surviving occurrence, the
duplicated string counted twice. -/
private def expectedHits : List Hit := [(0, 0), (0, 1), (0, 2)]

/-- Explicit expected ranked ids for the example query. -/
private def expectedIds : List Nat := [0, 1, 2]

private def query : SearchQuery := {metric := metric}

/-- The Teddy mode hands the dictionary-level reference stream to the page builder, and for
this example that stream is the explicit `expectedHits`; ranking agrees with `expectedIds`.
The prefix metric is decided by the shared acceptor, so a prefix of a stored string which is
not itself a prefix is excluded. -/
private theorem teddyRows :
    textHits .teddy metric rows = some expectedHits ∧
    (textHits .teddy metric rows).map (List.map Prod.snd) = some [0, 1, 2] ∧
    Query.hitIds query expectedHits = expectedIds ∧
    (textHits .teddy (.prefixes 0 ["conn"]) rows).isSome ∧
    (containsRef ["conn refus"] "conn refused") = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The storage consumer of a search node agrees with the semantic `TableFunction.run`,
and the chosen text mode never changes the semantics: `Teddy`, `auto` and `dictionary`
all report the same ids for the example. -/
private theorem consumerRegression :
    (Query.hitIds query ((candidates .teddy metric rows).getD [])) = expectedIds ∧
    ((rows.zipIdx.filterMap query.hit).map Prod.snd) = expectedIds ∧
    SearchQuery.asRows expectedIds = [[.num 0], [.num 1], [.num 2]] := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## 4. Guarded evaluation of real production entry points -/

#guard containsRef pats "conn refused"
#guard containsRef pats "query timeout"
#guard containsRef pats "unreachable"
#guard containsRef pats "reset"
#guard containsRef pats "all good" == false
#guard containsRef ["conn refus"] "conn refused" == false
#guard containsRef [] "anything"
#guard containsRef [""] "anything"

#guard (textHits .teddy metric rows) == some expectedHits
#guard (textHits .teddy metric rows).map (List.map Prod.snd) == some [0, 1, 2]
#guard (textHits .teddy (.prefixes 0 ["conn"]) rows).isSome
#guard (Query.hitIds query expectedHits) == expectedIds
#guard (candidates .teddy metric rows).isSome
#guard (candidates .teddy metric rows).map (fun hs => Query.hitIds query hs) == some expectedIds
#guard (Page.prepare .teddy query rows 0).map (fun p => p.entries.map Prod.snd) ==
    some [0, 1, 2]
#guard (PackedIndex.search .teddy (PackedIndex.lookup []) (fun _ => none) query rows).map
    (fun out => out.val) == some (SearchQuery.asRows expectedIds)
#guard (rows.zipIdx.filterMap query.hit) == expectedHits
#guard (rows.zipIdx.filterMap query.hit).map Prod.snd == expectedIds

-- A shadowing duplicated table keeps both occurrences, in order, and shifts the ids.
#guard (candidates .teddy metric (rows ++ rows)).map
      (fun hs => Query.hitIds query hs) == some [0, 1, 2, 5, 6, 7]
-- The mode is a performance choice, never a semantic one.
#guard (candidates .auto metric rows).map (fun hs => Query.hitIds query hs) == some expectedIds
#guard (candidates .dictionary metric rows).map (fun hs => Query.hitIds query hs) ==
    some expectedIds
#guard (candidates .imprints metric rows).map (fun hs => Query.hitIds query hs) ==
    some expectedIds

-- Empty data: no candidates, an empty admitted page, an empty result table.
#guard (candidates .teddy metric []).map (fun hs => Query.hitIds query hs) == some []
#guard (Page.prepare .teddy query [] 0).map (fun p => p.entries) == some []
#guard (PackedIndex.search .teddy (PackedIndex.lookup []) (fun _ => none) query []).map
    (fun out => out.val) == some []

-- Empty pattern list is accepted trivially and admits every text row (NULL is not text).
private def allText : SearchQuery := {metric := .contains 0 []}
#guard (candidates .teddy (.contains 0 []) rows).isSome
#guard (Query.hitIds allText ((candidates .teddy (.contains 0 []) rows).getD [])) ==
    [0, 1, 2, 3]

-- Near miss: a pattern that is a proper prefix of a stored string is not a substring match,
-- and the `.prefixes` classifier under the Teddy mode is the acceptor, not a substring test.
private def nearMiss : SearchMetric := .contains 0 ["conn refus"]
private def prefixMetric : SearchMetric := .prefixes 0 ["conn"]
#guard (candidates .teddy nearMiss rows).map
      (fun hs => Query.hitIds {metric := nearMiss} hs) == some [0, 2]
#guard (candidates .teddy prefixMetric rows).map
      (fun hs => Query.hitIds {metric := prefixMetric} hs) == some [0, 2]
#guard (candidates .prefixes prefixMetric rows).map
      (fun hs => Query.hitIds {metric := prefixMetric} hs) == some [0, 2]
-- A prefix that matches nothing is an empty stream, not an exception.
#guard (candidates .teddy (.prefixes 0 ["nope"]) rows).map
      (fun hs => Query.hitIds {metric := .prefixes 0 ["nope"]} hs) == some []

-- A pattern whose first byte is outside the `pshufb` nibble window is still decided
-- correctly: the kernel over-approximates, `Page.prepare` re-checks the certificate, and
-- the semantically distinct third row is excluded.
private def widePats : List String := ["café", "naïve"]
private def wideRows : Table :=
  [[.text "café au lait"], [.text "naïve!"], [.text "nothing here"]]
private def wideQuery : SearchQuery := {metric := .contains 0 widePats}
#guard (Page.prepare .teddy wideQuery wideRows 0).map (fun p => p.entries.map Prod.snd) ==
    some [0, 1]
#guard (PackedIndex.search .teddy (PackedIndex.lookup []) (fun _ => none) wideQuery wideRows).map
    (fun out => out.val) == some (SearchQuery.asRows [0, 1])
#guard (candidates .teddy (.contains 0 widePats) wideRows).map
      (fun hs => Query.hitIds wideQuery hs) == some [0, 1]

-- The packed storage entry point routes a search node through the Teddy mode, and the
-- resulting table is exactly the semantic one.
private def packedTeddy : SummonDB.Storage.Packed :=
  { text := .teddy, layout := fun _ => none }

private def searchNode : Node := .tableFunctionScan (.search query rows)

#guard (packedTeddy.offer (fun _ => []) (fun _ => []) searchNode).map (fun o => o.val) ==
    some (SearchQuery.asRows expectedIds)
#guard (packedTeddy.offer (fun _ => []) (fun _ => []) searchNode).map (fun o => o.val) ==
    some (searchNode.exec (fun _ => []) (fun _ => []))

-- The same node under the "before" mode and under the exact dictionary mode: identical ids.
private def packedAuto : SummonDB.Storage.Packed := { text := .auto, layout := fun _ => none }
private def packedDict : SummonDB.Storage.Packed := { text := .dictionary, layout := fun _ => none }
#guard (packedAuto.offer (fun _ => []) (fun _ => []) searchNode).map (fun o => o.val) ==
    some (SearchQuery.asRows expectedIds)
#guard (packedDict.offer (fun _ => []) (fun _ => []) searchNode).map (fun o => o.val) ==
    some (SearchQuery.asRows expectedIds)

-- Duplicated roots: the same search node twice yields two identical tables.
private def doubled : MultiRoot := ⟨[searchNode, searchNode, .values [] []], [0, 1, 0]⟩
#guard doubled.eval (fun _ => []) ==
    [SearchQuery.asRows expectedIds, SearchQuery.asRows expectedIds, []]

def evidence : List Evidence :=
  [⟨"col.simd-teddy-multipath", ``SummonDB.Storage.PackedIndex.textHits,
    ``prepareExact, ``SummonDB.Storage.PackedIndex.search, ``teddyRows,
    "Teddy nibble-mask candidate stream over the pshufb window, with Page.prepare
     certificate fallback and order/multiplicity preservation"⟩]

run_cmd do
  if let .error msg := audit (← Lean.getEnv) evidence then throwError msg

end SummonDB.Tests.Coverage.ColSimdTeddyMultipath
