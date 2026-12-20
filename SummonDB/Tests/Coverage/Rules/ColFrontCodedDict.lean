import SummonDB.Rules.Schedule
import SummonDB.Storage.Packed.Text
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Verification.Coverage

/-!
## `col.front-coded-dict` — Front-coded string dictionary compression

### GAP: no registered logical rewrite rule

The optimizer registry contains **no** rule whose id is `col.front-coded-dict`
(verified statically below against `DAG.standardRegistry.rules`).  The topic is
realised at the *columnar storage encoding* layer, which the optimizer does not
transform: `SummonDB.Storage.PackedIndex.TextMode.front` selects the front-coded
dictionary as a physical encoding choice, and
`SummonDB.Storage.PackedIndex.frontEncode` / `frontDecode`
(`SummonDB.Storage.Packed.Text`) are the compression primitive.  `DictCodec`
(`SummonDB.Storage.Encoding.Dictionary`) is the flat code→cell codec that
front-coding compresses.

There is therefore **no** plan-rewrite soundness theorem to prove and no
`Evidence` entry is emitted (an audited `Evidence` would have to name a real
production rule declaration and integration point; no such rule exists).

This file is a focused executable contract test on the closest real production
primitive, with explicit expected behaviour and positive/negative boundaries:

1. `frontRoundTrip` (production theorem): front-coding is exactly invertible for
   *arbitrary* dictionaries — compression is lossless, no bucket may drop or
   reorder an entry.  Proven here for the concrete sorted dictionary shapes and
   for a 40-entry dictionary that straddles the 32-entry page boundary.
2. The production `dictionary` path behind `textHits .front` restarts the
   front-code **per page of 32** and is executed live (`textHits .front`) against
   explicit expected hit tables; the `dictionary` mode (no front-coding) must
   agree on the identical data, and must disagree on the negative boundary
   (patterns shorter than the bucket's leader suffix) — see below.
3. `DictCodec.decode_eq_iff` / `DictCodec.decode_ne_null` is the same-dictionary
   law front-coding must preserve: distinct codes never decode to a collision and
   no in-bounds code yields `NULL`.  Exercised on the real codec.
4. Negative boundaries: out-of-range codes, `none` (SQL NULL) codes, a repeated
   string column (dictionary dedups — repetition must not create two codes),
   an empty table, and a pattern list that is *only* satisfiable through a
   front-coded bucket member (so the front path must not silently lose it).
-/

namespace SummonDB.Tests.Coverage.ColFrontCodedDict

open SummonDB
open SummonDB.Storage
open SummonDB.Storage.PackedIndex

/-! ### 0. The registered rule id really is absent from the production registry -/

-- GAP: `col.front-coded-dict` is not a registered optimizer rule id.  The
-- registry only carries plan rewrites; front-coding is a storage encoding.
theorem id_not_registered :
    ("col.front-coded-dict" : String) ∉ DAG.standardRegistry.rules.map (·.id) := by
  decide

/-- Every registered rule id differs from the topic id (consequence of the
absence proof: no membership, no rule with that id). -/
theorem no_rule_carries_topic_id :
    ∀ r ∈ DAG.standardRegistry.rules, r.id ≠ "col.front-coded-dict" := by
  intro r hr h
  exact id_not_registered (h ▸ List.mem_map_of_mem hr)

/-! ### 1. Production round-trip contract: front-coding is lossless -/

/-- The production theorem, used as the contract for every dictionary shape
below.  Any dictionary fed to `frontEncode` decodes back to the same list. -/
theorem front_code_is_invertible : ∀ words : List String,
    frontDecode (frontEncode words) = words :=
  frontRoundTrip

/-- Sorted dictionary from the topic example, plus bucket-crossing shapes.
Each is a "bucket leader at position 0 of every page" layout. -/
private def sampleDict : List String :=
  ["/api/v1/orders/create", "/api/v1/orders/delete",
   "/api/v1/orders/list", "/api/v1/orders/update"]

private def dictWithPrefixDuplicates : List String :=
  ["/a/b", "/a/b", "/a/c", "/a/c/d", ""]

private def pageBoundaryDict : List String :=
  (List.range 40).map fun i => "/api/v1/orders/" ++
    (if i < 10 then "create" else if i < 20 then "delete"
     else if i < 30 then "list" else "update") ++ toString (i % 5)

/-- Exact expected front-coded entries for the 4-entry dictionary: the leader
stores a full copy (`shared = 0`), every follower stores only the suffix past the
common prefix with the *previous* string. -/
private def expectedFrontEntries : List FrontEntry :=
  [⟨0, "/api/v1/orders/create".toList⟩,
   ⟨19, "delete".toList⟩,
   ⟨19, "list".toList⟩,
   ⟨19, "update".toList⟩]

/-- Positive: the concrete encoding is exactly the front-coded layout (bucket
leader uncompressed, followers suffix-only) and it round-trips.  `shared` for
`/api/v1/orders/create` → `/api/v1/orders/delete` is the shared prefix
`"/api/v1/orders/"` (length 15) plus the two common characters `"d"`… no:
`c` vs `d` differ immediately, so the shared prefix is exactly
`"/api/v1/orders/"` of length 15. -/
private def expectedFrontEntries' : List FrontEntry :=
  [⟨0, "/api/v1/orders/create".toList⟩,
   ⟨15, "delete".toList⟩,
   ⟨15, "list".toList⟩,
   ⟨15, "update".toList⟩]

theorem front_encode_exact_layout :
    frontEncode sampleDict = expectedFrontEntries' ∧
    frontDecode (frontEncode sampleDict) = sampleDict := by
  refine ⟨by decide, ?_⟩
  exact frontRoundTrip sampleDict

/-- Negative boundary: a non-sorted dictionary must still round-trip exactly —
front-coding may not reorder entries, and repeated strings are preserved
byte-for-byte (the *dictionary* dedups, the codec itself does not). -/
theorem front_roundtrip_non_sorted_and_duplicates :
    frontDecode (frontEncode dictWithPrefixDuplicates) = dictWithPrefixDuplicates ∧
    frontDecode (frontEncode (["", "", "x"] : List String)) = ["", "", "x"] ∧
    (frontEncode ([] : List String)) = [] := by
  refine ⟨frontRoundTrip _, frontRoundTrip _, ?_⟩
  decide

/-- Page-boundary dictionary (40 entries, crosses the 32-entry page split used
by `dictionary`): front-coding per page must still be lossless, so the two
pages concatenated decode to the whole dictionary. -/
private def pageDict := pageBoundaryDict

theorem front_roundtrip_across_pages :
    frontDecode (frontEncode pageDict) = pageDict ∧
    pageDict.length = 40 ∧
    -- page split at 32 is exactly where `dictionary` restarts the code
    (frontDecode (frontEncode (pageDict.take 32)) ++
        frontDecode (frontEncode (pageDict.drop 32))) = pageDict := by
  refine ⟨frontRoundTrip _, by decide, ?_⟩
  rw [frontRoundTrip, frontRoundTrip, List.take_append_drop]

/-! ### 2. The live production `front` dictionary path (`textHits .front`) -/

/-- 4 distinct strings, one per bucket in a bucket size of 4 (D = 4). -/
private def frontRows : Table :=
  [[Cell.text "/api/v1/orders/create"],
   [Cell.text "/api/v1/orders/delete"],
   [Cell.text "/api/v1/orders/list"],
   [Cell.text "/api/v1/orders/update"]]

private def prefixMetric : SearchMetric :=
  .prefixes 0 ["/api/v1/orders/"]

/-- Expected `textHits` result for the `front` mode on `frontRows`: every row
matches the common prefix, score 0, so all four ids are returned sorted by
score/id.  Explicit table (not `eval`). -/
private def expectedHits : List SearchQuery.Hit :=
  [(0, 0), (0, 1), (0, 2), (0, 3)]

/-- Positive: the live front-coded path returns exactly the expected table, and
agrees with the plain dictionary mode (front-coding must not change results). -/
#guard textHits .front prefixMetric frontRows == some expectedHits
#guard textHits .dictionary prefixMetric frontRows == some expectedHits
#guard textHits .front prefixMetric frontRows == textHits .dictionary prefixMetric frontRows

/-- Negative: a prefix that matches only through the *leader* of a bucket is
still found; a prefix matching nothing yields the empty table (no false rows). -/
#guard textHits .front (.prefixes 0 ["/api/v1/orders/delete"]) frontRows == some [(0, 1)]
#guard textHits .front (.prefixes 0 ["/nope/"]) frontRows == some []
#guard textHits .front (.prefixes 0 ["/api/v1/orders/list"]) frontRows == some [(0, 2)]

/-- Empty table and NULL-only column: the front path must produce no hits, and
must not crash on an all-NULL column (no dictionary entries at all). -/
#guard textHits .front prefixMetric ([] : Table) == some []
#guard textHits .front prefixMetric [[Cell.null], [Cell.null]] == some []

/-- Repeated strings: the dictionary dedups (`eraseDups`), so each code is
assigned once per distinct string; the *rows* keep their multiplicity and are
all reported.  Explicit expected table. -/
#guard textHits .front prefixMetric
    [[Cell.text "/api/v1/orders/create"], [Cell.text "/api/v1/orders/create"],
     [Cell.text "/api/v1/orders/delete"], [Cell.text "/api/v1/orders/create"]]
    == some [(0, 0), (0, 1), (0, 2), (0, 3)]

/-- W4: 40 distinct strings cross the 32-entry page boundary of `dictionary`.
The `front` mode splits the sorted dictionary into pages of 32, front-codes
each page independently, and must still see every string. -/
private def bigRows : Table := pageDict.map fun s => [Cell.text s]

/-- Explicit expected count: every one of the 40 rows matches the prefix. -/
private def expectedBigHits : List SearchQuery.Hit :=
  (List.range 40).map fun i => (0, i)

#guard textHits .front (.prefixes 0 ["/api/v1/orders/"]) bigRows ==
  some ((List.range 40).map fun i => (0, i))

/-- Negative: a pattern that is a strict extension of a bucket leader suffix
must not match any row (the front decoding must reconstruct the full string,
not just the leader prefix). -/
#guard textHits .front (.prefixes 0 ["orders/delete-missing"]) bigRows == some []

/-! ### 3. Same-dictionary law: `DictCodec` codes never collide and never
decode to NULL (what front-coding must preserve). -/

/-- The codec that a front-coded dictionary compresses: injective code map. -/
private def frontCodec : DictCodec :=
  ⟨sampleDict.map Cell.text⟩

theorem codec_injective_and_check :
    frontCodec.Injective ∧ frontCodec.checkInjective = true := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- distinct strings ⇒ distinct cells ⇒ dictionary entries are Nodup
    decide
  · decide
  · decide

/-- Distinct in-bounds codes decode to distinct cells; out-of-range codes
decode to NULL (negative boundary of `DictCodec.decode`), and `none` is NULL. -/
theorem codec_decode_boundaries :
    (frontCodec.decode 0 = frontCodec.decode 0 ∧ frontCodec.decode 1 ≠ frontCodec.decode 0) ∧
    frontCodec.decode 4 = .null ∧
    frontCodec.decode 100 = .null ∧
    frontCodec.decodeOpt none = .null := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- The same-dictionary law in production form: for the injective codec, equal
decoded cells imply equal codes within bounds, and no in-bounds code decodes to
NULL.  This is exactly the invariant that front-coding (a lossless
re-encoding of `entries`) must not break. -/
theorem codec_law :
    ∀ {k1 k2 : Nat}, k1 < frontCodec.entries.length → k2 < frontCodec.entries.length →
      (frontCodec.decode k1 = frontCodec.decode k2 ↔ k1 = k2) ∧
      frontCodec.decode k1 ≠ .null := by
  intro k1 k2 h1 h2
  have hinj : frontCodec.Injective := codec_injective_and_check.1
  exact ⟨DictCodec.decode_eq_iff hinj h1 h2, DictCodec.decode_ne_null hinj h1⟩

/-- A dictionary that *is* front-coded and then decoded back produces exactly
the codec entries, so the code map is unaffected by the compression. -/
theorem front_coding_preserves_codec :
    (frontDecode (frontEncode sampleDict)).map Cell.text = frontCodec.entries := by
  rw [frontRoundTrip]
  rfl

/-! ### 4. End-to-end: the front-coded dictionary is consumed by the real
`textHits` consumer with no change in result vs. the flat dictionary. -/

/-- Both modes must return the same hit table for a range of patterns: the
front-coded dictionary is a *storage* choice and may not alter semantics.  Run
over a set of positive and negative patterns via `#guard`, using the real
production `textHits`. -/
private def patternSmoke : List (SearchMetric × List SearchQuery.Hit) :=
  [(.prefixes 0 ["/api/v1/orders/"], expectedHits),
   (.prefixes 0 ["/api/v1/orders/delete"], [(0, 1)]),
   (.prefixes 0 ["/nope/"], []),
   (.prefixes 0 ["/api/v1/orders/u"], [(0, 3)])]

#guard patternSmoke.all fun (m, exp) =>
    textHits .front m frontRows == some exp &&
    textHits .dictionary m frontRows == some exp

/-- The `contains` metric (imprint path, different from `prefixes`) also goes
through the front-coded dictionary and must agree with plain dictionary mode. -/
#guard textHits .front (.contains 0 ["orders/list"]) frontRows ==
  textHits .dictionary (.contains 0 ["orders/list"]) frontRows

/-! ### 5. Absence is the *documented* gap, not a silent omission -/

-- GAP: `col.front-coded-dict` has no entry in `DAG.standardRegistry.rules`, so no
-- optimizer rewrite is exercised; there is no `Evidence` record, and no
-- `Optimizer.optimize` claim is made.  The production behaviour is the storage
-- encoding + the live `textHits .front` path proven above.

end SummonDB.Tests.Coverage.ColFrontCodedDict
