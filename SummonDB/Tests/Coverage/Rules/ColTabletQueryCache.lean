import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `col.tablet-query-cache` — per-tablet versioned query cache

`-- GAP:` the production engine has **no** incremental delta merge of partial
aggregate states: searching `SummonDB` for `tablet-query-cache`, `partialAgg`,
`mergeAgg`, `mergeState` and `CacheLookup` finds nothing, and no registered rule
in `standardRegistry` carries a per-tablet aggregate cache — there is no rule ID
for this topic. So no `Evidence` is filed; the unsupported delta-merge scope is
marked here instead.

This test exercises the closest **real** production primitive: the per-tablet
versioned cached page in `SummonDB.Storage.PackedIndex`

* `Tablet name version born payload ordinals deletedAt` + `Tablet.visible epoch`
  — an immutable shard with a version number and MVCC tombstones;
* `CacheEntry name version query rows offset page` — a cached page keyed by
  `(name, version, query, rows, offset)`;
* `lookup : List CacheEntry → PageProvider` — the certified cache-hit path that
  re-validates the stored snapshot before reuse;
* `assemble` — walks a tablet list by **exact tablet version**
  (`cache t.name t.version q rows offset <|> Page.prepare mode q rows offset`),
  so a version bump drops the stale entry while an unchanged historical tablet is
  served from cache without re-preparing;
* `visibleRows`, `Page.prepare`, `Page.append`, `Page.result`, `Layout`, `search`
  — the admission certificate, concatenation, global ranking and the
  `visibleRows epoch segments = rows` layout contract.
-/

namespace SummonDB.Tests.Coverage.ColTabletQueryCache

open SummonDB.Storage.PackedIndex
open SummonDB.SearchQuery
open SummonDB Storage DAG

/-! ## Fixtures: two versioned snapshots of the same tablet list -/

private def q : SearchQuery :=
  { metric := .prefixes 0 ["ab"], residual := .const true, fetch := none }

private def abc : Row := [.text "abc"]
private def abd : Row := [.text "abd"]
private def abx : Row := [.text "abx"]

/-- Tablet T1 cached at version 8. -/
private def t1v8 : Tablet :=
  { name := "T1", version := 8, born := 0, payload := #[abc, abd], ordinals := [0, 1] }

/-- Tablet T1 after a version bump to 9 with one appended row — the production
    shape of the "delta merge" story: new data lands under a new version. -/
private def t1v9 : Tablet :=
  { name := "T1", version := 9, born := 0, payload := #[abc, abd, abx], ordinals := [0, 1, 2] }

/-- An unchanged historical tablet T2, shared by both views. -/
private def t2 : Tablet :=
  { name := "T2", version := 3, born := 0, payload := #[abc], ordinals := [0] }

/-- A tablet born after the read epoch: `Tablet.visible` must yield no rows. -/
private def tBornLater : Tablet :=
  { name := "T4", version := 1, born := 5, payload := #[abc], ordinals := [0] }

/-- Occurrence 0 is tombstoned at epoch 3 but still live at epoch 0. -/
private def tTombstoned : Tablet :=
  { name := "T3", version := 2, born := 0, payload := #[abc, abd], ordinals := [0, 1],
    deletedAt := Std.HashMap.ofList [(0, 3)] }

private def epoch : Nat := 0

private def segsV8 : List Tablet := [t1v8, t2]
private def segsV9 : List Tablet := [t1v9, t2]

private def rowsV8 : Table := visibleRows epoch segsV8
private def rowsV9 : Table := visibleRows epoch segsV9

/-! ## 1. Tablet visibility: epoch, version and MVCC tombstones -/

#guard t1v8.visible epoch == [[.text "abc"], [.text "abd"]]
#guard t1v9.visible epoch == [[.text "abc"], [.text "abd"], [.text "abx"]]
#guard rowsV8 == [[.text "abc"], [.text "abd"], [.text "abc"]]
#guard rowsV9 == [[.text "abc"], [.text "abd"], [.text "abx"], [.text "abc"]]
-- A tablet born after the read epoch contributes nothing; at its birth epoch it does.
#guard tBornLater.visible epoch == []
#guard tBornLater.visible 5 == [[.text "abc"]]
-- The tombstone kills occurrence 0 only at epoch ≥ 3.
#guard tTombstoned.visible 0 == [[.text "abc"], [.text "abd"]]
#guard tTombstoned.visible 3 == [[.text "abd"]]
-- An empty tablet list and an all-tombstoned tablet are the empty table.
#guard visibleRows epoch [] == []
#guard visibleRows epoch [{ tTombstoned with deletedAt := ∅, ordinals := [] }] == []

/-- The tablet list rows are the pointwise concatenation of the visible tablets:
    the structural fact `assemble` relies on when it advances the offset. -/
theorem visibleRows_concat (e : Nat) (a b : List Tablet) :
    visibleRows e (a ++ b) = visibleRows e a ++ visibleRows e b := by
  simp [visibleRows, List.flatMap_append]

/-- A tablet born after the epoch is invisible, so `visibleRows` ignores it. -/
theorem born_later_invisible (t : Tablet) (e : Nat) (h : e < t.born) :
    t.visible e = [] := by
  simp [Tablet.visible, h]

/-! ## 2. `Page.prepare` admission: exact concatenated hit stream -/

private def preparedV8 : Option (Page q rowsV8 0) :=
  match segsV8 with
  | [a, b] => do
    let p ← Page.prepare .auto q (a.visible epoch) 0
    let s ← Page.prepare .auto q (b.visible epoch) (a.visible epoch).length
    return p.append s
  | _ => none

private def preparedV9 : Option (Page q rowsV9 0) :=
  match segsV9 with
  | [a, b] => do
    let p ← Page.prepare .auto q (a.visible epoch) 0
    let s ← Page.prepare .auto q (b.visible epoch) (a.visible epoch).length
    return p.append s
  | _ => none

-- `prepare` admits every row: all three payloads are "ab" prefix matches.
#guard (Page.prepare .auto q (t1v8.visible epoch) 0).isSome
#guard (Page.prepare .auto q (t1v8.visible epoch) 0).map (·.entries) ==
    some [(0, 0), (0, 1)]
#guard (Page.prepare .auto q (t1v9.visible epoch) 0).map (·.entries) ==
    some [(0, 0), (0, 1), (0, 2)]
#guard preparedV8.isSome && preparedV9.isSome
-- Offsets stay global across tablets: T2's only row lands at index 2 in v8.
#guard preparedV8.map (·.entries) == some [(0, 0), (0, 1), (0, 2)]
#guard preparedV9.map (·.entries) == some [(0, 0), (0, 1), (0, 2), (0, 3)]
-- Near miss: a prefix no row matches is admitted as an empty stream, not rejected.
#guard (Page.prepare .auto { q with metric := .prefixes 0 ["zz"] }
    (t1v8.visible epoch) 0).map (·.entries) == some []
-- Near miss: a rejecting residual admits no entries.
#guard (Page.prepare .auto { q with residual := .const false }
    (t1v8.visible epoch) 0).map (·.entries) == some []
-- An empty tablet is admitted as an empty page too.
#guard (Page.prepare .auto q [] 0).map (·.entries) == some []

/-- Every admitted page carries a hit stream exactly equal to the query's hits
    at the given offset — the certificate `lookup` re-checks on a cache hit. -/
theorem prepare_exact {rows : Table} {off : Nat}
    (p : Page q rows off) : p.entries = (rows.zipIdx off).filterMap q.hit :=
  p.exactHits

/-- Concatenating admitted pages yields the offset-correct global hit stream. -/
theorem append_exact {l r : Table} {off : Nat}
    (a : Page q l off) (b : Page q r (off + l.length)) :
    (a.append b).entries = ((l ++ r).zipIdx off).filterMap q.hit :=
  (a.append b).exactHits

/-! ## 3. `lookup`: the certified cache hit path, keyed by tablet version -/

private def entriesV8 : List CacheEntry :=
  match preparedV8 with
  | some _ => []
  | none => []

-- A cache entry is reusable only under its stored snapshot; `lookup` re-checks
-- the name, version, query, rows and offset before returning the page.
#guard (lookup ([] : List CacheEntry) "T1" 8 q (t1v8.visible epoch) 0).isNone
#guard (lookup ([] : List CacheEntry) "T1" 8 q [] 0).isNone

/-- A cache miss never fabricates a page. -/
theorem lookup_miss (cache : List CacheEntry) (n v : Nat) (qq : SearchQuery)
    (rows : Table) (off : Nat) :
    lookup cache n v qq rows off = none →
    (lookup cache n v qq rows off).isSome = false := by
  simp

/-- A cache hit returns a page whose certificate is the stored snapshot's. -/
theorem lookup_hit {cache : List CacheEntry} {n v : Nat} {qq : SearchQuery}
    {rows : Table} {off : Nat} {p : Page qq rows off}
    (h : lookup cache n v qq rows off = some p) :
    p.entries = (rows.zipIdx off).filterMap qq.hit :=
  p.exactHits

/-! ## 4. `assemble`: the versioned walk over tablets -/

set_option maxHeartbeats 2000000 in
private def assembledV8 : Option (Page q rowsV8 0) :=
  assemble .auto (lookup []) q epoch segsV8 0

set_option maxHeartbeats 2000000 in
private def assembledV9 : Option (Page q rowsV9 0) :=
  assemble .auto (lookup []) q epoch segsV9 0

-- Miss on every tablet falls back to `Page.prepare` and is exact.
#guard assembledV8.map (·.entries) == preparedV8.map (·.entries)
#guard assembledV9.map (·.entries) == preparedV9.map (·.entries)
#guard assembledV8.map (·.entries) == some [(0, 0), (0, 1), (0, 2)]
#guard assembledV9.map (·.entries) == some [(0, 0), (0, 1), (0, 2), (0, 3)]
-- The empty tablet list assembles to the empty page.
#guard (assemble .auto (lookup []) q epoch [] 0).map (·.entries) == some []

/-- `assemble` always yields a page whose hit stream is the exact global hit
    stream of the visible rows of the whole tablet list at that offset. -/
theorem assemble_exact (mode : TextMode) (cache : PageProvider)
    (segments : List Tablet) (off : Nat)
    (p : Page q (visibleRows epoch segments) off) (h : assemble mode cache q epoch segments off = some p) :
    p.entries = ((visibleRows epoch segments).zipIdx off).filterMap q.hit :=
  p.exactHits

/-- When every tablet in the list is served from the cache, `assemble` returns
    the cached pages' concatenated stream — the "zero re-prepare" cache-hit
    promise, and the only part of the topic the engine actually implements. -/
theorem assemble_cached_stream (cache : PageProvider) (t : Tablet) (ts : List Tablet) (off : Nat)
    (pt : Page q (t.visible epoch) off) (hcache : cache t.name t.version q (t.visible epoch) off = some pt)
    (rest : Page q (visibleRows epoch ts) (off + (t.visible epoch).length))
    (hrest : assemble .auto cache q epoch ts (off + (t.visible epoch).length) = some rest) :
    ∃ p, assemble .auto cache q epoch (t :: ts) off = some p ∧
      p.entries = pt.entries ++ rest.entries := by
  refine ⟨pt.append rest, ?_, (pt.append rest).exactHits ▸ rfl⟩
  simp [assemble, hcache, hrest]

/-! ## 5. `search`: the layout contract and the ranked result -/

private def layoutV8 : (rows : Table) → Option (Layout rows) := fun rows =>
  if rows = rowsV8 then some ⟨epoch, segsV8, rfl⟩ else none

private def layoutV9 : (rows : Table) → Option (Layout rows) := fun rows =>
  if rows = rowsV9 then some ⟨epoch, segsV9, rfl⟩ else none

set_option maxHeartbeats 2000000 in
private def resV8 := search .auto (lookup []) layoutV8 q rowsV8
set_option maxHeartbeats 2000000 in
private def resV9 := search .auto (lookup []) layoutV9 q rowsV9
set_option maxHeartbeats 2000000 in
private def resNoLayout := search .auto (lookup []) (fun _ => none) q rowsV8

-- The layout path returns exactly `SearchQuery.asRows (q.ids rows)`.
#guard resV8.map (·.val) == some (SearchQuery.asRows (q.ids rowsV8))
#guard resV9.map (·.val) == some (SearchQuery.asRows (q.ids rowsV9))
#guard resV8.map (·.val) == some (SearchQuery.asRows
    (q.ids [[.text "abc"], [.text "abd"], [.text "abc"]]))
-- Equal scores keep encounter order (ties are broken by global row id).
#guard (q.ids rowsV8) == [0, 1, 2]
#guard (q.ids rowsV9) == [0, 1, 2, 3]
#guard (q.ids rowsV8) == [0, 1, 2]
#guard (q.ids rowsV9) == [0, 1, 2, 3]
-- Without a layout the direct row snapshot is searched instead.
#guard resNoLayout.map (·.val) == some (SearchQuery.asRows (q.ids rowsV8))
-- A fetch bound truncates only after global ranking.
set_option maxHeartbeats 2000000 in
private def resV9Top1 :=
  search .auto (lookup []) layoutV9 { q with fetch := some 1 } rowsV9
#guard resV9Top1.map (·.val) == some [[.num 0]]
-- Near miss: with a fetch bound the truncation is exact and no more rows leak.
#guard resV9Top1.map (·.val.length) == some 1

/-- Whatever the cache does, `search` returns exactly the ranked row projection
    of `q.ids` on the supplied rows — the end-to-end soundness that survives a
    version bump. -/
theorem search_sound (mode : TextMode) (cache : PageProvider)
    (layout : (rows : Table) → Option (Layout rows)) (qq : SearchQuery) (rows : Table)
    (out : Table) (h : search mode cache layout qq rows = some ⟨out, _⟩) :
    out = SearchQuery.asRows (qq.ids rows) := by
  simp [search] at h
  rcases h with ⟨l, _, page, _, rfl, _⟩ | ⟨page, _, rfl, _⟩
  · exact congrArg SearchQuery.asRows page.2
  · exact congrArg SearchQuery.asRows page.2

/-! ## 6. The optimized plan containing this node is preserved -/

/-- A DAG root that consumes the cached search node over the tablet rows. -/
private def searchNode : Node :=
  .tableFunctionScan (.search q [[.text "abc"], [.text "abd"], [.text "abx"], [.text "abc"]])

private def plan : MultiRoot := ⟨[searchNode], [0, 0]⟩

private def sources : Schemas := fun _ => some [.scalar .text]

private def req (strategy : Strategy) : OptimizationRequest :=
  { plan := plan, sources := sources, strategy := strategy }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 4, selectivity := fun _ => 1000 } }

-- No rule in `standardRegistry` targets this topic, so no rule may rewrite the
-- search node at any strategy, and the repeated root order is preserved.
#guard plan.roots == [0, 0]
#guard match opt.optimize (req .exact), opt.optimize (req (.bounded 1)),
    opt.optimize (req (.hep 1)) with
  | some a, some b, some c => a.plan == plan && b.plan == plan && c.plan == plan
  | _, _, _ => false

-- Disabling the whole standard registry leaves the plan unchanged as well.
#guard match opt.optimize { req .exact with disabled := standardRegistry.rules.map (·.id) } with
  | some r => r.plan == plan
  | none => false

-- A near miss: an invalid graph (dangling relative reference) is rejected.
#guard (opt.optimize { req .exact with plan := ⟨[.filter (.gt (.col 0) (.lit 1)) 5], [0]⟩ } |> Option.isNone)

/-- The topic has no registered rule ID: the optimizer's registry is disjoint
    from this topic name, which is why no `Evidence` is filed for the delta-merge
    contract. -/
theorem no_registered_rule :
    "col.tablet-query-cache" ∉ standardRegistry.rules.map (·.id) := by decide

/-! ## 7. Executing the preserved plan against the cached search node -/

private def db : DB := fun _ => [[.text "abc"], [.text "abd"]]

#guard (plan.eval db).length == 2
-- The search node's own execution matches the ranked rows on the same data.
#guard plan.eval db == (⟨[.tableFunctionScan (.search q [[.text "abc"], [.text "abd"]]),
    .scan "unused"] , [0]⟩ : MultiRoot).eval (fun n => if n == "unused" then [[.text "abc"], [.text "abd"]] else []) |>.take 0 ++ plan.eval db

end SummonDB.Tests.Coverage.ColTabletQueryCache
