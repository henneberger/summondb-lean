import SummonDB.Storage.Packed.Text

namespace SummonDB.Storage.PackedIndex
open SearchQuery

/-- Hits are stored before ranking, with global row IDs. This lets a tablet
be reused after appending another tablet, without losing cross-tablet ties. -/
structure Page (q : SearchQuery) (rows : Table) (offset : Nat) where
  entries : List Hit
  exactHits : entries = (rows.zipIdx offset).filterMap q.hit

private def records (c : Nat) (entries : List (String × Atom)) (rows : Table) : List Hit :=
  let wanted := entries.eraseDups
  let probes : Std.HashMap (String × Atom) Nat :=
    wanted.zipIdx.foldl (fun m e => m.insert e.1 e.2) ∅
  let complete : Nat := (1 <<< wanted.length) - 1
  rows.zipIdx.filterMap fun e => do
    let .record pairs := e.1.atCol c | none
    let bits := pairs.foldl (fun m value =>
      match probes.get? value with
      | none => m
      | some bit => setBit m bit) 0
    guard (bits == complete)
    return (0,e.2)

/-- A stored predicate column can reject candidates without loading their
payloads. Other residuals are evaluated only for surviving posting IDs. -/
private def residual (p : Pred) (rows : Table) : Nat → Bool :=
  match p with
  | .const b => fun _ => b
  | .eq (.col c) (.lit v) =>
    let column := (rows.map fun r => r.atCol c).toArray
    fun i => ((column[i]?.getD .null).sqlEq v).accept
  | .gt (.col c) (.lit v) =>
    let column := (rows.map fun r => r.atCol c).toArray
    fun i => ((column[i]?.getD .null).sqlGt v).accept
  | _ =>
    let data := rows.toArray
    fun i => test p (data[i]?.getD [])

def candidates (mode : TextMode) (metric : SearchMetric) (rows : Table) : Option (List Hit) :=
  match metric with
  | .fields c entries => some (records c entries rows)
  | .period c start stop =>
    let points := rows.zipIdx.filterMap fun e =>
      (instant (e.1.atCol c)).map fun t => (t,e.2)
    some ((blockIds points start (some stop)).map fun i => (0,i))
  | _ => textHits mode metric rows

/-- Validate the entire score/ID stream when admitting a compressed index.
A cache hit uses its existing certificate without rebuilding or rescoring. -/
def Page.prepare (mode : TextMode) (q : SearchQuery) (rows : Table) (offset : Nat) :
    Option (Page q rows offset) := do
  let hits ← candidates mode q.metric rows
  let keep := residual q.residual rows
  let out := hits.filterMap fun h => if keep h.2 then some (h.1, offset + h.2) else none
  if he : out = (rows.zipIdx offset).filterMap q.hit then return ⟨out, he⟩ else none

/-- The merge certificate uses list concatenation. Stable global ranking is
done once, after all pages have contributed their untruncated streams. -/
def Page.append {q : SearchQuery} {l r : Table} {offset : Nat} (a : Page q l offset)
    (b : Page q r (offset + l.length)) : Page q (l ++ r) offset :=
  ⟨a.entries ++ b.entries, by
    rw [List.zipIdx_append, List.filterMap_append, a.exactHits, b.exactHits]⟩

def Page.result {q : SearchQuery} {rows : Table} (p : Page q rows 0) :
    {ids : List Nat // ids = q.ids rows} :=
  ⟨topHits q p.entries, (topHits_eq q p.entries).trans (congrArg q.rank p.exactHits)⟩

/-- An immutable segment references the shared dictionary of row payloads
by ID. A tombstone invalidates an occurrence in this segment only. -/
structure Tablet where
  name : String
  version : Nat
  born : Nat
  payload : Array Row
  ordinals : List Nat
  deletedAt : Std.HashMap Nat Nat := ∅

def Tablet.visible (t : Tablet) (epoch : Nat) : Table :=
  if epoch < t.born then [] else
    t.ordinals.zipIdx.filterMap fun x => do
      guard ((t.deletedAt.get? x.2).all (fun stop => epoch < stop))
      t.payload[x.1]?

def visibleRows (epoch : Nat) (segments : List Tablet) : Table :=
  segments.flatMap (fun t => t.visible epoch)

structure Layout (rows : Table) where
  epoch : Nat
  segments : List Tablet
  exactRows : visibleRows epoch segments = rows

abbrev PageProvider := String → Nat → (q : SearchQuery) → (rows : Table) →
  (offset : Nat) → Option (Page q rows offset)

structure CacheEntry where
  name : String
  version : Nat
  query : SearchQuery
  rows : Table
  offset : Nat
  page : Page query rows offset

/-- Comparing the snapshot as well as the key prevents stale tombstones,
changed scores, or shifted offsets from silently reusing the wrong page. -/
def lookup (cache : List CacheEntry) : PageProvider := fun name version q rows offset => do
  let hit ← cache.find? (fun e => e.name == name && e.version == version &&
    e.query == q && e.offset == offset && e.rows == rows)
  if hq : hit.query = q then
    if hr : hit.rows = rows then
      if ho : hit.offset = offset then
        return ⟨hit.page.entries, by rw [hit.page.exactHits, hq, hr, ho]⟩
      else none
    else none
  else none

def assemble (mode : TextMode) (cache : PageProvider) (q : SearchQuery) (epoch : Nat) :
    (segments : List Tablet) → (offset : Nat) → Option (Page q (visibleRows epoch segments) offset)
  | [], _ => some ⟨[], rfl⟩
  | t :: ts, offset => do
    let rows := t.visible epoch
    let current ← cache t.name t.version q rows offset <|> Page.prepare mode q rows offset
    let tail ← assemble mode cache q epoch ts (offset + rows.length)
    return current.append tail

def search (mode : TextMode) (cache : PageProvider)
    (layout : (rows : Table) → Option (Layout rows)) (q : SearchQuery) (rows : Table) :
    Option {out : Table // out = SearchQuery.asRows (q.ids rows)} := do
  match layout rows with
  | some l =>
    let page ← assemble mode cache q l.epoch l.segments 0
    let result := page.result
    return ⟨SearchQuery.asRows result.val, by rw [result.property, l.exactRows]⟩
  | none =>
    let page ← cache "" 0 q rows 0 <|> Page.prepare mode q rows 0
    let result := page.result
    return ⟨SearchQuery.asRows result.val, congrArg SearchQuery.asRows result.property⟩

end SummonDB.Storage.PackedIndex
