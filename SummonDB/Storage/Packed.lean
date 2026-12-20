import SummonDB.Storage.Packed.Adaptive
import SummonDB.Storage.Packed.Selection

namespace SummonDB.Storage
open DAG PackedIndex

/-- Prepared pages and selections may be reused without rerunning their
admission checks. Set prepareMissing to false for a cache-only read path. -/
structure Packed where
  text : TextMode := .auto
  numeric : RangeMode := .auto
  keys : List KeyBlock := []
  cracks : List Cracked := []
  prefixes : List TextOrder := []
  ann : AnnPolicy := {}
  shortlists : (q : SearchQuery) → (rows : Table) → Option (Shortlist q rows) := fun _ _ => none
  locality : (q : SearchQuery) → (rows : Table) → Option (Locality q rows) := fun _ _ => none
  selections : List Selection := []
  pages : List CacheEntry := []
  layout : (rows : Table) → Option (Layout rows) := fun _ => none
  fragments : (rows : Table) → Option (SourceBlocks rows) := fun _ => none
  chains : List Chain := []
  coalesceGap : Nat := 1
  prepareMissing : Bool := true

namespace Packed

def filter (a : Packed) (p : Pred) (rows : Table) :
    Option {out : Table // out = rows.filter (test p)} := do
  if let some hit := a.selections.findSome? (fun s => s.read p rows) then return hit
  if let some hit := a.keys.findSome? (fun b => b.read p rows) then return hit
  if let some parts := a.fragments rows then return partitioned parts p
  guard a.prepareMissing
  let out ← adaptiveRows a.numeric a.cracks a.prefixes p rows <|> selectRows a.numeric a.keys p rows
  if he : out = rows.filter (test p) then return ⟨out,he⟩ else none

private def projected (a : Packed) (p : Pred) (es : List Expr) (rows : Table) :
    Option {out : Table // out = (rows.filter (test p)).map (SummonDB.project es)} := do
  if let some parts := a.fragments rows then
    let out := gatherParts parts.parallel a.coalesceGap parts.blocks p es
    if h : out = (rows.filter (test p)).map (SummonDB.project es) then return ⟨out,h⟩
    else none
  else
    let accepted ← a.filter p rows
    return ⟨accepted.val.map (SummonDB.project es), congrArg (List.map (SummonDB.project es))
      accepted.property⟩

private def ranked (a : Packed) (q : SearchQuery) (rows : Table) :
    Option {out : Table // out = SearchQuery.asRows (q.ids rows)} := do
  if let some localHit := (a.locality q rows).bind (fun l => l.tryLocal) then
    return ⟨SearchQuery.asRows localHit.val, congrArg SearchQuery.asRows localHit.property⟩
  match q.metric with
  | .sample .. => none
  | .distance .. => do
    let shortlist ← a.shortlists q rows <|>
      (if a.prepareMissing then a.ann.prepare q rows else none)
    let hits := shortlist.candidates.filterMap q.hit
    return ⟨SearchQuery.asRows (topHits q hits),
      congrArg SearchQuery.asRows ((topHits_eq q hits).trans shortlist.complete)⟩
  | _ =>
    if a.prepareMissing then PackedIndex.search a.text (PackedIndex.lookup a.pages) a.layout q rows
    else do
      let page ← PackedIndex.lookup a.pages "" 0 q rows 0
      let result := page.result
      return ⟨SearchQuery.asRows result.val, congrArg SearchQuery.asRows result.property⟩

/-- Every successful branch delivers the exact physical row stream. A
missing index, unsupported operator or invalid candidate falls through to
the caller's ordinary executor. -/
def offer (a : Packed) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .tableFunctionScan (.search q rows) => a.ranked q rows
  | .filter p i => a.filter p (get i)
  | .project es i =>
    if a.prepareMissing then projection a.chains es (get i) else none
  | .calc p es i => a.projected p es (get i)
  | _ => none

end Packed
end SummonDB.Storage
