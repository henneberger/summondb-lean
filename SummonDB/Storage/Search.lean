import SummonDB.Metadata.Ordering.TopK
import SummonDB.Semantics.Evaluation

namespace SummonDB.Storage
open DAG SearchQuery

def competitive (a b : Hit) := decide (a.1 ≤ b.1)

def topHits (q : SearchQuery) (hits : List Hit) : List Nat :=
  match q.fetch with
  | none => (hits.mergeSort competitive).map Prod.snd
  | some n => (TopFetch.boundedTopK competitive n hits).map Prod.snd

theorem topHits_eq (q : SearchQuery) (hits : List Hit) :
    topHits q hits = q.rank hits := by
  have tr : ∀ a b c, competitive a b → competitive b c → competitive a c := by
    simp only [competitive, decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have tot : ∀ a b, (competitive a b || competitive b a) = true := by
    intro a b
    simpa [competitive] using le_total a.1 b.1
  unfold topHits SearchQuery.rank
  cases q.fetch with
  | none => rfl
  | some n =>
    show List.map Prod.snd (TopFetch.boundedTopK competitive n hits) =
      List.take n (List.map Prod.snd (hits.mergeSort competitive))
    rw [TopFetch.boundedTopK_eq_take_mergeSort tr tot, List.map_take]

structure PostingList (m : SearchMetric) (rows : Table) where
  entries : List (Row × Hit)
  valid : entries = rows.zipIdx.filterMap (fun x =>
    (m.score x.1).map fun score => (x.1,score,x.2))

namespace PostingList

def build (m : SearchMetric) (rows : Table) : PostingList m rows :=
  ⟨rows.zipIdx.filterMap (fun x => (m.score x.1).map fun score => (x.1,score,x.2)), rfl⟩

def residual {m : SearchMetric} {rows : Table} (idx : PostingList m rows) (p : Pred) :=
  idx.entries.filterMap fun x => if test p x.1 then some x.2 else none

theorem residual_eq (q : SearchQuery) (t : Table) (idx : PostingList q.metric t) :
    idx.residual q.residual = t.zipIdx.filterMap q.hit := by
  rw [residual, idx.valid]
  generalize t.zipIdx = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : q.metric.score x.1 <;> cases ht : test q.residual x.1 <;>
      simp [List.filterMap_cons, h, ht, SearchQuery.hit, ih, guard]

end PostingList

structure Shortlist (q : SearchQuery) (rows : Table) where
  candidates : List (Row × Nat)
  complete : q.rank (candidates.filterMap q.hit) = q.ids rows

namespace Shortlist

def check (q : SearchQuery) (rows : Table) (keep : Row → Bool) :
    Option (Shortlist q rows) :=
  let xs := rows.zipIdx.filter fun x => keep x.1
  if h : q.rank (xs.filterMap q.hit) = q.ids rows then some ⟨xs,h⟩ else none

def quantize (scale : Nat) (v : ℚ) : Int :=
  (v.num * (scale + 1 : Nat)) / (v.den : Int)

def vector (q : SearchQuery) (rows : Table) (scale cap : Nat) :
    Option (Shortlist q rows) := do
  let .distance cols point _ := q.metric | none
  let coarse := fun r => (cols.zip point).foldl (fun d pair =>
    let x := quantize scale ((Row.atCol r pair.1).number?.getD 0)
    let y := quantize scale pair.2
    d + (x-y).natAbs * (x-y).natAbs) 0
  let first := (rows.map coarse).mergeSort (fun a b => decide (a ≤ b))
  let bound ← first[cap-1]?
  check q rows fun r => decide (coarse r ≤ bound)

def digrams (s : String) := s.toList.zip (s.toList.drop 1)

def imprints (q : SearchQuery) (rows : Table) : Option (Shortlist q rows) := do
  let .contains c patterns := q.metric | none
  let required := patterns.map digrams
  check q rows fun r => match r.atCol c with
    | .scalar (.text s) =>
      let seen := digrams s
      required.any fun pairs => pairs.all seen.contains
    | _ => false

end Shortlist

structure SearchAccess where
  postings : (m : SearchMetric) → (rows : Table) → Option (PostingList m rows) := fun _ _ => none
  shortlist : (q : SearchQuery) → (rows : Table) → Option (Shortlist q rows) := fun _ _ => none
  cache : (q : SearchQuery) → (rows : Table) → Option {ids : List Nat // ids = q.ids rows} :=
    fun _ _ => none

def SearchAccess.lookup (a : SearchAccess) (q : SearchQuery) (rows : Table) :
    {ids : List Nat // ids = q.ids rows} :=
  match a.cache q rows with
  | some hit => hit
  | none =>
    match a.postings q.metric rows with
    | some idx => ⟨topHits q (idx.residual q.residual), by
        rw [topHits_eq, PostingList.residual_eq]; rfl⟩
    | none =>
      match a.shortlist q rows with
      | some idx => ⟨topHits q (idx.candidates.filterMap q.hit), (topHits_eq ..).trans idx.complete⟩
      | none => ⟨topHits q (rows.zipIdx.filterMap q.hit), topHits_eq ..⟩

def SearchAccess.offer (a : SearchAccess) (db : DB) (get : Nat → Table) (n : Node) :
    Option {out : Table // out = n.exec db get} :=
  match n with
  | .tableFunctionScan (.search q t) =>
    let hit := a.lookup q t
    some ⟨SearchQuery.asRows hit.val, congrArg SearchQuery.asRows hit.property⟩
  | _ => none

end SummonDB.Storage
