import SummonDB.Storage.Packed.Pages

namespace SummonDB.Storage.PackedIndex
open SearchQuery

/-- Half-open partitions (lower,upper] correspond to a strict comparison.
Only the partition containing a new pivot is inspected and rearranged. -/
structure Piece where
  lower : Option Int
  upper : Option Int
  points : List (Int × Nat)

def Piece.cut (p : Piece) (pivot : Int) : List Piece :=
  if p.lower.any (fun x => pivot ≤ x) || p.upper.any (fun x => x ≤ pivot) then [p]
  else
    let halves := p.points.partition (fun t => t.1 ≤ pivot)
    [⟨p.lower,some pivot,halves.1⟩, ⟨some pivot,p.upper,halves.2⟩]

structure Cracked where
  column : Nat
  rows : Table
  pieces : List Piece

def Cracked.build (c : Nat) (rows : Table) : Option Cracked := do
  guard (rows.all fun r => r.atCol c == .null || (integer (r.atCol c)).isSome)
  let pts := rows.zipIdx.filterMap fun e => (integer (e.1.atCol c)).map (fun x => (x,e.2))
  return ⟨c,rows,[⟨none,none,pts⟩]⟩

def Cracked.refine (d : Cracked) (pivot : Int) : Cracked :=
  {d with pieces := d.pieces.flatMap (fun p => p.cut pivot)}

/-- Return the refined index as well as the selected rows. A caller can
retain the immutable index for the next query. Recover source order by ID. -/
def Cracked.range (d : Cracked) (pivot : Int) : Cracked × Table :=
  let next := d.refine pivot
  let ids := next.pieces.flatMap fun piece =>
    if piece.lower.any (fun x => pivot ≤ x) then piece.points.map Prod.snd else []
  (next, byId d.rows (ids.mergeSort (fun i j => i ≤ j)))

def crack (indexes : List Cracked) (c : Nat) (bound : Cell) (rows : Table) : Option Table := do
  let pivot ← integer bound
  let index ← indexes.find? (fun d => d.column == c && d.rows == rows) <|> Cracked.build c rows
  return (index.range pivot).2

/-- Prefix matches occupy a contiguous interval of the lexicographic
dictionary. A lower-bound search avoids constructing a successor character,
including for maximal Unicode values and for the empty prefix. -/
structure TextOrder where
  col : Nat
  rows : Table
  terms : Array (String × Nat)

def TextOrder.build (col : Nat) (rows : Table) : TextOrder :=
  let words := rows.zipIdx.filterMap fun e => (textAt col e.1).map (fun s => (s,e.2))
  ⟨col, rows, (words.mergeSort (fun x y => x.1 ≤ y.1)).toArray⟩

def TextOrder.seek (idx : TextOrder) (pat : String) : Table :=
  let rec lower (lo hi : Nat) : Nat → Nat
    | 0 => lo
    | fuel+1 =>
      if lo ≥ hi then lo else
        let mid := (lo + hi) / 2
        let term := (idx.terms[mid]?.getD ("",0)).1
        if term < pat then lower (mid+1) hi fuel else lower lo mid fuel
  let start := lower 0 idx.terms.size (Nat.log2 idx.terms.size + 2)
  let rec collect (i : Nat) (out : List Nat) : Nat → List Nat
    | 0 => out
    | fuel+1 =>
      match idx.terms[i]? with
      | some (term,id) =>
        if term.startsWith pat then collect (i+1) (id :: out) fuel else out
      | none => out
  let ids := collect start [] (idx.terms.size - start)
  byId idx.rows (ids.mergeSort (fun i j => i ≤ j))

def stringRange (indexes : List TextOrder) (c : Nat) (pat : String) (rows : Table) : Table :=
  match indexes.find? (fun i => i.col == c && i.rows == rows) with
  | some idx => idx.seek pat
  | none => (TextOrder.build c rows).seek pat

def adaptiveRows (mode : RangeMode) (indexes : List Cracked) (ordered : List TextOrder)
    (p : Pred) (rows : Table) : Option Table :=
  match p with
  | .gt (.col c) (.lit v) =>
    if mode == .cracking then crack indexes c v rows else none
  | .eq (.call .startsWith (.col c) (.lit (.scalar (.text pat)))) (.lit (.scalar (.bool true)))
  | .eq (.lit (.scalar (.bool true))) (.call .startsWith (.col c) (.lit (.scalar (.text pat)))) =>
    some (stringRange ordered c pat rows)
  | _ => none

structure AnnPolicy where
  sampleSize : Nat := 64
  oversample : Nat := 4
  scale : Nat := 16
  predicateCost : Nat := 2
  componentCost : Nat := 4
  deriving Repr

/-- Compare filtering all rows before coarse distance computation with
evaluating the residual only on an oversampled candidate list. Cost
estimates affect placement, never the correctness of the admitted IDs. -/
def AnnPolicy.prefilter (policy : AnnPolicy) (p : Pred) (rows : Table)
    (dimensions cap : Nat) : Bool :=
  let sample := rows.take policy.sampleSize
  let n := rows.length
  let passing := if sample.isEmpty then n else n * sample.countP (test p) / sample.length
  let distanceCost := dimensions * policy.componentCost
  n * policy.predicateCost + passing * distanceCost <
    n * distanceCost + cap * policy.predicateCost

def AnnPolicy.prepare (policy : AnnPolicy) (q : SearchQuery) (rows : Table) :
    Option (Shortlist q rows) := do
  let .distance cols point _ := q.metric | none
  let some k := q.fetch | none
  guard (k > 0 && cols.length == point.length)
  let cap := min rows.length (k * max 1 policy.oversample)
  let pre := policy.prefilter q.residual rows cols.length cap
  let probe := (cols.zip point).map fun e => (e.1, Shortlist.quantize policy.scale e.2)
  let scored := rows.zipIdx.filterMap fun e =>
    if pre && !test q.residual e.1 then none else
      let d := probe.foldl (fun sum pair =>
        let x := Shortlist.quantize policy.scale ((e.1.atCol pair.1).number?.getD 0)
        sum + (x - pair.2).natAbs * (x - pair.2).natAbs) 0
      some (d,e)
  let nearest := (scored.mergeSort (fun x y => x.1 ≤ y.1)).take cap
  let shortlist := (nearest.map Prod.snd).mergeSort (fun x y => x.2 ≤ y.2)
  if he : q.rank (shortlist.filterMap q.hit) = q.ids rows then
    return ⟨shortlist,he⟩
  else none

/-- The remote partition supplies a certified lower score bound. In case
of ties local rows precede remote rows, matching the stable source order. -/
structure Locality (q : SearchQuery) (rows : Table) where
  nearby : Table
  remote : Table
  layout : rows = nearby ++ remote
  floorScore : ℚ
  remoteBound : ∀ h ∈ (remote.zipIdx (0 + nearby.length)).filterMap q.hit,
    floorScore ≤ h.1

def Locality.prepare (q : SearchQuery) (rows : Table) (count : Nat) (bound : ℚ) :
    Option (Locality q rows) :=
  let first := rows.take count
  let rest := rows.drop count
  if hb : ∀ h ∈ (rest.zipIdx (0 + first.length)).filterMap q.hit, bound ≤ h.1 then
    some ⟨first,rest,(List.take_append_drop count rows).symm,bound,hb⟩
  else none

private theorem saturated (x : Hit) (k : Nat) (buffer : List Hit)
    (hk : buffer.length = k) (hw : ∀ y ∈ buffer, y.1 ≤ x.1) :
    TopFetch.insertTopK competitive k x buffer = buffer := by
  subst k
  induction buffer with
  | nil => rfl
  | cons y ys ih =>
    have hy : competitive y x = true := decide_eq_true (hw y (List.mem_cons_self ..))
    simp only [List.length_cons, TopFetch.insertTopK, hy, ↓reduceIte]
    exact congrArg (y :: ·) (ih (fun z hz => hw z (List.mem_cons_of_mem y hz)))

private theorem skipRemote (k : Nat) (front tail : List Hit) (bound : ℚ)
    (full : (TopFetch.boundedTopK competitive k front).length = k)
    (good : ∀ y ∈ TopFetch.boundedTopK competitive k front, y.1 ≤ bound)
    (later : ∀ x ∈ tail, bound ≤ x.1) :
    TopFetch.boundedTopK competitive k (front ++ tail) =
      TopFetch.boundedTopK competitive k front := by
  unfold TopFetch.boundedTopK at *
  rw [List.foldl_append]
  induction tail with
  | nil => rfl
  | cons x xs ih =>
    have hx := later x (List.mem_cons_self ..)
    rw [List.foldl_cons, saturated x k _ full (fun y hy => le_trans (good y hy) hx)]
    exact ih (fun z hz => later z (List.mem_cons_of_mem _ hz))

/-- No evaluation of the remote rows occurs in this read path. A missing
bound or insufficient local hits defers to the normal search executor. -/
def Locality.tryLocal {q : SearchQuery} {rows : Table} (l : Locality q rows) :
    Option {ids : List Nat // ids = q.ids rows} := do
  let some k := q.fetch | none
  let hits := l.nearby.zipIdx.filterMap q.hit
  let first := TopFetch.boundedTopK competitive k hits
  if h : q.fetch = some k ∧ first.length = k ∧ ∀ y ∈ first, y.1 ≤ l.floorScore then
    return ⟨first.map Prod.snd, by
      have done := skipRemote k hits _ l.floorScore h.2.1 h.2.2 l.remoteBound
      unfold SearchQuery.ids
      rw [l.layout, List.zipIdx_append, List.filterMap_append, ← topHits_eq]
      unfold topHits
      rw [h.1]
      exact congrArg (List.map Prod.snd) done.symm⟩
  else none

end SummonDB.Storage.PackedIndex
