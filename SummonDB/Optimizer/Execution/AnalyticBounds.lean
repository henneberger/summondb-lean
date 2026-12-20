import SummonDB.Metadata.Ordering.TopK
import SummonDB.Rules.Aggregate.Combine
import SummonDB.Storage.Encoding.Shared

namespace SummonDB.Physical.Analytic
open DAG Storage

def precedes (ks : List SortKey) (a b : Row) := compareRows a b ks != .gt

/-- A segment's most competitive key. Earlier rows win ties, so a segment
    cannot improve a buffer whose entries all outrank this boundary. -/
structure Page (ks : List SortKey) where
  rows : Table
  best : Row
  bound : ∀ a, precedes ks a best = true → ∀ x ∈ rows, precedes ks a x = true

def Page.constant (ks : List SortKey) (r : Row) (n : Nat) : Page ks :=
  ⟨List.replicate n r, r, by
    intro a ha x hx
    have he : x = r := (List.mem_replicate.mp hx).2
    subst x
    exact ha⟩

/-- Constant-key segments may have arbitrary payloads. Validate the key once
    at ingestion, leaving one comparison per incumbent at query time. -/
def Page.cluster (k : SortKey) (rows : Table) : Option (Page [k]) := do
  let best ← rows.head?
  if h : rows.all (fun x => Row.atCol x k.col == Row.atCol best k.col) then
    return ⟨rows,best,by
      intro a ha x hx
      have he : Row.atCol x k.col = Row.atCol best k.col :=
        eq_of_beq (List.all_eq_true.mp h _ hx)
      simpa only [precedes,compareRows,SortKey.compareRows,he] using ha⟩
  else none

private theorem noInsert (ks : List SortKey) (x : Row) (acc : Table) (k : Nat)
    (len : acc.length = k) (h : ∀ a ∈ acc, precedes ks a x = true) :
    TopFetch.insertTopK (precedes ks) k x acc = acc := by
  subst k
  induction acc with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.length_cons, TopFetch.insertTopK, h a List.mem_cons_self, ↓reduceIte]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private def feed (ks : List SortKey) (k : Nat) (acc rows : Table) :=
  rows.foldl (fun buf x => TopFetch.insertTopK (precedes ks) k x buf) acc

private theorem uncompetitive (ks : List SortKey) (k : Nat) (acc rows : Table)
    (len : acc.length = k) (h : ∀ x ∈ rows, ∀ a ∈ acc, precedes ks a x = true) :
    feed ks k acc rows = acc := by
  unfold feed
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, noInsert ks x acc k len (h x List.mem_cons_self)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Each page sees the updated buffer from all preceding drivers. A rejected
    page contributes neither rows nor comparisons beyond its best key. -/
def fromPages (ks : List SortKey) (k : Nat) (acc : Table) : List (Page ks) → Table
  | [] => acc
  | p :: ps =>
    if acc.length == k && acc.all (fun a => precedes ks a p.best) then fromPages ks k acc ps
    else fromPages ks k (feed ks k acc p.rows) ps

theorem fromPages_eq (ks : List SortKey) (k : Nat) (acc : Table) (ps : List (Page ks)) :
    fromPages ks k acc ps = feed ks k acc (ps.flatMap Page.rows) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, fromPages]
    have hs : feed ks k acc (p.rows ++ ps.flatMap Page.rows) =
        feed ks k (feed ks k acc p.rows) (ps.flatMap Page.rows) := List.foldl_append
    rw [hs]
    split
    · next h =>
      obtain ⟨len,hb⟩ := (Bool.and_eq_true _ _).mp h
      rw [uncompetitive ks k acc p.rows (eq_of_beq len)
        (fun x hx a ha => p.bound a (List.all_eq_true.mp hb a ha) x hx)]
      exact ih _
    · exact ih _

abbrev PageProvider := (ks : List SortKey) → (rows : Table) →
  Option {ps : List (Page ks) // ps.flatMap Page.rows = rows}

/-- Preserve source order across drivers. Their page boundaries can vary
    independently without resetting the incumbent Top-N buffer. -/
def drivers (supply : (ks : List SortKey) → (rows : Table) →
    Option {ds : List (List (Page ks)) // ds.flatten.flatMap Page.rows = rows}) : PageProvider :=
  fun ks rows => (supply ks rows).map fun ds => ⟨ds.val.flatten,ds.property⟩

def bounded (pages : PageProvider) (ks : List SortKey) (off len : Nat) (t : Table) :
    {out : Table // out = topKSlice ks off len t} :=
  if h : len == 0 then ⟨[], by simp [topKSlice,h]⟩ else
  match pages ks t with
  | none => ⟨_,rfl⟩
  | some ps =>
    ⟨(fromPages ks (off+len) [] ps.val).drop off, by
      rw [fromPages_eq, ps.property, topKSlice, if_neg h]
      rfl⟩

/-- A compact interval estimate for a conditional count. A database supplying
    approximate statistics can certify a tighter interval on selected shards. -/
structure CountSample (p : Pred) (t : Table) where
  estimate : Nat
  error : Nat
  low : estimate ≤ (t.filter (test p)).length + error
  high : (t.filter (test p)).length ≤ estimate + error

/-- A representative from each homogeneous run, weighted by run length.
    Each omitted input row contributes at most one to the uncertainty. -/
def CountSample.fromRuns (p : Pred) (runs : RleColumn) (omitted : Table) :
    CountSample p (unaryRows runs.expand ++ omitted) :=
  let n := (runs.rleFilter (fun v => test p [v])).logicalLength
  have hn : n = ((unaryRows runs.expand).filter (test p)).length := by
    simp only [n, RleColumn.logicalLength_eq, RleColumn.rleFilter_expand,
      unaryRows, List.filter_map, List.length_map, Function.comp_def]
  ⟨n,omitted.length,by
    rw [hn, List.filter_append, List.length_append]
    omega,by
    rw [hn, List.filter_append, List.length_append]
    exact Nat.add_le_add_left (List.length_filter_le _ _) _⟩

abbrev Samples := (p : Pred) → (t : Table) → Option (CountSample p t)

def stratified (encoded : (t : Table) → Option (FilterAccess t)) : Samples :=
  fun p t => do
    let .runs runs covers ← encoded t | none
    let sample := CountSample.fromRuns p runs []
    return ⟨sample.estimate,sample.error,by
      have h := sample.low
      simpa only [List.append_nil,covers] using h,by
      have h := sample.high
      simpa only [List.append_nil,covers] using h⟩

/-- Under the optimizer's exact contract only zero-error samples answer the
    query. Small shards and ambiguous estimates retain the ordinary scan. -/
def sampled (samples : Samples) (threshold : Nat) (p : Pred) (t : Table) :
    Option {out : Table // out = Grouping.run {calls := [{fn := .count, filter := p}]} t} := do
  guard (decide (threshold ≤ t.length))
  let s ← samples p t
  if h : s.error = 0 then
    return ⟨[[.num s.estimate]], by
      have he : s.estimate = (t.filter (test p)).length := by
        have hl := s.low
        have hh := s.high
        omega
      rw [he,scalarColumns]
      rfl⟩
  else none

/-- Dense, collision-free dictionary slots include one reserved NULL slot.
    Decode only the final grouped rows. -/
def dense (cap : Nat) (spec : Grouping) (t : Table) :
    Option {out : Table // out = spec.run t} := do
  let counts := !spec.calls.isEmpty
  if hs : spec = byCode counts then
    let col := DictColumn.ofCells (t.map (fun r => Row.atCol r 0))
    guard (decide (col.codec.entries.length ≤ cap))
    if hv : col.checkCodes then
      if hi : col.codec.entries.Nodup ∧ Cell.null ∉ col.codec.entries then
        if ht : unaryRows col.decodeAll = t then
          return ⟨col.groupCodes counts, by
            rw [col.groups_correct ((DictColumn.checkCodes_iff col).mp hv) hi, ht, ← hs]⟩
        else none
      else none
    else none
  else none


/-- A stored grouped projection, tied to the precise ordered input including
    duplicates. Slots may cover different bucket resolutions of the same input. -/
structure Tile (t : Table) where
  spec : Grouping
  rows : Table
  exactRows : rows = spec.run t

def Tile.build (t : Table) (spec : Grouping) : Tile t :=
  ⟨spec,spec.run t,rfl⟩

/-- Index filtered tiles by the ordered equality tests on each dimension.
    An unrelated summary can never be substituted on a partial match. -/
inductive Cube (t : Table) where
  | leaf (tiles : List (Tile t))
  | branch (column : Nat) (children : List (Cell × Cube t)) (other : Cube t)

def Cube.seek {t : Table} : Nat → Cube t → Pred → List (Tile t)
  | 0, _, _ => []
  | _+1, .leaf tiles, _ => tiles
  | fuel+1, .branch j children rest, p =>
    let step := fun (i : Nat) (v : Cell) (q : Pred) =>
      if i = j then
        match children.lookup v with
        | some sub => Cube.seek fuel sub q
        | none => Cube.seek fuel rest p
      else Cube.seek fuel rest p
    match p with
    | .and (.eq (.col i) (.lit v)) q => step i v q
    | .eq (.col i) (.lit v) => step i v (.const true)
    | _ => Cube.seek fuel rest p

def Cube.read {t : Table} (cube : Cube t) (s : Grouping) :
    Option {out : Table // out = s.run t} :=
  let p := s.calls.head?.map (·.filter) |>.getD (.const true)
  (Cube.seek 64 cube p).findSome? fun tile =>
    if hs : tile.spec = s then some ⟨tile.rows, by rw [← hs]; exact tile.exactRows⟩
    else none

/-- Materialize exact counts per stored bucket column at ingestion. Each
    resolution is a column containing its already normalized time bucket. -/
def Cube.timeBuckets (t : Table) (resolutions : List Nat) : Cube t :=
  .leaf (resolutions.map fun i => Tile.build t {keys := [.col i], calls := [{fn := .count}]})

def Cube.utcCounts (t : Table) (col : Nat) (spans : List Nat) : Cube t :=
  .leaf (spans.map fun span =>
    Tile.build t {keys := [.call (.dateBucket span) (.col col) (.lit .null)], calls := [{fn := .count}]})

/-- A secondary index can evaluate an IN predicate at aggregation time.
    A global group exists even when the selected input is empty. -/
def filtered {t : Table} (access : FilterAccess t) (fn : Aggregate) (p : Pred) :
    {out : Table // out = Grouping.run {calls := [{fn := fn,filter := p}]} t} :=
  ⟨[[((fn.eval (access.selectRows p)).map Cell.num).getD .null]], by
    rw [FilterAccess.correct, scalarColumns]
    rfl⟩

end SummonDB.Physical.Analytic
