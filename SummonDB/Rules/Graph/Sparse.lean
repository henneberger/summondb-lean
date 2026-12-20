import SummonDB.Rules.Graph.Frontier

namespace SummonDB.Rules.Graph.Sparse
open SummonDB.DAG Snapshot Frontier

/-! Each sparse relation is an ordered list of (source,destination) entries,
one per occurrence. Products are over the natural-number semiring. The
occurrences for a source stay in input order, including parallel edges. -/

private def connect := Pred.eq (.col 1) (.col 2)
private def endpoints : List Expr := [.col 0, .col 3]

private def product? (g : Graph) (n : Node) : Option (Nat × Nat) := do
  let .project es k := n | none
  let .join .inner p l r := prior g k | none
  guard (es == endpoints && p == connect)
  return (l, r)

private def multiply (a b : Table) : Table :=
  let idx := adjacency b
  a.flatMap fun e =>
    (neighbors idx (e.atCol 1)).map fun dst => [e.atCol 0, dst]

/-- With an anonymous middle vertex, construct the endpoint product directly. -/
def anonymous : Expansion := checked fun g n => do
  let (l,r) ← product? g n
  let a ← pairs g l
  let b ← pairs g r
  guard (a.length * b.length ≤ 8192)
  return Snapshot.numbers 2 (multiply a b)

/-- Reassociate (AB)C to A(BC) only when BC has fewer entries than AB.
The parenthesization affects temporary storage even for sparse input. -/
def reassociate : Expansion := checked fun g n => do
  let (l,c) ← product? g n
  let (a,b) ← product? g (prior g l)
  let xs ← pairs g a
  let ys ← pairs g b
  let zs ← pairs g c
  guard ((xs.length + zs.length) * ys.length ≤ 8192)
  guard ((multiply ys zs).length < (multiply xs ys).length)
  return ⟨[.project endpoints 0, .join .inner connect (a+2) 0,
    .project endpoints 0, .join .inner connect b c], 0⟩

/-- Separate the reusable base product from the appended delta layer. Only
the delta is multiplied in the resulting plan. The delta is left-sided,
which makes the ordered union exact. -/
def deltaProduct : Expansion := checked fun g n => do
  let (l,r) ← product? g n
  let .union true base delta := prior g l | none
  let xs ← pairs g base
  let ys ← pairs g r
  let changes ← pairs g delta
  guard (!changes.isEmpty && changes.length < xs.length && xs.length * ys.length ≤ 8192)
  return ⟨[.union true 0 1, .values [.number,.number] (multiply xs ys),
    .project endpoints 0, .join .inner connect delta r], 0⟩

private def closure : Pred := .and (.eq (.col 0) (.col 4)) (.eq (.col 3) (.col 5))

/-- Select wedges with (or without) a direct closing edge. The closing edge
is existential, so duplicate direct edges cannot multiply the witness rows. -/
def triangle : Expansion := checked fun g n => do
  let .join kind p wedge close := n | none
  guard ((kind == .semi || kind == .anti) && p == closure)
  let .join .inner q a b := prior g wedge | none
  guard (q == connect)
  let xs ← pairs g a
  let ys ← pairs g b
  let zs ← pairs g close
  guard (xs.length * ys.length ≤ 8192)
  let via := adjacency ys
  let direct : Std.HashMap (Cell × Cell) Bool :=
    zs.foldl (fun idx e =>
      if e.atCol 0 == .null || e.atCol 1 == .null then idx
      else idx.insert (e.atCol 0, e.atCol 1) true) ∅
  let result := xs.flatMap fun x =>
    (via.getD (x.atCol 1) []).filterMap fun y =>
      let hit := direct.contains (x.atCol 0, y.atCol 1)
      if hit == (kind == .semi) then some (x ++ y) else none
  return Snapshot.numbers 4 result

/-- Detect a compact orientation of an already symmetric edge layer. Require
the second half to be the exact reversal of the first, including self-loops. -/
def undirected : Expansion := checked fun g n => do
  let .repeatUnion s i j := n | none
  let edges ← pairs g j
  guard (edges.length ≥ 2 && edges.length % 2 == 0)
  let base := edges.take (edges.length / 2)
  guard (edges == base ++ base.map (fun e => [e.atCol 1, e.atCol 0]))
  return ⟨[.repeatUnion s (i+3) 0, .union true 1 0,
    .project [.col 1, .col 0] 0, .values [.number, .number] base], 0⟩

/-- Split disjoint relationship types into homogeneous edge tables for a
trail. Preserve the original type order, rejecting a split that changes the
order in which observable endpoints are produced. -/
def splitTrail : Expansion := checked fun g n => do
  let .repeatUnion s i j := n | none
  let .filter (.or (.eq (.col c) (.lit a)) (.eq (.col d) (.lit b))) k := prior g j | none
  let .values schema rows := prior g k | none
  guard (c == d && c ≥ 2 && a != b && a != .null && b != .null && rows.length ≤ 256)
  let x := rows.filter (fun r => r.atCol c == a)
  let y := rows.filter (fun r => r.atCol c == b)
  guard (!x.isEmpty && !y.isEmpty)
  return ⟨[.repeatUnion s (i+3) 0, .union true 0 1,
    .values schema x, .values schema y], 0⟩

/-- Disjoint edge ID domains make the relationship reuse guard redundant.
Neither a NULL identity nor a repeated ID can discharge this check. -/
def uniqueRel : Expansion := checked fun g n => do
  let .join .inner (.and p (.neg (.eq (.col a) (.col b)))) i j := n | none
  let xs ← literal g i
  let ys ← literal g j
  let x :: _ := xs | none
  guard (a < x.length && x.length ≤ b)
  let ids := xs.map fun r => r.atCol a
  guard (!ids.contains .null && ys.all fun r =>
    let id := r.atCol (b - x.length)
    id != .null && !ids.contains id)
  return .keep (.join .inner p i j)

/-- Probe the bound endpoint pair instead of expanding every matching
edge when demand is smaller than the edge layer. The observed projection
cannot distinguish a single edge from an existence hit. -/
def chooseInto : Expansion := checked fun g n => do
  let .project es k := n | none
  guard (es == [.col 0, .col 1])
  let .join .inner p i j := prior g k | none
  guard (p == .and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 3)))
  let bound ← pairs g i
  let edges ← pairs g j
  guard (bound.length < edges.length && edges.eraseDups.length == edges.length)
  return .keep (.join .semi p i j)

/-- Reuse the order already provided by the traversal. The certificate
compares the requested slice, including offsets, ties and NULL placement. -/
def ordered : Expansion := checked fun g n => do
  let .sort keys offset fetch i := n | none
  let .repeatUnion _ _ _ := prior g i | none
  guard (!keys.isEmpty)
  if offset == 0 && fetch.isNone then return .bypass i
  else return .keep (.sort [] offset fetch i)

/-- A fixed-hop MIN over a constant length needs only an existence check.
Outer padding supplies SQL NULL for the empty input. -/
def shortestFixed : Expansion := checked fun g n => do
  let .aggregate spec i := n | none
  guard (spec == ({ calls := [{fn := .min (.col 0)}] } : Grouping))
  let .project [.lit v] k := prior g i | none
  let .join .inner _ _ _ := prior g k | none
  guard (v.number?.isSome)
  return ⟨[.correlate (.left 1) (.const true) (some 1) 0 (i+1), .values [] [[]]], 0⟩

/-- A materialized scalar collection observed through DISTINCT UNWIND
can discard NULLs and repeated elements in the collection itself. An
ordinality consumer would see the original positions and is excluded. -/
def distinctCollection : Expansion := checked fun g n => do
  let .union false i j := n | none
  guard (i == j)
  let .filter (.neg (.isNull (.col 0))) k := prior g i | none
  let .uncollect 0 false a := prior g k | none
  let .values [.array ty] [[.array xs]] := prior g a | none
  guard (xs.length ≤ 256)
  let compact := (xs.filter (fun x => x != .null)).eraseDups
  guard (compact.length < xs.length)
  return ⟨[.uncollect 0 false 0, .values [.array ty] [[.array compact]]], 0⟩

end SummonDB.Rules.Graph.Sparse
