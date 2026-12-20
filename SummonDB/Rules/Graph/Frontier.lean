import Std.Data.HashMap
import SummonDB.Rules.Graph.Snapshot

namespace SummonDB.Rules.Graph.Frontier
open SummonDB.DAG Snapshot

/-! Sparse graph kernels for closed literal edge lists. The independent
certificate also covers the source's NULL handling and row order. -/

abbrev Adjacency := Std.HashMap Cell Table

def adjacency (edges : Table) : Adjacency :=
  edges.foldr (fun e idx =>
    let k := e.atCol 0
    if k == .null then idx else idx.insert k (e :: idx.getD k [])) ∅

def neighbors (idx : Adjacency) (v : Cell) : List Cell :=
  (idx.getD v []).map (fun e => e.atCol 1)

private def walk (depth : Nat) : Iteration :=
  ⟨.eq (.col 0) (.col 1), [.col 2], false, depth⟩

private def distances (s : Iteration) : Bool :=
  s.condition == .eq (.col 0) (.col 2) &&
    s.project == [.col 3, .add (.col 1) (.lit 1)] && s.limit ≤ 8

private structure Reach where
  depth : Std.HashMap Cell Nat := ∅
  orderRev : List Cell := []

private def visit (d : Nat) (state : Reach × List Cell) (v : Cell) : Reach × List Cell :=
  let (seen, batch) := state
  if seen.depth.contains v then state else
    (⟨seen.depth.insert v d, v :: seen.orderRev⟩, v :: batch)

/-- Reuse one adjacency index at every depth. Mark on insertion so two
parents of the same endpoint cannot queue that endpoint twice. -/
private def search (edges : Table) (seeds : List Cell) (limit : Nat)
    (target : Option Cell := none) : Reach :=
  let idx := adjacency edges
  let rec loop (seen : Reach) (batch : List Cell) (d : Nat) : Nat → Reach
    | 0 => seen
    | fuel + 1 =>
      if batch.isEmpty || target.any (fun v => seen.depth.contains v) then seen
      else
        let (next, fresh) := (batch.flatMap (neighbors idx)).foldl (visit d) (seen, [])
        loop next fresh.reverse (d + 1) fuel
  let (seen, batch) := seeds.foldl (visit 0) ({}, [])
  loop seen batch.reverse 1 limit

private def starts (g : Graph) (i : Nat) : Option (List Cell) := do
  let rows ← literal g i
  guard (rows.all fun r => r.length == 1)
  return rows.map (fun r => r.atCol 0)

private def minState (g : Graph) (i : Nat) (target : Option Cell := none) : Option Reach := do
  let .repeatUnion s a b := prior g i | none
  guard (distances s)
  let seed ← pairs g a
  guard (seed.all fun r => r.atCol 1 == 0)
  let edges ← pairs g b
  return search edges (seed.map (fun r => r.atCol 0)) s.limit target

private def depthGroups : Grouping :=
  { keys := [.col 0], calls := [{fn := .min (.col 1)}] }

def invariantBuild : Expansion := checked fun g n => do
  let .repeatUnion s i j := n | none
  guard (s == walk s.limit && 1 < s.limit && s.limit ≤ 8)
  let seeds ← starts g i
  let edges ← pairs g j
  let reached := search edges seeds s.limit
  return Snapshot.numbers 1 (reached.orderRev.reverse.map (fun v => [v]))

/-- GROUP BY endpoint, MIN(depth) can keep just the first depth for each ID. -/
def usingKey : Expansion := checked fun g n => do
  let .aggregate spec i := n | none
  guard (spec == depthGroups)
  let state ← minState g i
  return Snapshot.numbers 2 (state.orderRev.reverse.map fun v =>
    [v, .num (state.depth.getD v 0)])

/-- Probe the key state in demand order without materializing the grouped table. -/
def stateJoin : Expansion := checked fun g n => do
  let .join .inner (.eq (.col 0) (.col 1)) i j := n | none
  let .aggregate spec k := prior g j | none
  guard (spec == depthGroups)
  let keys ← starts g i
  let state ← minState g k
  return Snapshot.numbers 3 (keys.filterMap fun v =>
    if v == .null then none else
      (state.depth.get? v).map fun d => [v, v, .num d])

/-- Stop at the first depth containing the requested vertex, including
zero-hop hits. MIN over an unreachable vertex is a singleton NULL. -/
def shortest : Expansion := checked fun g n => do
  let .aggregate spec i := n | none
  guard (spec == ({ calls := [{fn := .min (.col 1)}] } : Grouping))
  let .filter (.eq (.col 0) (.lit v)) k := prior g i | none
  guard (v != .null)
  let state ← minState g k (some v)
  let hit := (state.depth.get? v).map (fun d => Cell.num d)
  return Snapshot.numbers 1 [[hit.getD .null]]

/-- A bound-target existence check may run backwards when fewer edges
enter the target than leave the source. Neither endpoint may be NULL. -/
def direction : Expansion := checked fun g n => do
  let .join .semi (.eq (.col 0) (.col 1)) i j := n | none
  let .repeatUnion s a b := prior g j | none
  guard (s == walk s.limit && s.limit > 0 && s.limit ≤ 8)
  let [v] ← starts g i | none
  let [u] ← starts g a | none
  let edges ← pairs g b
  guard (u != .null && v != .null)
  let incoming := (edges.filter fun e => e.atCol 1 == v).length
  let outgoing := (edges.filter fun e => e.atCol 0 == u).length
  guard (incoming < outgoing)
  let reversed := edges.map fun e => [e.atCol 1, e.atCol 0]
  let state := search reversed [v] s.limit (some u)
  return Snapshot.numbers 1 (if state.depth.contains u then [[v]] else [])

private abbrev Pending := Cell × Nat

private def enqueue (x : Pending) : List Pending → List Pending
  | [] => [x]
  | y :: ys => if x.2 < y.2 then x :: y :: ys else y :: enqueue x ys

/-- A stable depth-priority work queue for LIMIT on a walk stream. Unlike
USING KEY, it must retain equal-depth alternatives and duplicate paths. -/
private def firstWalks (idx : Adjacency) (limit : Nat) :
    Nat → List Pending → Table
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, (v,d) :: queue =>
    let next := if d < limit then
        (neighbors idx v).foldl (fun q w => enqueue (w,d+1) q) queue
      else queue
    [v, Cell.num d] :: firstWalks idx limit fuel next

def orderedQueue : Expansion := checked fun g n => do
  let .sort keys 0 (some cap) i := n | none
  guard (keys == [{col := 1}] && cap > 0 && cap ≤ 32)
  let .repeatUnion s a b := prior g i | none
  guard (distances s && s.all)
  let seeds ← pairs g a
  guard (seeds.all fun r => r.atCol 1 == 0)
  let edges ← pairs g b
  guard (edges.length ≤ 32)
  let queue := seeds.map fun r => (r.atCol 0, 0)
  return Snapshot.numbers 2 (firstWalks (adjacency edges) s.limit cap queue)

/-- Product traversal of graph vertices and automaton states. Transition
rows are (src,dst,fromState,toState,...) with an additional guard that can
read both the current state and transition properties. -/
private def automaton (edges : Table) (guardPred : Pred) (seed : Table) (limit : Nat) : Table :=
  let transitions : Std.HashMap (Cell × Cell) Table :=
    edges.foldr (fun r m =>
      let key := (r.atCol 0, r.atCol 2)
      if key.1 == .null || key.2 == .null then m else m.insert key (r :: m.getD key [])) ∅
  let step := fun row : Row =>
    let bucket := transitions.getD (row.atCol 0, row.atCol 1) []
    bucket.filterMap fun edge =>
      if test guardPred (row ++ edge) then some [edge.atCol 1, edge.atCol 3] else none
  iterateRows false limit seed (fun d => d.flatMap step)

def selectiveNfa : Expansion := checked fun g n => do
  let .repeatUnion s i j := n | none
  let .and (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 4))) pred := s.condition | none
  guard (!s.all && s.project == [.col 3, .col 5] && s.limit ≤ 8)
  let seed ← pairs g i
  let edges ← literal g j
  guard (edges.all fun row => row.length ≥ 4)
  return Snapshot.numbers 2 (automaton edges pred seed s.limit)

end SummonDB.Rules.Graph.Frontier
