import SummonDB.DAG.References
import SummonDB.Verification.Reference
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.GraphCore
open SummonDB.DAG
open SummonDB.Tests

/-! ## Independent Oracle Agreement -/

/-- Multi-root evaluation agrees with the independent `Reference.lookup` oracle on every root. -/
theorem evalRoots_eq_reference_lookup (db : DB) (g : Graph) (roots : List Nat) :
    evalRoots db g roots = roots.map (Reference.lookup db g) := by
  unfold evalRoots
  apply List.map_congr_left
  intro r _
  exact (Reference.lookup_correct db g r).symm

/-- Reachable-only multi-root evaluation also agrees with `Reference.lookup` on every root. -/
theorem evalReachable_eq_reference_lookup (db : DB) (g : Graph) (roots : List Nat) :
    evalReachable db g roots = roots.map (Reference.lookup db g) :=
  (evalReachable_eq_evalRoots db g roots).trans (evalRoots_eq_reference_lookup db g roots)

/-! ## Fixtures -/

private def gt4 : Pred := .gt (.col 0) (.lit 4)
private def gt1 : Pred := .gt (.col 0) (.lit 1)

/-- Diamond DAG:
  0: union true 0 1  -> inputs [1, 2]
  1: filter (>6) 0   -> inputs [2]
  2: project [2*c0] 0 -> inputs [3]
  3: scan "items"    -> inputs [] -/
def diamondGraph : Graph := .union true 0 1 :: q

/-- Two distinct roots sharing a single base scan:
  0: filter (>4) 1 -> inputs [2]
  1: filter (>1) 0 -> inputs [2]
  2: scan "items"  -> inputs [] -/
def sharedScanGraph : Graph :=
  [.filter gt4 1, .filter gt1 0, .scan "items"]

/-- Repeated input edge via union-with-self:
  0: union true 0 0 -> inputs [1, 1]
  1: scan "items"   -> inputs [] -/
def selfUnionGraph : Graph :=
  [.union true 0 0, .scan "items"]

/-- Repeated input edge via self-join:
  0: join inner true 0 0 -> inputs [1, 1]
  1: scan "items"        -> inputs [] -/
def selfJoinGraph : Graph :=
  [.join .inner (.const true) 0 0, .scan "items"]

/-- Graph with a branch dead under `[1]` but retained under `[1, 0]`:
  0: filter (>4) 1  -> inputs [2]
  1: project [2*c0] 0 -> inputs [2]
  2: scan "items"   -> inputs [] -/
def deadOrRetainedGraph : Graph :=
  [.filter gt4 1, .project [double] 0, .scan "items"]

/-- Graph with a completely disconnected dead producer at offset 0 when root is `[1]`:
  0: scan "dead"   -> inputs []
  1: filter (>4) 0 -> inputs [2]
  2: scan "items"  -> inputs [] -/
def deadProducerGraph : Graph :=
  [.scan "dead", .filter gt4 0, .scan "items"]

/-- Stacked double diamond:
  0: union true 0 1  -> inputs [1, 2]
  1: filter (>4) 1   -> inputs [3]
  2: filter (>1) 0   -> inputs [3]
  3: union true 0 1  -> inputs [4, 5]
  4: filter (>6) 0   -> inputs [5]
  5: project [2*c0] 0 -> inputs [6]
  6: scan "items"    -> inputs [] -/
def doubleDiamondGraph : Graph :=
  [.union true 0 1, .filter gt4 1, .filter gt1 0] ++ diamondGraph

/-! ## 1. Single-root Compatibility & Empty / Dangling Negative Cases -/

#guard (MultiRoot.single q).valid
#guard (MultiRoot.single q).eval db == [eval db q]
#guard (MultiRoot.single q).evalReachable db == [eval db q]
#guard MultiRoot.empty.valid
#guard MultiRoot.empty.eval db == []
#guard MultiRoot.empty.reachable == []
#guard MultiRoot.empty.deadNodes == []
#guard !({ graph := [], roots := [0] } : MultiRoot).valid
#guard !({ graph := [.scan "items"], roots := [1] } : MultiRoot).valid
#guard !({ graph := [.filter (.const true) 0], roots := [0] } : MultiRoot).valid
#guard reachableFrom [.scan "items"] [5] == []
#guard edgeRefCount [] 0 == 0

example (g u : Graph) :
    MultiRoot.Equivalent (.single g) (.single u) ↔ DAG.Equivalent g u :=
  MultiRoot.equivalent_single_iff g u

example : ¬ (valid [.filter (.const true) 0] = true) := by
  intro hv
  have hlt := (valid_iff_inputs_lt [.filter (.const true) 0]).mp hv 0 1 (by simp [inputsAt, Node.refs])
  simp at hlt

example (g : Graph) (p q : Nat) (h1 : DirectEdge g p q) (h2 : Reach g q p) : False :=
  no_cycle h1 h2

/-! ## 2. Stable IDs and Offset Translation -/

#guard offsetToId diamondGraph 0 == some 3
#guard offsetToId diamondGraph 1 == some 2
#guard offsetToId diamondGraph 2 == some 1
#guard offsetToId diamondGraph 3 == some 0
#guard offsetToId diamondGraph 4 == none
#guard idToOffset diamondGraph 0 == some 3
#guard idToOffset diamondGraph 3 == some 0
#guard idToOffset diamondGraph 4 == none

private def extendedDiamond : MultiRoot :=
  (MultiRoot.single diamondGraph).appendNodes [.filter gt4 0]

#guard extendedDiamond.roots == [1]
#guard extendedDiamond.eval db == [eval db diamondGraph]
#guard offsetToId extendedDiamond.graph 4 == offsetToId diamondGraph 3
#guard idToOffset extendedDiamond.graph 0 == some 4

/-! ## 3. Ordered Multi-Root Evaluation, Shared Roots & Repeated Roots -/

private def twoRoots : MultiRoot := ⟨sharedScanGraph, [0, 1]⟩
private def twoRootsRev : MultiRoot := ⟨sharedScanGraph, [1, 0]⟩
private def repeatedRoots : MultiRoot := ⟨sharedScanGraph, [0, 2, 0]⟩

#guard twoRoots.valid
#guard twoRoots.eval db == [[[5]], [[4], [4], [5]]]
#guard twoRootsRev.eval db == [[[4], [4], [5]], [[5]]]
#guard twoRoots.eval db != twoRootsRev.eval db
#guard twoRoots.evalReachable db == twoRoots.eval db
#guard repeatedRoots.eval db == [[[5]], [[1], [4], [4], [5]], [[5]]]
#guard repeatedRoots.evalReachable db == repeatedRoots.eval db

-- Shared scan ref counts across two roots
#guard twoRoots.reachable == [0, 1, 2]
#guard twoRoots.topologicalOrder == [2, 1, 0]
#guard twoRoots.deadNodes == []
#guard edgeRefCount sharedScanGraph 0 == 0
#guard edgeRefCount sharedScanGraph 1 == 0
#guard edgeRefCount sharedScanGraph 2 == 2
#guard twoRoots.refCount 2 == 2
#guard twoRoots.liveRefCount 2 == 2
#guard twoRoots.isShared 2
#guard twoRoots.sharedNodes == [2]
#guard twoRoots.liveSharedNodes == [2]
#guard directConsumers sharedScanGraph 2 == [0, 1]
#guard edgeUses sharedScanGraph 2 == [⟨0, 0⟩, ⟨1, 0⟩]
#guard twoRoots.affectedRoots [0] == [0]
#guard twoRoots.affectedRoots [1] == [1]
#guard twoRoots.affectedRoots [2] == [0, 1]

-- Repeated root multiplicity in rootRefCount & refCount
#guard rootRefCount [0, 2, 0] 0 == 2
#guard rootRefCount [0, 2, 0] 2 == 1
#guard repeatedRoots.refCount 0 == 2
#guard repeatedRoots.refCount 2 == 3 -- 2 edges (from 0 and 1) + 1 root
#guard repeatedRoots.liveRefCount 2 == 2 -- 1 live edge (from 0) + 1 root (1 is dead!)
#guard repeatedRoots.deadNodes == [1]
#guard repeatedRoots.prune.eval db == repeatedRoots.eval db
#guard repeatedRoots.prune.refCount 2 == repeatedRoots.liveRefCount 2

/-! ## 4. Repeated Input Edges (Self-Union and Self-Join) -/

#guard valid selfUnionGraph
#guard edgeCountFrom selfUnionGraph 0 1 == 2
#guard edgeRefCount selfUnionGraph 1 == 2
#guard refCount selfUnionGraph [0] 1 == 2
#guard liveRefCount selfUnionGraph [0] 1 == 2
#guard isShared selfUnionGraph [0] 1
#guard isLiveShared selfUnionGraph [0] 1
#guard edgeUses selfUnionGraph 1 == [⟨0, 0⟩, ⟨0, 1⟩]
#guard directConsumers selfUnionGraph 1 == [0]
#guard refCount selfUnionGraph [0, 1, 1] 1 == 4 -- 2 repeated edges + 2 repeated roots

#guard valid selfJoinGraph
#guard edgeCountFrom selfJoinGraph 0 1 == 2
#guard edgeRefCount selfJoinGraph 1 == 2
#guard edgeUses selfJoinGraph 1 == [⟨0, 0⟩, ⟨0, 1⟩]
#guard directConsumers selfJoinGraph 1 == [0]
#guard (eval db selfJoinGraph).length == 16
#guard evalReachable db selfJoinGraph [0] == [eval db selfJoinGraph]

/-! ## 5. Diamond Tests (Reachability, Ref Counts, One Rewritten Edge, Stacked Diamond) -/

private def diamondMR : MultiRoot := MultiRoot.single diamondGraph
private def diamondMultiRoot : MultiRoot := ⟨diamondGraph, [0, 2]⟩

#guard diamondMR.valid
#guard diamondMultiRoot.valid
#guard diamondMR.reachable == [0, 1, 2, 3]
#guard diamondMR.topologicalOrder == [3, 2, 1, 0]
#guard diamondMR.deadNodes == []
#guard edgeRefCount diamondGraph 0 == 0
#guard edgeRefCount diamondGraph 1 == 1
#guard edgeRefCount diamondGraph 2 == 2
#guard edgeRefCount diamondGraph 3 == 1
#guard diamondMR.refCount 2 == 2
#guard diamondMR.isShared 2
#guard diamondMR.sharedNodes == [2]
#guard diamondMR.liveSharedNodes == [2]
#guard edgeUses diamondGraph 2 == [⟨0, 1⟩, ⟨1, 0⟩]
#guard directConsumers diamondGraph 2 == [0, 1]
#guard affectedNodes diamondGraph [2] == [0, 1, 2]
#guard affectedNodes diamondGraph [1] == [0, 1]
#guard diamondMultiRoot.refCount 2 == 3 -- 2 internal edges + 1 root
#guard diamondMultiRoot.affectedRoots [1] == [0] -- rewriting node 1 affects root 0, not root 2
#guard diamondMultiRoot.affectedRoots [2] == [0, 2] -- rewriting node 2 affects both roots
#guard diamondMultiRoot.eval db == [[[8], [8], [10], [2], [8], [8], [10]], [[2], [8], [8], [10]]]
#guard diamondMultiRoot.evalReachable db == diamondMultiRoot.eval db

/-- A certified expansion that rewrites only a filter node by conjoining `.const true`. -/
private def wrapFilterExpansion : Expansion where
  apply _ n := match n with
    | .filter p i => .keep (.filter (.and p (.const true)) i)
    | other => .keep other
  sound := by
    intro db g n
    cases n <;> try rfl
    rename_i p i
    change ((read (tables db g) i).filter (test (.and p (.const true)))) =
      (read (tables db g) i).filter (test p)
    congr 1
    funext r
    simp [test, Pred.eval, Truth.and]
    cases Pred.eval r p with
    | none => rfl
    | some b => cases b <;> rfl

/-- Rewrite ONLY the filter branch (stable NodeId 2 = offset 1) of the diamond,
leaving the direct union-to-project branch untouched while preserving both roots. -/
private def diamondOneBranchRewritten : MultiRoot :=
  diamondMultiRoot.rebuild wrapFilterExpansion (some 2)

#guard diamondOneBranchRewritten.valid
#guard diamondOneBranchRewritten.graph[1]? == some (.filter (.and (.gt (.col 0) (.lit 6)) (.const true)) 0)
#guard diamondOneBranchRewritten.graph[2]? == diamondGraph[2]?
#guard diamondOneBranchRewritten.eval db == diamondMultiRoot.eval db
#guard edgeRefCount diamondOneBranchRewritten.graph 2 == 2

theorem diamond_one_branch_rewrite_sound (d : DB) :
    diamondOneBranchRewritten.eval d = diamondMultiRoot.eval d :=
  MultiRoot.rebuild_correct wrapFilterExpansion (some 2) d diamondMultiRoot

-- Stacked double diamond
#guard valid doubleDiamondGraph
#guard reachableFrom doubleDiamondGraph [0] == [0, 1, 2, 3, 4, 5, 6]
#guard topologicalOrder doubleDiamondGraph [0] == [6, 5, 4, 3, 2, 1, 0]
#guard edgeRefCount doubleDiamondGraph 3 == 2
#guard edgeRefCount doubleDiamondGraph 5 == 2
#guard sharedNodes doubleDiamondGraph [0] == [3, 5]
#guard evalReachable db doubleDiamondGraph [0] == evalRoots db doubleDiamondGraph [0]

/-! ## 6. Dead Producers Retained by Another Root & Pruning -/

private def singleBranchMR : MultiRoot := ⟨deadOrRetainedGraph, [1]⟩
private def bothBranchesMR : MultiRoot := ⟨deadOrRetainedGraph, [1, 0]⟩

#guard singleBranchMR.valid
#guard bothBranchesMR.valid
#guard singleBranchMR.reachable == [1, 2]
#guard singleBranchMR.deadNodes == [0]
#guard singleBranchMR.refCount 2 == 2 -- structural count includes dead node 0
#guard singleBranchMR.liveRefCount 2 == 1 -- live count excludes dead node 0
#guard singleBranchMR.isShared 2
#guard !singleBranchMR.isLiveShared 2
#guard singleBranchMR.prune.valid
#guard singleBranchMR.prune.eval db == singleBranchMR.eval db
#guard singleBranchMR.prune.refCount 2 == 1
#guard singleBranchMR.evalReachable db == singleBranchMR.eval db

-- Retaining node 0 via a second root keeps it live and makes scan offset 2 live-shared
#guard bothBranchesMR.reachable == [0, 1, 2]
#guard bothBranchesMR.deadNodes == []
#guard bothBranchesMR.liveRefCount 2 == 2
#guard bothBranchesMR.isLiveShared 2
#guard bothBranchesMR.eval db == [[[2], [8], [8], [10]], [[5]]]
#guard bothBranchesMR.evalReachable db == bothBranchesMR.eval db

-- Completely disconnected dead producer skipped by evalReachable and cleared by prune
#guard deadNodes deadProducerGraph [1] == [0]
#guard deadNodes deadProducerGraph [1, 0] == []
#guard evalReachable db deadProducerGraph [1] == [[[5]]]
#guard evalReachable db deadProducerGraph [1, 0] == [[[5]], db "dead"]

/-! ## 7. Precomputed RefIndex & Handshaking Lemma -/

private def diamondIdx : RefIndex := buildRefIndex diamondGraph [0, 2]
#guard diamondIdx.edgeCounts == [0, 1, 2, 1]
#guard diamondIdx.rootCounts == [1, 0, 1, 0]
#guard diamondIdx.totalCount 2 == 3
#guard diamondIdx.uses[2]? == some [⟨0, 1⟩, ⟨1, 0⟩]

private def selfUnionIdx : RefIndex := buildRefIndex selfUnionGraph [0]
#guard selfUnionIdx.edgeCounts == [0, 2]
#guard selfUnionIdx.rootCounts == [1, 0]
#guard selfUnionIdx.totalCount 1 == 2
#guard selfUnionIdx.uses[1]? == some [⟨0, 0⟩, ⟨0, 1⟩]

#guard ((List.range diamondGraph.length).map (edgeRefCount diamondGraph)).sum ==
  (diamondGraph.map (fun n => n.refs.length)).sum
#guard ((List.range selfUnionGraph.length).map (edgeRefCount selfUnionGraph)).sum ==
  (selfUnionGraph.map (fun n => n.refs.length)).sum
#guard ((List.range doubleDiamondGraph.length).map (edgeRefCount doubleDiamondGraph)).sum ==
  (doubleDiamondGraph.map (fun n => n.refs.length)).sum

end SummonDB.Tests.GraphCore
