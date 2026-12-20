import SummonDB.Rules.Recursion.Simplify
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Metrics
import SummonDB.Rewrite.Scheduling.HEP

namespace SummonDB.Tests.Graph.Independent
open SummonDB
open SummonDB.DAG
open SummonDB.Rules.Recursion
open SummonDB.Rules.Graph
open SummonDB.Rules.Graph.Reachability
open SummonDB.Rules.Graph.Pruning
open SummonDB.Rules.Graph.BoundedReuse
open SummonDB.Rules.Graph.Anchor
open SummonDB.Rules.Graph.Metrics

/-! ## Schemas and Adversarial Graph Database -/

def nodeSchema : Schema := [.number]
def labeledNodeSchema : Schema := [.number, .scalar .text]
def edgeSchema : Schema := [.number, .number]
def labeledEdgeSchema : Schema := [.number, .number, .scalar .text]

def sources : Schemas
  | "seeds" => some nodeSchema
  | "dup_seeds" => some nodeSchema
  | "nodes" => some labeledNodeSchema
  | "edges" => some edgeSchema
  | "labeled_edges" => some labeledEdgeSchema
  | "star_edges" => some edgeSchema
  | "chain_edges" => some edgeSchema
  | _ => none

/-- Adversarial database combining cycles (1→2→3→1), self-loops (1→1), duplicate edges (1→2 twice),
NULL keys ([.null, 2], [1, .null]), disconnected components ({4,5}, isolated 99), and labels. -/
def advDB : DB
  | "seeds" => [[1], [2]]
  | "dup_seeds" => [[1], [1], [.null], [.null], [2]]
  | "nodes" =>
    [[1, .text "Person"], [2, .text "Person"], [3, .text "Company"],
     [4, .text "Person"], [.null, .text "Person"]]
  | "edges" =>
    [[1, 2], [2, 3], [3, 1], [1, 1], [1, 2], [.null, 2], [1, .null], [4, 5]]
  | "labeled_edges" =>
    [[1, 2, .text "KNOWS"], [2, 3, .text "KNOWS"], [3, 1, .text "WORKS_AT"],
     [1, 1, .text "KNOWS"], [1, 2, .text "KNOWS"], [4, 5, .text "LIKES"],
     [.null, 2, .text "KNOWS"]]
  | "star_edges" =>
    [[1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [2, 7], [3, 7]]
  | "chain_edges" =>
    [[1, 2], [2, 3], [3, 4], [4, 5]]
  | _ => []

def reachEq : Pred := .eq (.col 0) (.col 1)
def labeledReachEq : Pred := .eq (.col 0) (.col 2)

/-! ## Positive Changed-DAG Witnesses for Graph and Recursive Rules -/

-- 1. `recursive.empty-seed`: provably empty seed eliminates `repeatUnion`.
def wEmptySeed : MultiRoot :=
  .single [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 4 } 0 2,
           .filter (.and (.eq (.col 0) (.lit 1)) (.eq (.col 0) (.lit 2))) 0,
           .scan "seeds",
           .scan "edges"]

-- 2. `graph.transition-prune`: pushes edge-only label filter `col 3 = 'KNOWS'` onto `labeled_edges`.
def wTransitionPrune : MultiRoot :=
  .single [.repeatUnion
             { condition := .and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))),
               project := [.col 2], all := false, limit := 4 } 0 2,
           .project [.col 0] 0,
           .scan "dup_seeds",
           .scan "labeled_edges"]

-- 3. `graph.seed-prune`: pushes transition-blocking `col 1 = 'Person'` into seed of `repeatUnion`.
def wSeedPrune : MultiRoot :=
  .single [.filter (.eq (.col 1) (.lit (.text "Person"))) 0,
           .repeatUnion
             { condition := .and labeledReachEq (.eq (.col 1) (.lit (.text "Person"))),
               project := [.col 3, .lit (.text "Person")], all := false, limit := 3 } 0 2,
           .project [.col 0, .col 1] 0,
           .scan "nodes",
           .scan "edges"]

-- 4. `graph.anchor-edge-specialize`: 1-hop anchored expansion pushes `col 0 = 1` onto `edges`.
def wAnchorEdge : MultiRoot :=
  .single [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 1 } 0 1,
           .values nodeSchema [[1]],
           .scan "edges"]

-- 5. `recursive.unroll-one`: 1-hop `repeatUnion` unrolls to `.union` + `.project` + `.join .inner`.
def wUnrollOne : MultiRoot :=
  .single [.repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 1 } 0 1,
           .scan "dup_seeds",
           .scan "edges"]

-- 6. `graph.bfs-depth-reuse`: multi-root DAG asking for depth 1 and depth 3 from the same seed
-- reuses the depth-1 node for the depth-3 root (only 2 remaining steps).
def wBfsDepthReuse : MultiRoot :=
  ⟨[.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 3 } 1 2,
    .repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 1 } 0 1,
    .scan "dup_seeds",
    .scan "edges"],
   [0, 1, 0]⟩

-- 7. `graph.redundant-label-check`: eliminates redundant `col 1 = 'Person'` above projected `'Person'`.
def wRedundantLabel : MultiRoot :=
  .single [.filter (.eq (.col 1) (.lit (.text "Person"))) 0,
           .project [.col 0, .lit (.text "Person")] 0,
           .scan "seeds"]

def parallelEdges (all : Bool) : MultiRoot :=
  ⟨[.repeatUnion { condition := reachEq, project := [.col 2], all, limit := 3 } 0 1,
    .values nodeSchema [[1]],
    .values edgeSchema [[1, 3], [1, 2], [1, 3], [2, 4], [3, 4], [.null, 3], [.null, 3]]],
   [0, 2, 0]⟩

#guard ((parallelEdges false).eval advDB).head? == some [[1], [3], [2], [4]]
#guard ((parallelEdges true).eval advDB).head? == some [[1], [3], [2], [3], [4], [4], [4]]
#guard (parallelEdges true).rebuild distinctEdgesRule none == parallelEdges true

/-! Each pair keeps a second consumer of a traversal input and repeats the
optimized root. Negative plans are validated before checking that no offer exists. -/
private def shared (g : DAG.Graph) : MultiRoot := ⟨g, [0, g.length - 1, 0]⟩

private def walk (all : Bool) (limit : Nat) : Iteration :=
  {condition := reachEq, project := [.col 2], all, limit}

private def observe (k : JoinKind) := shared
  [.join k reachEq 0 1, .scan "dup_seeds", .repeatUnion (walk true 3) 0 1,
   .scan "seeds", .scan "edges"]

private def nested (innerAll outerAll : Bool) := shared
  [.repeatUnion (walk outerAll 2) 0 2, .repeatUnion (walk innerAll 2) 0 1,
   .scan "dup_seeds", .scan "edges"]

private def endpoints (all : Bool) := shared
  [.union all 0 1, .repeatUnion (walk true 3) 0 1, .scan "dup_seeds", .scan "edges"]

private def twoHop (all : Bool) := shared
  [.repeatUnion (walk all 2) 0 1, .scan "dup_seeds", .scan "edges"]

private def quantified (projected : Nat) := shared
  [.union false 2 0, .project [.col projected] 0, .join .inner reachEq 0 2,
   .repeatUnion (walk false 2) 0 1, .scan "dup_seeds", .scan "edges"]

private def closure (k : JoinKind) (es : List Expr) (cap : Nat) := shared
  [.project es 0, .correlate k (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 3))) (some cap) 0 2,
   .project [.col 0, .col 1] 0, .values edgeSchema [[1,2],[1,2],[2,1],[3,1],[.null,2]], .scan "edges"]

private def product (b : Nat) := shared
  [.calc (.eq (.col 0) (.col b)) [.col 0, .col 2] 0, .join .inner (.const true) 0 2,
   .project [.col 0] 0, .scan "dup_seeds", .scan "edges"]

private def ordered (smallFirst : Bool) := shared
  [.join .semi reachEq 0 (if smallFirst then 2 else 3),
   .join .semi reachEq 0 (if smallFirst then 2 else 1),
   .scan "dup_seeds", .scan "edges", .values edgeSchema [[2,3]]]

private def token (c : Nat) (v : String) := Pred.eq (.col c) (.lit (.text v))
private def people := Node.values labeledNodeSchema (advDB "nodes")
private def seek (v : Cell) := shared [.filter (.eq (.col 0) (.lit v)) 0, people]
private def anchored (v : Cell) := shared
  [.filter (.and (.eq (.col 0) (.lit v)) (token 1 "Person")) 0, people]
private def labels (b : Nat) := shared
  [.filter (.or (token 1 "Person") (token b "Staff")) 0,
   .values [.number, .scalar .text, .scalar .text]
     [[1,.text "Person",.text "Staff"], [2,.text "Staff",.text "Staff"],
      [3,.text "Company",.null], [1,.text "Person",.text "Staff"],
      [4,.null,.text "Staff"]]]

private def tally (distinct : Bool) : Grouping := {calls := [{fn := if distinct then .countExpr (.col 0) else .count, distinct}]}
private def countLabels (distinct : Bool) := shared
  [.aggregate (tally distinct) 0, .filter (token 2 "KNOWS") 0,
   .values labeledEdgeSchema (advDB "labeled_edges")]
private def ids (cross : Bool) := shared
  [.filter reachEq 0, .join .inner (.const cross) 0 1, .values nodeSchema (advDB "dup_seeds"),
   .values edgeSchema (advDB "edges")]
private def degree (keys : Table) := shared
  [.aggregate (tally false) 0, .join .inner reachEq 0 1, .values nodeSchema keys,
   .values edgeSchema (advDB "edges")]

private def graphPairs : List (String × MultiRoot × MultiRoot) :=
  [("rec.reach", observe .semi, observe .inner),
   ("rec.distinct", nested true false, nested true true),
   ("rec.semi-naive", nested false false, nested true false),
   ("graph.varlength-prune", endpoints false, endpoints true),
   ("graph.cypher-to-sql", twoHop true, twoHop false),
   ("graph.qpp-to-varexpand", quantified 2, quantified 1),
   ("graph.expand-into", closure .inner [.col 0,.col 1] 1, closure .inner [.col 0,.col 2] 1),
   ("graph.optional-elim", closure (.left 2) [.col 0] 1, closure (.left 2) [.col 0] 2),
   ("graph.cartesian-to-join", product 1, product 0),
   ("graph.expand-order", ordered false, ordered true),
   ("graph.id-seek", seek 2, seek .null),
   ("graph.anchor", anchored 1, anchored .null),
   ("graph.or-leaf", labels 1, labels 2),
   ("graph.multi-label-scan", labels 2, labels 1),
   ("graph.count-store", countLabels false, countLabels true),
   ("graph.cartesian-index-seek", ids true, ids false),
   ("graph.degree-lookup", degree [[1]], degree [[1],[1]])]

#guard graphPairs.all fun (id, _, m) => Id.run do
  let some p := CertifiedPlan.check sources m | return false
  let some rule := graphRegistry.rules.find? (·.id == id) | return false
  return (rule.offer p.val).isEmpty

#guard ((labels 2).eval advDB).head?.map List.length == some 4
#guard ((degree [[1]]).eval advDB).head? == some [[4]]
#guard ((countLabels false).eval advDB).head? == some [[5]]
#guard ((twoHop true).eval advDB).head?.map List.length !=
  ((twoHop false).eval advDB).head?.map List.length

private def planningWitnesses : List (String × MultiRoot) :=
  let seed := Node.values nodeSchema [[1]]
  let edge := Node.values edgeSchema (advDB "edges")
  let eq := Pred.eq (.col 0) (.col 1)
  let start := Pred.eq (.col 0) (.lit 1)
  let hop := Node.repeatUnion (walk false 3) 0 1
  let depth := Node.repeatUnion ⟨.eq (.col 0) (.col 2), Frontier.depthStep, true, 3⟩ 0 1
  let initial := Node.values edgeSchema [[1,0]]
  let minima := Node.aggregate {keys := [.col 0], calls := [{fn := .min (.col 1)}]} 0
  let path := Node.project [.col 0,.col 3] 0
  let link := Pred.eq (.col 1) (.col 2)
  let pair := Node.join .inner link 0 1
  let small := Node.values edgeSchema [[1,2]]
  let first := Pred.eq (.col 0) (.lit 1)
  let second := Pred.eq (.col 0) (.lit 2)
  [("rec.magic-sets", shared [.join .semi eq 0 2,
       .repeatUnion ⟨eq,[.col 0],false,3⟩ 0 1, (.values nodeSchema (advDB "seeds")), seed]),
   ("rec.schema-shape-reduce", shared [.repeatUnion ⟨start,[.lit 2],false,3⟩ 0 1,seed,edge]),
   ("graph.qpp-boundary-predicates", shared [.calc start [.col 0] 0,
       .repeatUnion ⟨.and start eq,[.col 2],false,3⟩ 0 1,(.values nodeSchema (advDB "seeds")),edge]),
   ("graph.path-mat-elide", shared [.project [.col 0] 0,
       .repeatUnion ⟨.eq (.col 0) (.col 2),[.col 3,.col 1],true,2⟩ 0 1,initial,edge]),
   ("rec.late-mat", shared [.repeatUnion ⟨.eq (.col 0) (.col 2),[.col 3,.lit 1],true,2⟩ 0 2,
       .project [.col 0,.lit 1] 0,seed,edge]),
   ("rec.invariant-build-side", shared [hop,seed,edge]),
   ("rec.using-key", shared [minima,depth,initial,edge]),
   ("rec.key-state-join", shared [.join .inner eq 4 0,minima,depth,initial,edge,seed]),
   ("rec.direction", shared [.join .semi eq 1 0,.repeatUnion (walk false 1) 0 1,seed,edge]),
   ("rec.ordered-queue", shared [.sort [] 0 (some 1) 0,hop,seed,edge]),
   ("graph.shortest-path", shared [.aggregate (Frontier.minCol 1) 0,
       .filter second 0,depth,initial,edge]),
   ("graph.selective-path-nfa", shared [.repeatUnion
       ⟨.and (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 4))) (.gt (.col 3) (.lit 0)),
        [.col 3,.col 5],false,3⟩ 0 1,initial,.values [.number,.number,.number,.number] [[1,2,0,1]]]),
   ("graph.anonymous-chain-fuse", shared [path,.join .inner link 1 0,.project [.col 0,.col 1] 0,edge]),
   ("graph.matrix-traverse", shared [path,.join .inner link 0 4,path,pair,edge,edge,small]),
   ("graph.delta-mxm", shared [path,.join .inner link 0 2,.union true 0 1,small,edge]),
   ("graph.triadic", shared [.join .semi (.and (.eq (.col 0) (.col 4)) (.eq (.col 3) (.col 5))) 0 2,
       pair,edge,edge]),
   ("graph.undirected-union", shared [hop,seed,.values edgeSchema [[1,2],[2,1]]]),
   ("graph.split-trail", shared [.repeatUnion (walk false 3) 1 0,.filter (.or first second) 1,seed,
       .union true 0 1,.filter first 1,.filter second 0,edge]),
   ("graph.rel-uniqueness", shared [.join .inner (.and link (.neg (.eq (.col 0) (.col 2)))) 0 1,
       .filter first 1,.filter second 0,edge]),
   ("graph.into-vs-all-heuristic", shared [.project [.col 0,.col 1] 0,pair,small,
       .values nodeSchema [[1],[2]]]),
   ("graph.ordered", shared [.sort [{col := 1}] 0 none 0,depth,initial,edge]),
   ("graph.shortest-fixed-length", shared [.aggregate (Frontier.minCol 0) 0,.project [.lit 2] 0,
       pair,edge,edge]),
   ("graph.collect-distinct", shared [.union false 0 0,.filter (.neg (.isNull (.col 0))) 0,
       .uncollect 0 false 0,.values [.array .number] [[.array [.num 1,.num 1,.num 2]]]]),
   ("graph.label-infer", shared [.join .inner eq 0 2,.filter start 0,(.values nodeSchema (advDB "seeds")),edge]),
   ("graph.label-scan-join", shared [.correlate .semi (.and eq (.eq (.col 2) (.lit 2))) (some 1) 0 1,
       (.values nodeSchema (advDB "seeds")),edge]),
   ("graph.varlen-anchor-promotion", shared [.join .semi eq 0 1,.join .semi eq 1 2,hop,seed,edge]),
   ("graph.eager", shared [.tableModify "seeds" .insert 0,.tableSpool 0,seed]),
   ("graph.merge-specialize", shared [.tableModify "seeds" .insert 0,.join .anti eq 0 1,seed,.scan "seeds"]),
   ("graph.tx-batching", shared [.union true 0 2,.tableModify "seeds" .insert 0,seed,seed])]

def witnesses : List (String × MultiRoot) :=
  [("graph.transition-prune", wTransitionPrune),
   ("graph.seed-prune", wSeedPrune),
   ("graph.anchor-edge-specialize", wAnchorEdge),
   ("graph.bfs-depth-reuse", wBfsDepthReuse),
   ("graph.redundant-label-check", wRedundantLabel),
   ("graph.edge-multiplicity-collapse", parallelEdges false)] ++
    graphPairs.map (fun (id, m, _) => (id, m)) ++ planningWitnesses

private def exercisesRule (r : DAG.Rule) : Bool := Id.run do
  let some (_, m) := witnesses.find? (·.1 == r.id) | return false
  let some p := CertifiedPlan.check sources m | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != m &&
    a.output.dag.eval advDB == m.eval advDB &&
    a.output.dag.validate sources == m.validate sources

#guard witnesses.length == graphRegistry.rules.length
#guard graphRegistry.rules.all exercisesRule

/-! ## Negative Controls (Rules Must Not Fire When Premises Fail) -/

-- Zero-limit stays owned by Owner 11 (never touched by `emptySeed` or `transitionPrune`).
def negZeroLimit : MultiRoot :=
  .single [.repeatUnion
             { condition := .and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))),
               project := [.col 2], all := false, limit := 0 } 0 1,
           .values nodeSchema [],
           .scan "labeled_edges"]

#guard (emptySeed.run negZeroLimit) == negZeroLimit
#guard (transitionPrune.run negZeroLimit) == negZeroLimit
#guard (unrollOne.run negZeroLimit) == negZeroLimit
#guard (anchorEdgeSpecialize.run negZeroLimit) == negZeroLimit

-- Unguarded seed filter (`col 0 = 3` is NOT entailed by `col 0 = col 1`): MUST NOT prune seed!
def negUnguardedSeed : MultiRoot :=
  .single [.filter (.eq (.col 0) (.lit 3)) 0,
           .repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 3 } 0 1,
           .values nodeSchema [[1]],
           .values edgeSchema [[1, 2], [2, 3]]]

#guard (seedPrune.run negUnguardedSeed) == negUnguardedSeed
#guard negUnguardedSeed.eval advDB == [[[3]]]

-- Depth-2 anchored expansion MUST NOT push anchor filter onto `edges`.
def negAnchorDepth2 : MultiRoot :=
  .single [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 2 } 0 1,
           .values nodeSchema [[1]],
           .values edgeSchema [[1, 2], [2, 3]]]

#guard (anchorEdgeSpecialize.run negAnchorDepth2) == negAnchorDepth2
#guard negAnchorDepth2.eval advDB == [[[1], [2], [3]]]

-- Bag-semantics (`all = true`) depth-3 MUST NOT use `bfsDepthReuse` (which is set-only).
def negBfsBag : MultiRoot :=
  ⟨[.repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 3 } 1 2,
    .repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 1 } 0 1,
    .values nodeSchema [[1]],
    .scan "edges"],
   [0, 1]⟩

#guard (bfsDepthReuse.run negBfsBag) == negBfsBag

-- Non-entailed label check MUST NOT be dropped by `redundantLabelCheck`.
def negNonRedundantLabel : MultiRoot :=
  .single [.filter (.eq (.col 1) (.lit (.text "Company"))) 0,
           .project [.col 0, .lit (.text "Person")] 0,
           .scan "seeds"]

#guard (redundantLabelCheck.run negNonRedundantLabel) == negNonRedundantLabel

/-! ## Multi-Root Sharing, Repeated Roots, Shared Diamond & Cached Analysis -/

-- Shared seed across two roots (depth 1 & depth 3) plus a repeated root `[0, 1, 0, 2]`:
def sharedSeedMultiRoot : MultiRoot :=
  ⟨[.repeatUnion
      { condition := .and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))),
        project := [.col 2], all := false, limit := 3 } 1 2,
    .repeatUnion
      { condition := .and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))),
        project := [.col 2], all := false, limit := 1 } 0 1,
    .scan "dup_seeds",
    .scan "labeled_edges"],
   [0, 1, 0, 2]⟩

#guard Id.run do
  let some p := CertifiedPlan.check sources sharedSeedMultiRoot | return false
  let sat := Registry.saturate (graphRegistry.schedule []) (Alternative.identity p.val) 4
  return sat.output.dag != sharedSeedMultiRoot &&
    sat.output.dag.eval advDB == sharedSeedMultiRoot.eval advDB &&
    sat.output.dag.validate sources == sharedSeedMultiRoot.validate sources

-- Canonical cached `Analysis` check on `wRedundantLabel` (zero re-tabulation):
#guard Id.run do
  let some p := CertifiedPlan.check sources wRedundantLabel | return false
  return isRedundantFilterCached p.val 0

/-! ## Finite-Depth Comparison Against Direct Evaluation (Depths 0..4, Set & Bag) -/

private def checkAllDepths : Bool :=
  let allPasses : List Pass :=
    [emptySeed, transitionPrune, seedPrune, anchorEdgeSpecialize,
     unrollOne, bfsDepthReuse, redundantLabelCheck, impossibleEdges]
  [false, true].all fun allFlag =>
    [0, 1, 2, 3, 4].all fun depth =>
      let m : MultiRoot :=
        ⟨[.repeatUnion
            { condition := .and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))),
              project := [.col 2], all := allFlag, limit := depth } 0 1,
          .scan "dup_seeds",
          .scan "labeled_edges"],
         [0, 1, 0]⟩
      allPasses.all fun pass =>
        let m' := pass.run m
        m'.valid && m'.eval advDB == m.eval advDB &&
        m'.validate sources == m.validate sources

#guard checkAllDepths

/-! ## Depth-by-Depth Frontier & Eligible Expansion Measurements -/

-- Cyclic + self-loop + duplicate-edge + NULL graph (seed `[1]`, set semantics `all = false`, depth 4):
def cyclicSpecSet : Iteration :=
  { condition := reachEq, project := [.col 2], all := false, limit := 4 }

def cyclicStatsSet : List DepthStats :=
  traceIteration cyclicSpecSet [[1]] (advDB "edges")

-- Depth 0: frontier=[1] (1), cum=1
-- Depth 1: frontier=[1] matches (1,2), (1,1), (1,2), (1,null) -> 4 eligible, fresh=[2, null] (2), cum=3
-- Depth 2: frontier=[2, null] matches (2,3) -> 1 eligible, fresh=[3] (1), cum=4
-- Depth 3: frontier=[3] matches (3,1) -> 1 eligible, fresh=[] (0), cum=4
-- Depth 4: frontier=[] -> terminates early!
#guard cyclicStatsSet ==
  [{ depth := 0, frontierRows := 1, eligibleExpansions := 0, freshRows := 1, cumulativeRows := 1 },
   { depth := 1, frontierRows := 1, eligibleExpansions := 4, freshRows := 2, cumulativeRows := 3 },
   { depth := 2, frontierRows := 2, eligibleExpansions := 1, freshRows := 1, cumulativeRows := 4 },
   { depth := 3, frontierRows := 1, eligibleExpansions := 1, freshRows := 0, cumulativeRows := 4 }]
#guard totalExpansions cyclicStatsSet == 6
#guard peakFrontier cyclicStatsSet == 2

-- Same cyclic graph under bag/walk semantics (`all = true`, depth 2):
def cyclicSpecBag : Iteration :=
  { condition := reachEq, project := [.col 2], all := true, limit := 2 }

def cyclicStatsBag : List DepthStats :=
  traceIteration cyclicSpecBag [[1]] (advDB "edges")

#guard totalExpansions cyclicStatsBag == 10
#guard (cyclicSpecBag.run [[1]] (advDB "edges")).length == 11

-- Disconnected seed `[99]` on `advDB "edges"` terminates at depth 1 with 0 expansions:
def disconnectedStats : List DepthStats :=
  traceIteration cyclicSpecSet [[99]] (advDB "edges")

#guard disconnectedStats ==
  [{ depth := 0, frontierRows := 1, eligibleExpansions := 0, freshRows := 1, cumulativeRows := 1 },
   { depth := 1, frontierRows := 1, eligibleExpansions := 0, freshRows := 0, cumulativeRows := 1 }]
#guard totalExpansions disconnectedStats == 0

-- Transition pruning vs unpruned labeled edges: filtered edge table drops non-'KNOWS' edges
-- (reducing input edge scan from 7 rows to 5 rows while producing identical depth stats):
def knowsSpec : Iteration :=
  { condition := .and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))),
    project := [.col 2], all := false, limit := 3 }

def prunedKnowsEdges : Table :=
  (advDB "labeled_edges").filter (test (.eq (.col 2) (.lit (.text "KNOWS"))))

#guard (advDB "labeled_edges").length == 7
#guard prunedKnowsEdges.length == 5
#guard traceIteration knowsSpec [[1]] (advDB "labeled_edges") ==
  traceIteration { knowsSpec with condition := reachEq } [[1]] prunedKnowsEdges

/-! ## Fan-Out Fixtures for Owner 03 (Statistics & Cardinality Estimation) -/

/-- Reproducible fan-out benchmark fixtures for Owner 03:
- `chain`: constant fan-out 1 per depth (`1 → 2 → 3 → 4 → 5`).
- `star`: hub fan-out 5 at depth 1, then converging fan-in (`2→7, 3→7`) at depth 2.
- `cyclic`: cyclic + self-loop + duplicate-edge fan-out with NULL absorption. -/
def fanOutChainStats : List DepthStats :=
  traceIteration { condition := reachEq, project := [.col 2], all := false, limit := 4 }
    [[1]] (advDB "chain_edges")

def fanOutStarStats : List DepthStats :=
  traceIteration { condition := reachEq, project := [.col 2], all := false, limit := 3 }
    [[1]] (advDB "star_edges")

#guard fanOutChainStats.map (·.frontierRows) == [1, 1, 1, 1, 1]
#guard fanOutChainStats.map (·.eligibleExpansions) == [0, 1, 1, 1, 1]
#guard fanOutStarStats.map (·.frontierRows) == [1, 1, 5, 1]
#guard fanOutStarStats.map (·.eligibleExpansions) == [0, 5, 2, 0]
#guard fanOutStarStats.map (·.freshRows) == [1, 5, 1, 0]

/-! ## Formal Theorem Examples (All Databases) -/

theorem transition_prune_all_db (db : DB) :
    (transitionPrune.run wTransitionPrune).eval db = wTransitionPrune.eval db :=
  transitionPrune.preserves db wTransitionPrune

theorem seed_prune_all_db (db : DB) :
    (seedPrune.run wSeedPrune).eval db = wSeedPrune.eval db :=
  seedPrune.preserves db wSeedPrune

theorem unroll_one_all_db (db : DB) :
    (unrollOne.run wUnrollOne).eval db = wUnrollOne.eval db :=
  unrollOne.preserves db wUnrollOne

theorem bfs_depth_reuse_all_db (db : DB) :
    (bfsDepthReuse.run wBfsDepthReuse).eval db = wBfsDepthReuse.eval db :=
  bfsDepthReuse.preserves db wBfsDepthReuse

theorem anchor_edge_specialize_all_db (db : DB) :
    (anchorEdgeSpecialize.run wAnchorEdge).eval db = wAnchorEdge.eval db :=
  anchorEdgeSpecialize.preserves db wAnchorEdge

theorem redundant_label_check_all_db (db : DB) :
    (redundantLabelCheck.run wRedundantLabel).eval db = wRedundantLabel.eval db :=
  redundantLabelCheck.preserves db wRedundantLabel

/-! ## Axiom and Architecture Layering Gates -/

open Lean in
run_cmd do
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let checkedDecls : List Name :=
    [ `SummonDB.exprUnshiftCols_eval,
      `SummonDB.predUnshiftCols_eval,
      `SummonDB.Rules.Graph.Pruning.splitEdgeConjuncts_test,
      `SummonDB.Rules.Graph.Pruning.iterateRows_go_congr_width,
      `SummonDB.Rules.Graph.Pruning.iteration_run_transition_prune,
      `SummonDB.Rules.Graph.Pruning.transitionPruneRule,
      `SummonDB.Rules.Recursion.emptySeedRule,
      `SummonDB.Rules.Graph.Pruning.conjunctsEntail_sound,
      `SummonDB.Rules.Graph.Pruning.eraseDups_filter_comm,
      `SummonDB.Rules.Graph.Pruning.iterateRows_go_filter_seed_prune,
      `SummonDB.Rules.Graph.Pruning.filter_iteration_run_seed_prune,
      `SummonDB.Rules.Graph.Pruning.seedPruneRule,
      `SummonDB.Rules.Graph.Pruning.unguarded_seed_prune_counterexample,
      `SummonDB.Rules.Recursion.eraseDups_append,
      `SummonDB.Rules.Recursion.eraseDups_flatMap_eraseDups,
      `SummonDB.Rules.Recursion.Iteration.run_one,
      `SummonDB.Rules.Recursion.unrollOneRule,
      `SummonDB.Rules.Graph.BoundedReuse.iteration_run_bfs_depth_reuse,
      `SummonDB.Rules.Graph.BoundedReuse.bfsDepthReuseRule,
      `SummonDB.Rules.Graph.BoundedReuse.distinct_edges,
      `SummonDB.Rules.Graph.BoundedReuse.distinctEdgesRule,
      `SummonDB.Rules.Graph.Anchor.deriveAnchorEdgePred_sound,
      `SummonDB.Rules.Graph.Anchor.anchorEdgeSpecializeRule,
      `SummonDB.Rules.Graph.Anchor.anchor_edge_specialize_depth2_counterexample,
      `SummonDB.Rules.Graph.Anchor.redundantLabelCheckRule,
      `SummonDB.Rules.Graph.Anchor.isRedundantFilterCached_sound,
      `SummonDB.Rules.Graph.BoundedReuse.distinct_walk,
      `SummonDB.Rules.Graph.graphRules,
      `SummonDB.Rules.Graph.graphRules_ids_nodup,
      `SummonDB.Rules.Graph.graphRules_disjoint_recursion_ids,
      `SummonDB.Rules.Graph.Metrics.traceIterationWithResult_fst_eq_run ]
  for decl in checkedDecls do
    let (_, st) := (Lean.CollectAxioms.collect decl).run (← getEnv) {}
    for ax in st.axioms do
      unless allowedAxioms.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  let env := (← getEnv).header
  let allowedLayers : List String := ["IR", "DAG", "Semantics", "Metadata", "Rewrite", "Rules"]
  let graphMods : List Name :=
    [ `SummonDB.Rules.Graph.Reachability,
      `SummonDB.Rules.Graph.Pruning,
      `SummonDB.Rules.Graph.BoundedReuse,
      `SummonDB.Rules.Graph.Anchor,
      `SummonDB.Rules.Graph.Patterns,
      `SummonDB.Rules.Graph.Traversal,
      `SummonDB.Rules.Graph.Postings,
      `SummonDB.Rules.Graph.Registry,
      `SummonDB.Rules.Graph.Metrics ]
  for name in env.moduleNames, data in env.moduleData do
    if graphMods.contains name then
      for dep in data.imports do
        if (`SummonDB).isPrefixOf dep.module then
          let dst := (dep.module.toString.splitOn ".")[1]?.getD ""
          unless allowedLayers.contains dst do
            throwError "Invalid Rules dependency {name} → {dep.module}"

end SummonDB.Tests.Graph.Independent
