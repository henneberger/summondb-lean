import SummonDB.Tests.Driver
import SummonDB.Optimizer
import SummonDB.Statistics.Collection
import SummonDB.Metadata.Schema
import SummonDB.Rules.Graph.Reachability
import SummonDB.Tests.Graph.Independent

namespace SummonDB.Tests.Graph.Acceptance

open SummonDB
open SummonDB.DAG
open SummonDB.Rules.Graph.Reachability

/-! ## Fixtures and Graph Schemas -/

def nodeSchema : Schema := [.number]
def labeledNodeSchema : Schema := [.number, .scalar .text]
def edgeSchema : Schema := [.number, .number]
def labeledEdgeSchema : Schema := [.number, .number, .scalar .text]
def weightedEdgeSchema : Schema := [.number, .number, .number]

def sources : Schemas
  | "seeds" => some nodeSchema
  | "dup_seeds" => some nodeSchema
  | "nodes" => some labeledNodeSchema
  | "edges" => some edgeSchema
  | "labeled_edges" => some labeledEdgeSchema
  | "weighted_edges" => some weightedEdgeSchema
  | _ => none

def sampleDB : DB
  | "seeds" => [[1], [2]]
  | "dup_seeds" => [[1], [1], [.null], [.null], [2]]
  | "nodes" => [[1, .text "Person"], [2, .text "Company"], [3, .text "Person"]]
  | "edges" => [[1, 2], [2, 3], [3, 1], [1, 1], [1, 2], [.null, 2], [4, 5]]
  | "labeled_edges" =>
    [[1, 2, .text "KNOWS"], [2, 3, .text "WORKS_AT"], [1, 1, .text "KNOWS"], [4, 5, .text "LIKES"]]
  | "weighted_edges" => [[1, 2, 5], [2, 3, 10], [3, 1, 2]]
  | _ => []

def graphStats : Stats := Stats.collect sampleDB

def graphOpt : Optimizer where
  stats := graphStats

def reachEq : Pred := .eq (.col 0) (.col 1)
def labeledReachEq : Pred := .eq (.col 0) (.col 2)

def hasRepeatUnion (g : Graph) : Bool :=
  g.any fun | .repeatUnion .. => true | _ => false

/-! ## Positive Cases: Empty Edge Producers -/

-- 1. Literal empty edge table with duplicate-free seed (`all = false`) bypasses directly to seed.
def emptyLiteralNodup : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 5 } 0 1,
   .values nodeSchema [[1], [2]],
   .values edgeSchema []]

#guard !hasRepeatUnion (step impossibleEdges emptyLiteralNodup)
#guard step impossibleEdges emptyLiteralNodup == [.values nodeSchema [[1], [2]], .values [] []]
#guard eval sampleDB (step impossibleEdges emptyLiteralNodup) == eval sampleDB emptyLiteralNodup
#guard validate sources (step impossibleEdges emptyLiteralNodup) == validate sources emptyLiteralNodup

def exhaustedEdgeOffset : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 4 } 0 1,
   .scan "seeds", .sort [] 2 none 0, .values edgeSchema [[1,2], [2,3]]]

#guard !hasRepeatUnion (step impossibleEdges exhaustedEdgeOffset)
#guard eval sampleDB (step impossibleEdges exhaustedEdgeOffset) == eval sampleDB exhaustedEdgeOffset

-- 2. Literal empty edge table with scanned seed (`all = false`) preserves deduplication via `.union false`.
def emptyLiteralScanSet : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 4 } 0 1,
   .scan "dup_seeds",
   .values edgeSchema []]

#guard !hasRepeatUnion (step impossibleEdges emptyLiteralScanSet)
#guard step impossibleEdges emptyLiteralScanSet == [.union false 0 0, .scan "dup_seeds", .values [] []]
#guard eval sampleDB emptyLiteralScanSet == [[1], [.null], [2]]
#guard eval sampleDB (step impossibleEdges emptyLiteralScanSet) == eval sampleDB emptyLiteralScanSet
#guard validate sources (step impossibleEdges emptyLiteralScanSet) == validate sources emptyLiteralScanSet

-- Counterexample check: bypassing `.scan "dup_seeds"` directly when `all = false` would be UNSOUND.
#guard eval sampleDB [.scan "dup_seeds"] != eval sampleDB emptyLiteralScanSet

-- 3. Literal empty edge table with bag semantics (`all = true`) preserves exact multiplicities.
def emptyLiteralScanBag : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 4 } 0 1,
   .scan "dup_seeds",
   .values edgeSchema []]

#guard !hasRepeatUnion (step impossibleEdges emptyLiteralScanBag)
#guard step impossibleEdges emptyLiteralScanBag == [.scan "dup_seeds", .values [] []]
#guard eval sampleDB (step impossibleEdges emptyLiteralScanBag) == [[1], [1], [.null], [.null], [2]]
#guard eval sampleDB (step impossibleEdges emptyLiteralScanBag) == eval sampleDB emptyLiteralScanBag
#guard validate sources (step impossibleEdges emptyLiteralScanBag) == validate sources emptyLiteralScanBag

-- 4. Conflicting label filter on edge producer (`type = 'KNOWS' AND type = 'LIKES'`).
def conflictingEdgeLabelFilter : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 6 } 0 1,
   .values nodeSchema [[1]],
   .project [.col 0, .col 1] 0,
   .filter (.and (.eq (.col 2) (.lit (.text "KNOWS"))) (.eq (.col 2) (.lit (.text "LIKES")))) 0,
   .scan "labeled_edges"]

#guard !hasRepeatUnion (step impossibleEdges conflictingEdgeLabelFilter)
#guard (step impossibleEdges conflictingEdgeLabelFilter).head? == some (.values nodeSchema [[1]])
#guard eval sampleDB (step impossibleEdges conflictingEdgeLabelFilter) == eval sampleDB conflictingEdgeLabelFilter
#guard validate sources (step impossibleEdges conflictingEdgeLabelFilter) == validate sources conflictingEdgeLabelFilter

-- 5. Empty edge producer via `sort` with `fetch := some 0`.
def zeroFetchEdges : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 3 } 0 1,
   .scan "seeds",
   .sort [{ col := 0 }] 0 (some 0) 0,
   .scan "edges"]

#guard !hasRepeatUnion (step impossibleEdges zeroFetchEdges)
#guard (step impossibleEdges zeroFetchEdges).head? == some (.scan "seeds")
#guard eval sampleDB (step impossibleEdges zeroFetchEdges) == eval sampleDB zeroFetchEdges
#guard validate sources (step impossibleEdges zeroFetchEdges) == validate sources zeroFetchEdges

/-! ## Positive Cases: Unsatisfiable Step Conditions on Non-Empty Scanned Edges -/

-- 6. SQL `= NULL` in traversal step condition over live scanned edges.
def nullEqCondition : Graph :=
  [.repeatUnion
    { condition := .and reachEq (.eq (.col 2) (.lit .null)),
      project := [.col 2], all := true, limit := 8 } 0 1,
   .scan "seeds",
   .scan "edges"]

#guard !hasRepeatUnion (step impossibleEdges nullEqCondition)
#guard step impossibleEdges nullEqCondition == [.scan "seeds", .values [] []]
#guard eval sampleDB (step impossibleEdges nullEqCondition) == eval sampleDB nullEqCondition
#guard validate sources (step impossibleEdges nullEqCondition) == validate sources nullEqCondition

-- 7. Contradictory edge labels in `spec.condition`.
def conflictingStepLabels : Graph :=
  [.repeatUnion
    { condition := .and reachEq
        (.and (.eq (.col 3) (.lit (.text "KNOWS"))) (.eq (.col 3) (.lit (.text "WORKS_AT")))),
      project := [.col 2], all := false, limit := 8 } 0 1,
   .scan "dup_seeds",
   .scan "labeled_edges"]

#guard !hasRepeatUnion (step impossibleEdges conflictingStepLabels)
#guard step impossibleEdges conflictingStepLabels == [.union false 0 0, .scan "dup_seeds", .values [] []]
#guard eval sampleDB (step impossibleEdges conflictingStepLabels) == eval sampleDB conflictingStepLabels
#guard validate sources (step impossibleEdges conflictingStepLabels) == validate sources conflictingStepLabels

-- 8. Strict order irreflexivity (`col 2 > col 2`) and asymmetry (`col 3 > 5 AND 5 > col 3`).
def irreflexiveStepCond : Graph :=
  [.repeatUnion
    { condition := .and reachEq (.gt (.col 2) (.col 2)),
      project := [.col 2], all := true, limit := 5 } 0 1,
   .scan "seeds",
   .scan "edges"]

def asymmetricWeightCond : Graph :=
  [.repeatUnion
    { condition := .and reachEq (.and (.gt (.col 3) (.lit 5)) (.gt (.lit 5) (.col 3))),
      project := [.col 2], all := true, limit := 5 } 0 1,
   .scan "seeds",
   .scan "weighted_edges"]

#guard !hasRepeatUnion (step impossibleEdges irreflexiveStepCond)
#guard !hasRepeatUnion (step impossibleEdges asymmetricWeightCond)
#guard step impossibleEdges irreflexiveStepCond == [.scan "seeds", .values [] []]
#guard step impossibleEdges asymmetricWeightCond == [.scan "seeds", .values [] []]
#guard eval sampleDB (step impossibleEdges irreflexiveStepCond) == eval sampleDB irreflexiveStepCond
#guard eval sampleDB (step impossibleEdges asymmetricWeightCond) == eval sampleDB asymmetricWeightCond

-- 9. Arithmetic folding + transitive equality contradiction in step condition.
def arithAndTransitiveCond : Graph :=
  [.repeatUnion
    { condition := .and reachEq
        (.and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.add (.lit 1) (.lit 1)))),
      project := [.col 2], all := true, limit := 4 } 0 1,
   .scan "seeds",
   .scan "edges"]

#guard !hasRepeatUnion (step impossibleEdges arithAndTransitiveCond)
#guard step impossibleEdges arithAndTransitiveCond == [.scan "seeds", .values [] []]
#guard eval sampleDB (step impossibleEdges arithAndTransitiveCond) == eval sampleDB arithAndTransitiveCond

/-! ## Positive Cases: Cross-Relation Seed / Edge / Step Incompatibility -/

-- 10. Edge producer filtered to `'WORKS_AT'`, step condition requires `'KNOWS'` (neither alone is unsat).
def edgeVsStepLabelMismatch : Graph :=
  [.repeatUnion
    { condition := .and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))),
      project := [.col 2], all := false, limit := 8 } 0 1,
   .values nodeSchema [[1], [2]],
   .filter (.eq (.col 2) (.lit (.text "WORKS_AT"))) 0,
   .scan "labeled_edges"]

#guard !predUnsatisfiable (.eq (.col 2) (.lit (.text "WORKS_AT")))
#guard !predUnsatisfiable (.and reachEq (.eq (.col 3) (.lit (.text "KNOWS"))))
#guard !hasRepeatUnion (step impossibleEdges edgeVsStepLabelMismatch)
#guard (step impossibleEdges edgeVsStepLabelMismatch).head? == some (.values nodeSchema [[1], [2]])
#guard eval sampleDB (step impossibleEdges edgeVsStepLabelMismatch) == eval sampleDB edgeVsStepLabelMismatch
#guard validate sources (step impossibleEdges edgeVsStepLabelMismatch) == validate sources edgeVsStepLabelMismatch

-- 11. Seed relation projected with fixed `'Company'` label, step condition requires `'Person'`.
def seedVsStepLabelMismatch : Graph :=
  [.repeatUnion
    { condition := .and labeledReachEq (.eq (.col 1) (.lit (.text "Person"))),
      project := [.col 3, .lit (.text "Person")], all := true, limit := 5 } 0 2,
   .project [.col 0, .lit (.text "Company")] 0,
   .scan "seeds",
   .scan "edges"]

#guard !hasRepeatUnion (step impossibleEdges seedVsStepLabelMismatch)
#guard step impossibleEdges seedVsStepLabelMismatch ==
  [.project [.col 0, .lit (.text "Company")] 0, .scan "seeds", .values [] []]
#guard eval sampleDB (step impossibleEdges seedVsStepLabelMismatch) == eval sampleDB seedVsStepLabelMismatch
#guard validate sources (step impossibleEdges seedVsStepLabelMismatch) == some labeledNodeSchema
#guard validate sources (step impossibleEdges seedVsStepLabelMismatch) == validate sources seedVsStepLabelMismatch

-- 12. Disjoint endpoint values between concrete seed (`[[1]]`) and concrete edges (`[[2, 3]]`).
def disjointEndpoints : Graph :=
  [.repeatUnion
    { condition := reachEq, project := [.col 2], all := false, limit := 6 } 0 1,
   .values nodeSchema [[1]],
   .values edgeSchema [[2, 3]]]

#guard !hasRepeatUnion (step impossibleEdges disjointEndpoints)
#guard step impossibleEdges disjointEndpoints == [.values nodeSchema [[1]], .values [] []]
#guard eval sampleDB (step impossibleEdges disjointEndpoints) == [[1]]
#guard eval sampleDB (step impossibleEdges disjointEndpoints) == eval sampleDB disjointEndpoints

/-! ## Negative Cases: Zero-Limit Boundary (Owned by Owner 11) -/

-- 13. Zero-limit with possible edges MUST NOT be rewritten.
def zeroLimitNormal : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 0 } 0 1,
   .scan "seeds",
   .scan "edges"]

-- 14. Zero-limit with empty edges MUST NOT be rewritten (stays owned by Owner 11).
def zeroLimitEmptyEdges : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 0 } 0 1,
   .scan "seeds",
   .values edgeSchema []]

-- 15. Zero-limit with `const false` condition MUST NOT be rewritten (stays owned by Owner 11).
def zeroLimitFalseCond : Graph :=
  [.repeatUnion { condition := .const false, project := [.col 2], all := true, limit := 0 } 0 1,
   .scan "seeds",
   .scan "edges"]

#guard step impossibleEdges zeroLimitNormal == zeroLimitNormal
#guard step impossibleEdges zeroLimitEmptyEdges == zeroLimitEmptyEdges
#guard step impossibleEdges zeroLimitFalseCond == zeroLimitFalseCond

theorem zero_limit_always_preserved (g : Graph) (spec : Iteration) (i j : Nat)
    (h : spec.limit = 0) :
    impossibleEdgeRule.apply g (.repeatUnion spec i j) = .keep (.repeatUnion spec i j) :=
  impossibleEdges_zero_limit_noop g spec i j h

/-! ## Negative Cases: Satisfiable Graphs (Cycles, Self-Loops, Parallel Edges, Reversed, NULLs) -/

-- 16. Cyclic graph with self-loops, parallel edges, NULL endpoints, disconnected component (`all = false`).
def cyclicReachSet : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 8 } 0 1,
   .values nodeSchema [[1]],
   .scan "edges"]

#guard step impossibleEdges cyclicReachSet == cyclicReachSet
#guard eval sampleDB cyclicReachSet == [[1], [2], [3]]

-- 17. Same graph with bag/walk semantics (`all = true`) preserves parallel-edge and self-loop multiplicities.
def cyclicWalkBag : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := true, limit := 2 } 0 1,
   .values nodeSchema [[1]],
   .scan "edges"]

#guard step impossibleEdges cyclicWalkBag == cyclicWalkBag
#guard (eval sampleDB cyclicWalkBag).length > (eval sampleDB cyclicReachSet).length

-- 18. Reversed direction traversal (`frontier = edge.dst`, project `edge.src`).
def reversedReach : Graph :=
  [.repeatUnion { condition := .eq (.col 0) (.col 2), project := [.col 1], all := false, limit := 5 } 0 1,
   .values nodeSchema [[3]],
   .scan "edges"]

#guard step impossibleEdges reversedReach == reversedReach
#guard eval sampleDB reversedReach == [[3], [2], [1], [.null]]

-- 19. Disconnected component with valid edges (edges exist and could match, must NOT be dropped).
def disconnectedSatisfiable : Graph :=
  [.repeatUnion { condition := reachEq, project := [.col 2], all := false, limit := 5 } 0 1,
   .values nodeSchema [[99]],
   .scan "edges"]

#guard step impossibleEdges disconnectedSatisfiable == disconnectedSatisfiable
#guard eval sampleDB disconnectedSatisfiable == [[99]]

/-! ## Shared Consumers and DAG Sharing -/

-- 20. One impossible-edge `repeatUnion` consumed by two downstream branches (filtered + unfiltered).
def sharedImpossibleConsumer : Graph :=
  [.union true 0 1,
   .filter (.gt (.col 0) (.lit 1)) 0,
   .repeatUnion
     { condition := .and reachEq (.eq (.col 2) (.lit .null)),
       project := [.col 2], all := false, limit := 5 } 0 1,
   .scan "dup_seeds",
   .scan "edges"]

#guard valid (step impossibleEdges sharedImpossibleConsumer)
#guard eval sampleDB (step impossibleEdges sharedImpossibleConsumer) ==
  eval sampleDB sharedImpossibleConsumer
#guard validate sources (step impossibleEdges sharedImpossibleConsumer) ==
  validate sources sharedImpossibleConsumer

-- 21. One shared edge scan consumed by both a satisfiable `repeatUnion` and an impossible-edge `repeatUnion`.
def sharedEdgeProducer : Graph :=
  [.union true 0 1,
   .repeatUnion
     { condition := .and reachEq (.eq (.col 2) (.lit .null)),
       project := [.col 2], all := true, limit := 5 } 1 2,
   .repeatUnion
     { condition := reachEq, project := [.col 2], all := false, limit := 5 } 0 1,
   .values nodeSchema [[1]],
   .scan "edges"]

#guard valid (step impossibleEdges sharedEdgeProducer)
#guard eval sampleDB (step impossibleEdges sharedEdgeProducer) == eval sampleDB sharedEdgeProducer
#guard validate sources (step impossibleEdges sharedEdgeProducer) == validate sources sharedEdgeProducer

/-! ## Optimizer Integration and Modeled Cost Reduction -/

#guard eval sampleDB (selectedGraph graphOpt nullEqCondition (sources := sources)) == eval sampleDB nullEqCondition
#guard graphOpt.objective (.single (step impossibleEdges nullEqCondition)) < graphOpt.objective (.single nullEqCondition)
#guard !hasRepeatUnion (selectedGraph graphOpt nullEqCondition (sources := sources))
#guard selectedGraph graphOpt nullEqCondition (sources := sources) == [.scan "seeds", .values [] []]

#guard eval sampleDB (selectedGraph graphOpt edgeVsStepLabelMismatch (sources := sources)) == eval sampleDB edgeVsStepLabelMismatch
#guard graphOpt.objective (.single (step impossibleEdges edgeVsStepLabelMismatch)) <
  graphOpt.objective (.single edgeVsStepLabelMismatch)

/-! ## Small Enumerated Graph Differential Tests -/

private def smallEdgeGraphs : List Table :=
  [ [],
    [[1, 1]],
    [[1, 2], [2, 3]],
    [[1, 2], [2, 1]],
    [[1, 2], [1, 2], [2, 3]],
    [[1, 2], [1, 3], [2, 3], [3, 1]],
    [[2, 3], [3, 2]],
    [[1, .null], [.null, 2], [2, 3]] ]

private def smallSeeds : List Table :=
  [ [], [[1]], [[1], [1]], [[1], [2]], [[.null], [1], [.null]] ]

private def mkGraphForTest (all : Bool) (limit : Nat) (cond : Pred)
    (seed edges : Table) : Graph :=
  [.repeatUnion { condition := cond, project := [.col 2], all := all, limit := limit } 0 1,
   .values nodeSchema seed,
   .values edgeSchema edges]

private def checkAllEnumerated : Bool :=
  let conds : List Pred :=
    [ reachEq,
      .const false,
      .unknown,
      .and reachEq (.eq (.col 2) (.lit .null)),
      .and reachEq (.gt (.col 1) (.col 1)),
      .and reachEq (.and (.eq (.col 1) (.lit 1)) (.eq (.col 1) (.lit 2))) ]
  smallEdgeGraphs.all fun edges =>
    smallSeeds.all fun seed =>
      conds.all fun cond =>
        [false, true].all fun all =>
          [0, 1, 3].all fun lim =>
            let g := mkGraphForTest all lim cond seed edges
            let g' := step impossibleEdges g
            valid g' && eval sampleDB g' == eval sampleDB g

#guard checkAllEnumerated

/-! ## Formal Theorem Examples (All Databases) -/

theorem empty_edges_exact_all_db (db : DB) :
    eval db (step impossibleEdges emptyLiteralScanSet) = eval db emptyLiteralScanSet :=
  step_sound impossibleEdges emptyLiteralScanSet db

theorem impossible_cond_exact_all_db (db : DB) :
    eval db (step impossibleEdges nullEqCondition) = eval db nullEqCondition :=
  step_sound impossibleEdges nullEqCondition db

theorem cross_relation_exact_all_db (db : DB) :
    eval db (step impossibleEdges edgeVsStepLabelMismatch) = eval db edgeVsStepLabelMismatch :=
  step_sound impossibleEdges edgeVsStepLabelMismatch db

theorem shared_consumer_exact_all_db (db : DB) :
    eval db (step impossibleEdges sharedEdgeProducer) = eval db sharedEdgeProducer :=
  step_sound impossibleEdges sharedEdgeProducer db

/-! ## Proof Axiom and Architecture Layering Gates -/

open Lean in
run_cmd do
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let checkedDecls : List Name :=
    [ `SummonDB.DAG.iteration_run_of_impossible_edges,
      `SummonDB.predUnsatisfiable_sound,
      `SummonDB.Rules.Graph.Reachability.isImpossibleEdge_sound,
      `SummonDB.Rules.Graph.Reachability.impossibleEdgeRule,
      `SummonDB.Rules.Graph.Reachability.impossibleEdges,
      `SummonDB.Rules.Graph.Reachability.impossibleEdges_sound,
      `SummonDB.Rules.Graph.Reachability.impossibleEdges_zero_limit_noop ]
  for decl in checkedDecls do
    let (_, st) := (Lean.CollectAxioms.collect decl).run (← getEnv) {}
    for ax in st.axioms do
      unless allowedAxioms.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  let env := (← getEnv).header
  let allowedLayers : List String := ["IR", "DAG", "Semantics", "Metadata", "Rewrite", "Rules"]
  for name in env.moduleNames, data in env.moduleData do
    if name == `SummonDB.Rules.Graph.Reachability then
      for dep in data.imports do
        if (`SummonDB).isPrefixOf dep.module then
          let dst := (dep.module.toString.splitOn ".")[1]?.getD ""
          unless allowedLayers.contains dst do
            throwError "Invalid Rules dependency {name} → {dep.module}"

end SummonDB.Tests.Graph.Acceptance
