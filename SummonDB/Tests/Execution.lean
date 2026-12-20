import SummonDB.Statistics.Collection
import SummonDB.Optimizer

namespace SummonDB.Tests.Execution
open DAG Physical

private def graph : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 1)) 0, .join .inner (.eq (.col 0) (.col 1)) 0 1,
     .scan "left", .scan "right"], [0, 1, 0]⟩

private def db : DB := fun _ => [[2], [.null], [1], [2]]
private def opt : Optimizer := { stats := Stats.collect db }
private def profile : Optimizer := { opt with prices := .balanced }
private def backend : SummonDB.Execution where
  index t := some ⟨EquiIndex.build [0] t, EquiIndex.build_matches [0] t⟩
  segments t := some ⟨[{rows := t}], by simp [Storage.concatSegments, Storage.Segment.Valid]⟩

#guard (selectInnerJoin {} {} [.number] 0 50 (.eq (.col 0) (.col 1))).algo == .nestedLoop
private def request : OptimizationRequest := {plan := graph, sources := fun _ => some [.number]}
private def run (o : Optimizer) (strategy : Strategy) (x : SummonDB.Execution)
    (cap : Option Nat := none) :=
  (o.optimize {request with strategy, maxBuildRows := cap}).map (·.execute db x)

#guard run opt .exact backend == some (graph.eval db)
#guard run profile (.bounded 1) backend == some (graph.eval db)
#guard run opt (.hep 3) {} == some (graph.eval db)
#guard ((run opt .exact backend).getD []).map List.length == [4, 5, 4]
#guard profile.objective graph > opt.objective graph
#guard run opt .exact {backend with index := fun _ => none} (some 0) == some (graph.eval db)
private def large := {opt with stats := {rows := fun _ => 1000}}
-- The filtered and unfiltered joins are both roots after predicate fusion.
#guard (large.optimize request).map (·.policy.hashJoins) == some [(0, 1), (1, 1)]
#guard (large.optimize {request with maxBuildRows := some 0}).map (·.policy.hashJoins) == some []
#guard run large .exact backend == some (graph.eval db)
#guard run large .exact {} == some (graph.eval db)
#guard (({large with prices := {peakMemory := 10000}} : Optimizer).optimize request).map
  (·.policy.hashJoins) == some []

private def joinKey : Pred := .eq (.col 0) (.col 1)
private def available : JoinCapabilities := {hasRightIndex := fun _ => true}
private def dearReads := {available with prices := {randIO := 100}}
private def dearMemory : JoinCapabilities := {prices := {peakMemory := 100}}

#guard (selectInnerJoin {} available [.number] 10 20 joinKey).algo ==
  .indexLookup (extractEquiSpec 1 joinKey)
#guard (selectInnerJoin {} dearReads [.number] 10 20 joinKey).algo ==
  .hashIndex (extractEquiSpec 1 joinKey)
#guard (selectInnerJoin {} dearMemory [.number] 10 20 joinKey).algo == .nestedLoop
#guard run profile (.bounded 1) backend == some (graph.eval db)

end SummonDB.Tests.Execution
