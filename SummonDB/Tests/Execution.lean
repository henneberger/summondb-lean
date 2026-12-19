import SummonDB.Statistics.Collection
import SummonDB.Optimizer.Execution

namespace SummonDB.Tests.Execution
open DAG Physical

private def graph : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 1)) 0, .join .inner (.eq (.col 0) (.col 1)) 0 1,
     .scan "left", .scan "right"], [0, 1, 0]⟩

private def db : DB := fun _ => [[2], [.null], [1], [2]]
private def opt : Optimizer := { stats := Stats.collect db }
private def profile : Optimizer := { opt with prices := .balanced }
private def backend : SummonDB.Execution where
  leftSchema := fun _ => some [.number]
  index t := some ⟨EquiIndex.build [0] t, EquiIndex.build_matches [0] t⟩
  segments t := some ⟨[{rows := t}], by simp [Storage.concatSegments, Storage.Segment.Valid]⟩

#guard (selectInnerJoin {} {} [.number] 0 50 (.eq (.col 0) (.col 1))).algo == .nestedLoop
#guard backend.run {} db graph == graph.eval db
#guard backend.run {} db (profile.outputs graph (some 1)) == graph.eval db
#guard backend.run {} db (opt.outputs graph) == graph.eval db
#guard (backend.run {} db graph).map List.length == [4, 5, 4]
#guard profile.cost [] graph.graph > opt.cost [] graph.graph
#guard ({ backend with index := fun _ => none, maxBuildRows := some 0 } : SummonDB.Execution).run
  {} db graph == graph.eval db

private def joinKey : Pred := .eq (.col 0) (.col 1)
private def available : JoinCapabilities := {hasRightIndex := fun _ => true}
private def dearReads := {available with prices := {randIO := 100}}
private def dearMemory : JoinCapabilities := {prices := {peakMemory := 100}}

#guard (selectInnerJoin {} available [.number] 10 20 joinKey).algo ==
  .indexLookup (extractEquiSpec 1 joinKey)
#guard (selectInnerJoin {} dearReads [.number] 10 20 joinKey).algo ==
  .hashIndex (extractEquiSpec 1 joinKey)
#guard (selectInnerJoin {} dearMemory [.number] 10 20 joinKey).algo == .nestedLoop
#guard profile.execute backend db graph (some 1) == graph.eval db

end SummonDB.Tests.Execution
