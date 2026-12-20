import SummonDB.Physical.Planning

namespace SummonDB.Tests.Physical.Planning
open SummonDB.DAG SummonDB.Physical

private def sources : Schemas := fun _ => some [.number]
private def stats : Stats := {rows := fun _ => 100}
private def condition : Pred := .eq (.col 0) (.col 1)
private def shared : MultiRoot :=
  ⟨[.join .inner condition 1 1, .join .inner condition 0 0, .scan "s"], [1, 0, 0]⟩
private def both : Policy := ⟨[(0, .hashJoin 1), (1, .hashJoin 1)], none⟩

#guard shared.valid
private def estimates := Estimates.build stats {} {} shared
private def eligible := estimates.eligible none (Analysis.build sources shared)
#guard estimates.resources both == resources stats {} {} shared both
#guard (estimates.refresh (.single [.scan "s"])).resources default ==
  resources stats {} {} (.single [.scan "s"]) default
#guard eligible == [(0, 1), (1, 1)]
#guard SummonDB.Physical.extend eligible none 0 default == [⟨[(0, .hashJoin 1)], none⟩]
#guard SummonDB.Physical.extend eligible none 1 ⟨[(0, .hashJoin 1)], none⟩ == [both]
#guard SummonDB.Physical.extend eligible none 2 both == []
#guard eligibleJoins stats {} {} (some 99) sources shared == []
#guard eligibleJoins stats {} {} none (fun _ => none) shared == []
#guard eligibleJoins stats {} {} none sources (.single [.join .inner .unknown 0 0, .scan "s"]) == []
#guard eligibleJoins stats {} {} none sources .empty == []
#guard (resources stats {} {} shared both).work < (resources stats {} {} shared default).work
#guard (resources stats {} {} shared both).peakMemory >
  (resources stats {} {} shared default).peakMemory

private def rows : Table := [[.null], [4], [4], [1]]
private def lookup (cols : List Nat) : IndexProvider :=
  fun t => some ⟨EquiIndex.build cols t, EquiIndex.build_matches cols t⟩
private def actual : Node := .join .inner condition 0 0
private def baseline := actual.exec (fun _ => []) (fun _ => rows)
#guard runNode both 0 (fun _ => []) (fun _ => rows) actual == baseline
#guard runNodeWithIndex (lookup [0]) {both with maxBuildRows := some 1} 1
  (fun _ => []) (fun _ => rows) actual == baseline
#guard runNodeWithIndex (lookup [2]) {both with maxBuildRows := some 1} 1
  (fun _ => []) (fun _ => rows) actual == baseline
#guard runNode ⟨[(1, .hashJoin 4)], none⟩ 1 (fun _ => []) (fun _ => rows) actual == baseline

end SummonDB.Tests.Physical.Planning
