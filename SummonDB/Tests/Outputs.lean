import SummonDB
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Outputs
open DAG

private def opt : Optimizer where
  stats := { rows := fun _ => 100 }
  passes := [share, DAG.trivial]

private def diamond : MultiRoot :=
  ⟨[.union true 0 1, .filter (.const true) 1, .tableSpool 0, .scan "items"], [0, 1, 2, 1]⟩

#guard diamond.valid
#guard diamond.eval db == [db "items" ++ db "items", db "items", db "items", db "items"]
#guard (opt.outputs diamond).valid
#guard (opt.outputs diamond).eval db == diamond.eval db
#guard (opt.outputs diamond (some 1)).eval db == diamond.eval db
#guard opt.outputs diamond (some 0) == diamond
#guard opt.cost [] (opt.outputs diamond).graph < opt.cost [] diamond.graph

private def repeated : MultiRoot :=
  ⟨[.scan "items", .scan "items"], [0, 1, 0]⟩
#guard (opt.outputs repeated).roots == [0, 0, 0]
#guard (opt.outputs repeated).graph == [.scan "items"]
#guard (opt.outputs repeated).eval db == repeated.eval db

private def grouped : Optimizer := {opt with passes := [Pass.group "batch" opt.passes]}
#guard grouped.outputs repeated == opt.outputs repeated
#guard (hepRound opt.passes diamond).eval db == diamond.eval db

private def sources : Schemas := fun _ => some [.number]

#guard opt.checked sources diamond == some (opt.outputs diamond)
#guard opt.checked sources repeated (some 1) == some (opt.outputs repeated)
#guard opt.checked sources repeated (some 0) == some repeated
#guard (opt.checkedReport sources repeated).map (·.plan) == opt.checked sources repeated
#guard (opt.checkedReport sources diamond (some 0)).map (·.certificate.complete) == some false
#guard (opt.checkedReport sources repeated).map (·.certificate.complete) == some true
#guard opt.checked sources .empty == some .empty
#guard opt.checked sources ⟨repeated.graph, [0, 2]⟩ == none
#guard opt.checked sources ⟨[.tableSpool 3], []⟩ == none
#guard (hepRun opt.passes repeated 8).graph.roots == [0, 0, 0]
#guard (hepRun opt.passes repeated 8).graph.eval db == repeated.eval db

private def ordered : MultiRoot := ⟨[.values [] [], .scan "items"], [1, 0, 1]⟩
#guard ordered.validate sources == some [[.number], [], [.number]]
#guard (opt.checked sources ordered).map (·.eval db) == some [db "items", [], db "items"]
#guard (opt.outputs ⟨ordered.graph, [1]⟩).eval db == [db "items"]

end SummonDB.Tests.Outputs
