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
#guard (MultiRoot.round opt.passes diamond).eval db == diamond.eval db

end SummonDB.Tests.Outputs
