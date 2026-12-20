import SummonDB
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.Outputs
open DAG

private def opt : Optimizer := {stats := {rows := fun _ => 100}}
private def sources : Schemas := fun _ => some [.number]
private def request (m : MultiRoot) (strategy : Strategy := .exact) : OptimizationRequest :=
  {plan := m, sources, strategy}
private def selected (m : MultiRoot) (strategy : Strategy := .exact) :=
  (opt.optimize (request m strategy)).map (·.plan)

private def diamond : MultiRoot :=
  ⟨[.union true 0 1, .filter (.const true) 1, .tableSpool 0, .scan "items"], [0, 1, 2, 1]⟩

#guard diamond.valid
#guard diamond.eval db == [db "items" ++ db "items", db "items", db "items", db "items"]
#guard (selected diamond).map (·.valid) == some true
#guard (selected diamond).map (·.eval db) == some (diamond.eval db)
#guard (selected diamond (.bounded 1)).map (·.eval db) == some (diamond.eval db)
#guard selected diamond (.bounded 0) == some diamond
#guard (selected diamond).any (fun m => opt.objective m < opt.objective diamond)

private def repeated : MultiRoot := ⟨[.scan "items", .scan "items"], [0, 1, 0]⟩
private def shared : MultiRoot := ⟨[.scan "items"], [0, 0, 0]⟩
#guard selected repeated == some shared
#guard selected repeated (.bounded 1) == some shared
#guard selected repeated (.bounded 0) == some repeated
#guard selected repeated (.hep 8) == some shared
#guard shared.eval db == repeated.eval db
#guard (opt.optimize {request repeated with disabled := ["materialize.share", "materialize.equiv-share"]}).map
  (·.plan) == some repeated
#guard (opt.optimize (request diamond (.bounded 0))).map (·.certificate.complete) == some false
#guard (opt.optimize (request repeated)).map (·.certificate.complete) == some true
#guard selected .empty == some .empty
#guard selected ⟨repeated.graph, [0, 2]⟩ == none
#guard selected ⟨[.tableSpool 3], []⟩ == none

private def ordered : MultiRoot := ⟨[.values [] [], .scan "items"], [1, 0, 1]⟩
#guard ordered.validate sources == some [[.number], [], [.number]]
#guard (selected ordered).map (·.eval db) == some [db "items", [], db "items"]
#guard (selected ⟨ordered.graph, [1]⟩).map (·.eval db) == some [db "items"]

end SummonDB.Tests.Outputs
