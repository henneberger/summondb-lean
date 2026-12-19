import SummonDB.Verification.Schedule
import SummonDB.Verification.Scheduling
import SummonDB.Tests.Driver
import SummonDB

namespace SummonDB.Tests.Schedule
open DAG

private def sources : Schemas := fun _ => some [.number]
private def opt : Optimizer := { stats := {rows := fun _ => 100} }
private def anti : Graph := [.join .anti .unknown 0 1, .scan "left", .scan "right"]

#guard hepGraph schedule anti 1 == [.scan "left", .values [] []]
#guard singletonPlan opt sources anti == some [.scan "left", .values [] []]
#guard singletonPlan opt sources anti (some 1) == some [.scan "left", .values [] []]
#guard singletonPlan opt sources anti (some 0) == some anti

end SummonDB.Tests.Schedule

namespace SummonDB.Tests.Schedule
open DAG

private def limits : Graph :=
  [.sort [] 2 (some 3) 0, .sort [] 1 (some 4) 0, .scan "left"]
private def limited : Graph := [.sort [] 3 (some 2) 1, .values [] [], .scan "left"]

#guard hepGraph schedule limits 1 == limited
#guard singletonPlan opt sources limits == some limited
#guard singletonPlan opt sources limits (some 1) == some limited
#guard ((singletonResult opt sources limits (some 16)).map (·.certificate.complete)) == some true
#guard ((singletonResult opt sources limits (some 0)).map (·.certificate.complete)) == some false
#guard ((singletonResult opt sources limits (some 1)).map (·.plan.first)) == singletonPlan opt sources limits (some 1)

end SummonDB.Tests.Schedule

namespace SummonDB.Tests.Schedule
open DAG

private def unreachable (limit : Nat) : Graph :=
  [.repeatUnion {condition := .const false, project := [.col 1], all := true, limit} 0 1,
    .scan "left", .scan "right"]
private def seedOnly : Graph := [.scan "left", .values [] []]
#guard hepGraph schedule (unreachable 0) 1 == seedOnly
#guard hepGraph schedule (unreachable 8) 1 == seedOnly
#guard singletonPlan opt sources (unreachable 8) == some seedOnly
#guard singletonPlan opt sources (unreachable 8) (some 1) == some seedOnly
#guard singletonPlan opt sources (unreachable 8) (some 0) == some (unreachable 8)

end SummonDB.Tests.Schedule

namespace SummonDB.Tests.Schedule
open DAG

private def p : Pred := .gt (.col 0) (.lit 3)
private def absorbed : Graph := [.filter (.or p (.and p (.isNull (.col 0)))) 0, .scan "left"]
private def reduced : Graph := [.filter p 0, .scan "left"]
#guard hepGraph schedule absorbed 1 == reduced
#guard singletonPlan opt sources absorbed == some reduced
#guard singletonPlan opt sources absorbed (some 1) == some reduced

end SummonDB.Tests.Schedule
