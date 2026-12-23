import SummonDB.Portfolio.DAG
import SummonDB.Adapters.Iceberg.Rules

namespace SummonDB.Tests.Workload
open DAG

private def sources : Schemas := fun n => if n == "events" then some [.number,.number] else none
private def shared : Pred := .gt (.col 1) (.lit 0)
private def input (low : Nat) : Graph :=
  [.filter (.and shared (.gt (.col 0) (.lit (.num low)))) 0, .scan "events"]

-- A dangling child in root zero must not bind to the next root.
#guard (OptimizationRequest.ofRoots sources [[.project [.col 0] 0], [.scan "events"]]).isNone
#guard (OptimizationRequest.ofRoots sources [[.scan "unknown"]]).isNone

private def check : Option Bool := do
  let q ← OptimizationRequest.ofRoots sources [input 2, input 8]
  let empty ← Registry.create []
  let o : Optimizer := {stats := {rows := fun _ => 100000}, registry := empty}
  let checked ← CertifiedPlan.check sources q.plan
  let some rule := o.withWorkloadRules.registry.rules.find? (·.id == "storage.workload.domain") | none
  let [alt] := rule.offer checked.val | none
  let db : DB := fun _ => [[3,1],[3,1],[9,1],[10,0],[.null,2]]
  guard (alt.output.dag.eval db == q.plan.eval db)
  let r ← o.optimizeWorkload q
  guard (r.cost ≤ o.objective q.plan && r.plan.eval db == q.plan.eval db)
  guard (r.plan.roots.length == 2)
  let plan ← (Portfolio.chooseShared r (128*1024*1024) 12).toOption
  let zero ← (Portfolio.chooseShared r 0 12).toOption
  guard (zero.decision.states.isEmpty && zero.decision.routes == ["direct","direct"])
  guard (plan.decision.states.length == 1 && plan.decision.routes == plan.decision.states ++ plan.decision.states)
  let reader := plan.prebuild db q.sources r.plan
  guard (reader.eval db == q.plan.eval db && (reader.validate sources).isSome)
  guard (!reader.graph.any fun n => match n with | .scan _ => true | _ => false)
  return plan.candidates.any fun c => c.consumers == [0,1]

#guard check == some true
end SummonDB.Tests.Workload
