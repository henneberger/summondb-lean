import SummonDB.Verification.Alternatives
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.ArchitecturePipeline
open DAG Optimizer Verification

private def opt : Optimizer := {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}
private def sources : Schemas := fun _ => some [.number]

private def agreement (m : MultiRoot) : Bool := Id.run do
  let req : OptimizationRequest := {plan := m, sources}
  let some r := opt.optimize req | return false
  let xs := enumerate (Candidate.steps opt req r.input) (Candidate.initial opt req r.input)
  let some b := opt.optimize {req with strategy := .bounded r.certificate.maxPreTrimFrontier}
    | return false
  return r.certificate.complete && b.certificate.complete && b.cost == r.cost &&
    xs.contains r.selected && xs.all (fun y => r.cost ≤ y.price) &&
    r.execute db == m.eval db && b.execute db == m.eval db

#guard agreement (.single q)
#guard agreement ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1,
    .filter (.const true) 0, .scan "items"], [0, 1, 0]⟩

private def rule := standardRules.headD
  (.ofPass ⟨"fallback", "fixture", [.explore], 0, fun _ => true⟩ (fun _ => pushDown))
#guard (Registry.create [rule, rule]).isNone
#guard (Registry.create [{rule with id := ""}]).isNone
#guard (Registry.create [{rule with phases := []}]).isNone
#guard standardRegistry.rules.all fun r =>
  (standardRegistry.schedule []).any fun t => t.id == r.id
#guard standardRegistry.rules.all fun r =>
  !(standardRegistry.schedule [r.id]).any fun t => t.id == r.id

private def doublePush : MultiRoot :=
  ⟨[.filter (.const true) 1, .filter (.const true) 0, .scan "items"], [1,0,1]⟩

#guard Id.run do
  let some p := CertifiedPlan.check sources doublePush | return false
  let some r := standardRules.find? (·.id == "filter.trivial") | return false
  let xs := r.offer p.val
  return (xs.map (·.output.dag)).eraseDups.length == 3 &&
    xs.all fun a => a.output.dag.eval db == doublePush.eval db

example {s : Schemas} (p : CertifiedPlan s) (r : DAG.Rule) (a : Alternative p)
    (_h : a ∈ r.offer p) : a.output.dag.Equivalent p.dag ∧
      a.output.dag.validate s = p.dag.validate s ∧ a.output.dag.valid := by
  exact ⟨a.preserves, by rw [a.output.typed, p.typed, a.schemaEq], a.output.valid⟩

end SummonDB.Tests.ArchitecturePipeline
