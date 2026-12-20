import SummonDB.Tests.Integration.Reuse
import SummonDB.Tests.Integration.Sequences
import SummonDB.Tests.Integration.Ordering
import SummonDB.Tests.Integration.Topics.TopFetch
import SummonDB.Tests.Integration.Topics.EdgeBind
import SummonDB.Tests.Integration.Topics.PushExpr
import SummonDB.Tests.Integration.Topics.UnionReuse
import SummonDB.Tests.Integration.Topics.ConstantAnti
import SummonDB.Tests.Integration.Topics.Optional
import SummonDB.Tests.Integration.Topics.JoinWidth
import SummonDB.Tests.Integration.Topics.Inequality
import SummonDB.Tests.Integration.Topics.CountLimit
import SummonDB.Tests.Integration.Topics.Exclusion
import SummonDB.Tests.Integration.Topics.Self
import SummonDB.Tests.Integration.Topics.Literals
import SummonDB.Tests.Integration.Topics.Cycle
import SummonDB.Tests.Integration.Topics.Prune
import SummonDB.Tests.Integration.Topics.Flatten
import SummonDB.Tests.Integration.Topics.Shuffle
import SummonDB.Tests.Integration.Analytical
import SummonDB.Tests.Integration.Recursive
import SummonDB.Tests.Integration.Relational
import SummonDB.Verification.Alternatives
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests.ArchitecturePipeline
open DAG Optimizer Verification Integration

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

private def recursiveFixture (limit : Nat) : Graph :=
  [.repeatUnion {condition := .const false, project := [.col 1], all := true, limit} 0 1,
   .scan "items", .scan "right"]

private def counted : Graph :=
  [.aggregate (globalGroup [.count]) 0, .sort [{col := 0}] 0 none 0, .scan "items"]

private def witnesses : List (String × Graph) :=
  [("expr.in-list", [.join .semi (.eq (.col 0) (.col 1)) 0 1, .values [.number] [[1],[1],[.null],[2]],
      .values [.number] [[1],[1],[.null]]]),
   ("expr.or-to-saop", [.filter (.or (.eq (.col 0) (.lit 1)) (.eq (.col 0) (.lit 2))) 0,
      .values [.number] [[1],[1],[.null],[2]]]),
   ("expr.cse", [.project [double, .col 0, double] 0, .scan "items"]),
   ("scalar.normalize", [.filter (.and (.const true) (.const true)) 0, .scan "items"]),
   ("predicate.empty", [.filter .unknown 0, .scan "items"]),
   ("aggregate.reduce", counted),
   ("agg.factor-product", [.aggregate (globalGroup [.count]) 0,
     .join .inner (.const true) 0 1, .values [.number] [[1],[1],[.null]],
     .values [.number] [[2],[3]]]),
   ("join.reduce", [.join .anti .unknown 0 1, .scan "items", .scan "right"]),
   ("sort.compose", [.sort [] 2 (some 3) 0, .sort [] 1 (some 4) 0, .scan "items"]),
   ("recursive.zero", recursiveFixture 0),
   ("recursive.impossible", recursiveFixture 8),
   ("filter.trivial", [.filter (.const true) 0, .scan "items"]),
   ("materialize.share", [.union true 0 1, .scan "items", .scan "items"]),
   ("filter.swap", [.filter (.const true) 0, .filter (.const false) 0, .scan "items"]),
   ("filter.push", q),
   ("setop.factor-union", [.union true 0 1, .project [double] 1, .project [double] 1,
     .scan "items", .scan "right"])]

private def topicWitnesses : List Witness :=
  [{ id := "join.prune-filtered-right"
     graph := [.join .semi (.eq (.col 0) (.col 1)) 0 1,
       .values [.number] [[1],[1],[2],[.null]], .filter (.gt (.col 1) (.lit 0)) 0, .scan "r"]
     sources := fun _ => some [.number, .number, .number]
     db := fun _ => [[1,1,8],[2,0,9],[.null,2,10]]
     roots := [0,2,0] },
   ShuffleWitness, FlattenWitness, PruneWitness, CycleWitness, LiteralsWitness, SelfWitness,
   ExclusionWitness, CountLimitWitness, InequalityWitness, JoinWidthWitness, OptionalWitness,
   ConstantAntiWitness, UnionReuseWitness, PushExprWitness, EdgeBindWitness, TopFetchWitness]

def allWitnesses : List Witness :=
  (witnesses.map fun (id, graph) => Witness.mk id graph sources db [0]) ++
    relational ++ analytical ++ ordering ++ [generated] ++ sequences ++ recursiveCases ++ reuseCases ++ topicWitnesses

#guard allWitnesses.length == standardRegistry.rules.length
#guard standardRegistry.rules.all fun r => allWitnesses.any (·.id == r.id)
#guard allWitnesses.all checkWitness

#guard Id.run do
  let m : MultiRoot := ⟨counted, [0,1,0]⟩
  let unsorted : DB := fun _ => [[5],[1],[4]]
  let some p := CertifiedPlan.check sources m | return false
  let some r := standardRules.find? (·.id == "aggregate.reduce") | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != m && a.output.dag.eval unsorted == m.eval unsorted

end SummonDB.Tests.ArchitecturePipeline
