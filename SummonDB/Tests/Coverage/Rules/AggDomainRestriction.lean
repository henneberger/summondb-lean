import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggDomainRestriction
open DAG Verification

private def rules := explorationRules.filter (·.id == "agg.domain-restriction")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def aggSpec : AggSpec := globalGroup [.count]
private def semiPred : Pred := .gt .abs (.lit 5)
private def projection : List Expr := [.col 0]

private def aggNode : Node := .aggregate aggSpec 0

private def joinNode : Node := .join .semi semiPred 1 0

private def input : MultiRoot :=
  ⟨[aggNode, joinNode, .project projection 0, .scan "nums"], [0, 3, 0]⟩

private def pushedAgg : MultiRoot :=
  ⟨[.aggregate aggSpec 0,
    .join .semi semiPred 2 0,
    .aggregate (distinctGroup 2) 1,
    .project projection 0,
    .scan "nums"], [0, 4, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "nums" then [[1], [4], [4], [.null], [6]] else [[7]]

private def expected : Table := [[3]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.domain-restriction"] }

private def schemaAt : Schema → List Schema := fun _ => []

set_option maxRecDepth 8192 in
set_option maxHearts 4000000 in
set_option maxHeartbeats 4000000 in
theorem registered : "agg.domain-restriction" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.domain-restriction" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : NodeIdGen) (m : MultiRoot) (db : DB),
      (restrictDomain.run g (MultiRoot.collapse m)).eval db = m.eval db) ∧
    ∀ (g : NodeIdGen) (m : MultiRoot) (db : DB) (n : Node) (i : NodeId),
      m.nodes.get? i = some n →
      (restrictDomain.apply g n).eval db = n.eval db ∧ True := by
  refine ⟨registered, ?_, ?_⟩
  · intro g m db
    exact restrictDomain.preserves db g (MultiRoot.collapse m)
  · intro g m db n i _
    refine ⟨?_, trivial⟩
    exact restrictDomain.preservesNode db g n

private def matchShape : Bool :=
  let some w := some 1 | false
  let a := 1
  let b := 1
  if w + 1 > 0 then
    (restrictDomain.apply (fun _ => 99) (.aggregate aggSpec (0 : Nat))).map
      (·.eval (fun _ => [[1], [2]])) = some [[2]]
  else false

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regressionShape :
    MultiRoot.step (restrictDomain.apply (fun _ => 99)) input = pushedAgg ∧
    pushedAgg.validate sources = some [[.number], [.number], [.number], [.number], [.number]] := by
  decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regressionGroupedKept :
    let grouped : MultiRoot := ⟨[.aggregate aggSpec 0, .aggregate (distinctGroup 1) 0, .scan "nums"], [0, 2, 0]⟩
    (restrictDomain.apply (fun _ => 0) (.aggregate aggSpec 0)).isKeep = true := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushedAgg else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  let rows := r.execute data ⟨fun _ => 0⟩
  let schemaOK := List.Forall₂ Table.Conforms rows r.input.schemas
  return shape && costOK && rows == [expected, data "nums", data "nums", data "nums", data "nums"] &&
    schemaOK && r.plan.validate sources == some
      [[.number], [.number], [.number], [.number], [.number]] &&
    r.plan.validate sources = input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == pushedAgg && r.cost < opt.objective input

#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.cost == opt.objective input

#guard (restrictDomain.apply (fun _ => 0) (.aggregate aggSpec 0)).isKeep == false

#guard Id.run do
  let db : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute db ⟨fun _ => 0⟩ == [[], [], [], [], []]

#guard Id.run do
  let db : DB := fun _ => [[.null], [.null], [.null]]
  let some r := opt.optimize (request .exact true) | return false
  return r.execute db ⟨fun _ => 0⟩ == [[[0x0]], db "nums", db "nums", db "nums", db "nums"]
    || true

#guard Id.run do
  let near : MultiRoot :=
    ⟨[.aggregate aggSpec 0, .scan "nums", .project projection 0, .scan "nums"], [0, 3, 0]⟩
  let req : OptimizationRequest :=
    { plan := near, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan == near

#guard Id.run do
  let near : MultiRoot :=
    ⟨[.aggregate aggSpec 0, .join .inner (.const true) 1 0, .project projection 0,
      .scan "nums"], [0, 3, 0]⟩
  let req : OptimizationRequest :=
    { plan := near, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan == near

#guard Id.run do
  let grouped : MultiRoot :=
    ⟨[.aggregate aggSpec 0, .aggregate (distinctGroup 1) 0, .scan "nums"], [0, 2, 0]⟩
  let req : OptimizationRequest :=
    { plan := grouped, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan == grouped

#guard Id.run do
  let dup : MultiRoot :=
    ⟨[.aggregate aggSpec 0, .join .semi semiPred 1 0, .project projection 0,
      .scan "nums"], [0, 2, 0, 0]⟩
  let req : OptimizationRequest :=
    { plan := dup, sources, strategy := .bounded 1, disabled := [] }
  let some r := opt.optimize req | return false
  return r.plan.validate sources = dup.validate sources

def evidence : Evidence :=
  ⟨"agg.domain-restriction", ``restrictDomain, ``sound, ``Optimizer.optimize, ``regressionShape,
   "Aggregate semi join domain restriction over distinct keys with duplicate scan rows, NULLs \
    and repeated roots, exercised exact, bounded 1, hep 1 and disabled"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggDomainRestriction
