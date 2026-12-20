import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggPercentileFusion
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "agg.percentile-fusion")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "requests" then some [.scalar .text, .number] else none

private def data : DB := fun name =>
  if name == "requests" then
    [[.text "a", 10], [.text "a", 20], [.text "b", .null], [.text "b", 40],
     [.text "b", 40], [.text "c", 50]]
  else []

private def key : Expr := .col 0

private def ks : List OrderKey := [{col := 0, dir := .asc}]

private def rankOf : Expr := .col 2

private def input : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
    .sort ks 0 (some 1) 1,
    .sort ks 1 (some 1) 0,
    .scan "requests"], [0, 2, 0]⟩

private def fused : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
    .sort [] 0 (some 1) 1,
    .sort [] 1 (some 1) 0,
    .sort ks 0 none 2,
    .scan "requests"], [0, 3, 1, 1, 0]⟩

private def expected : Table := [[10, 20], [10, 20], [40, 40]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.percentile-fusion"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.percentile-fusion" ∈ standardRegistry.rules.map (·.id) := by decide

private theorem fuseRanks_shape :
    fuseRanks.apply (fun _ => none) (.join .inner (.const true) 0 1) = .keep _ ∧
    fuseRanks.apply (fun _ => none) (.join .inner (.const true) 0 1) = .keep _ := by
  decide

theorem sound :
    "agg.percentile-fusion" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (fuseRanks.apply g n).exec db = n.exec db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db g n
    exact fuseRanks.sound db g n
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == fused else r.plan == input
  let rows := if enabled then expected else expected
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [rows, data "requests", rows] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : fuseRanks.apply (fun _ => none) (.join .inner (.const true) 0 1) =
    .keep (.join .inner (.const true) 0 1) := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"agg.percentile-fusion", ``fuseRanks, ``sound, ``Optimizer.optimize, ``regression,
   "Fused percentile sketches over a shared stable sorted producer with repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggPercentileFusion
