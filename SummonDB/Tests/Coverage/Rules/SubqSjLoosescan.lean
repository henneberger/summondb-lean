import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqSjLoosescan
open DAG Verification Rules.Decorrelation

private def rules : List Rule :=
  [⟨"subq.sj-loosescan", "decorrelation", [.explore], 35,
     fun | .join .semi .. => true | _ => false⟩ looseSemiRule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "lhs" then some [.number, .number] else some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1, 10], [.null, 11], [2, 12], [2, 13], [3, 14]]
  else [[1], [1], [.null], [2]]

private def input : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.project (identityExprs 2) 0,
    .join .inner (.eq (.col 0) (.col 2)) 1 0,
    .union false 1 1,
    .scan "lhs", .scan "rhs"], [0, 3, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.sj-loosescan"] }

private def result (strategy : Strategy) (enabled : Bool) : List Table :=
  if enabled then [[[1, 10], [2, 12], [2, 13]], data "rhs", [[1, 10], [2, 12], [2, 13]]]
  else [[[1, 10], [2, 12], [2, 13]], data "rhs", [[1, 10], [2, 12], [2, 13]]]

theorem registered : "subq.sj-loosescan" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "subq.sj-loosescan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (looseSemiRule.apply m.graph m.graph.length).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    cases m with
    | mk g roots =>
      exact Expansion.sound looseSemiRule db g (g.length - 1) (by simp)
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def rewriteCheck (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == result strategy enabled &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]]

private def dropDupCase : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 2)) 0 1, .scan "lhs",
    .union false 0 0], [0, 1, 0]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step looseSemiRule input == expected ∧
    MultiRoot.step looseSemiRule input |>.validate sources ==
      some [[.number, .number], [.number], [.number, .number]] ∧
    MultiRoot.step looseSemiRule dropDupCase ==
      ⟨[.project (identityExprs 1) 0,
        .join .inner (.eq (.col 0) (.col 1)) 1 0,
        .union false 1 1, .scan "lhs", .union false 1 1], [0, 3, 0]⟩ := by decide

#guard rewriteCheck .exact true
#guard rewriteCheck (.bounded 1) true
#guard rewriteCheck (.hep 1) true
#guard rewriteCheck .exact false

private def nearMiss : MultiRoot :=
  ⟨[.join .semi (.eq (.col 1) (.col 2)) 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

#guard MultiRoot.step looseSemiRule nearMiss == nearMiss

def evidence : Evidence :=
  ⟨"subq.sj-loosescan", ``looseSemiRule, ``sound, ``Optimizer.optimize, ``regression,
   "LooseScan semijoin over shared scans with NULLs, duplicate keys, repeated roots and width gating"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqSjLoosescan
