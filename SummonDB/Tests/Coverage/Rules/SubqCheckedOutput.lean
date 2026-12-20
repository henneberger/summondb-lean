import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqCheckedOutput
open DAG Verification

private def rules := explorationRules.filter (·.id == "decorrelate.unnest")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [5]]
  else [[1], [.null], [4], [5], [7]]

private def input (p : Pred) (fetch : Option Nat) : MultiRoot :=
  ⟨[.correlate .semi p fetch 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def expected (p : Pred) : MultiRoot :=
  ⟨[.join .semi p 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def request (p : Pred) (fetch : Option Nat) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input p fetch, sources, strategy,
    disabled := if enabled then [] else ["decorrelate.unnest"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (correlateDecorrelateRule.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => correlateDecorrelateRule.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def caseData : List (Pred × Option Nat) :=
  [(.eq (.col 0) (.col 2), some 1),
   (.gt (.col 0) (.col 2), some 1),
   (.const true, none),
   (.isNull (.col 2), some 2)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression : caseData.all (fun (p, f) =>
    let out := MultiRoot.step correlateDecorrelateRule (input p f)
    out == expected p &&
    out.validate sources == some [[.number], [.number], [.number]]) = true := by decide

private def check (strategy : Strategy) (enabled : Bool) (p : Pred) (f : Option Nat) : Bool := Id.run do
  let some r := opt.optimize (request p f strategy enabled) | return false
  let plan := if enabled then expected p else input p f
  let baseline := opt.objective (input p f)
  return r.plan == plan &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data == (if enabled then (expected p).eval data else (input p f).eval data) &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

#guard caseData.all fun (p, f) => check .exact true p f
#guard caseData.all fun (p, f) => check (.bounded 1) true p f
#guard caseData.all fun (p, f) => check (.hep 1) true p f
#guard caseData.all fun (p, f) => check .exact false p f

#guard Id.run do
  let some r := opt.optimize (request (.const true) (some 0) .exact true) | return false
  return r.plan == input (.const true) (some 0)

def evidence : Evidence :=
  ⟨"subq.checked-output", ``correlateDecorrelateRule, ``sound, ``Optimizer.optimize, ``regression,
   "Semijoin correlate-to-join rewrite retains the pre-rewrite plan when the rewritten output contract is not accepted"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqCheckedOutput
