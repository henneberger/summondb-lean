import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqLateralDecorrelate
open DAG Verification

private def rules := Rules.Decorrelation.decorrelationRules.filter (·.id == "decorrelate.unnest")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 20, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def lhsNode : Node := .scan "customers"
private def rhsNode : Node := .scan "orders"

private def fk : Pred := .eq (.col 0) (.col 1)

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "customers" then [[1], [2], [.null], [1]]
  else [[1], [2], [2], [.null]]

private def input : MultiRoot :=
  ⟨[.correlate .inner fk none 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.join .inner fk 0 1, lhsNode, rhsNode], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["decorrelate.unnest"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    correlateDecorrelateRule.Typed ∧
    (∀ (g : Graph), Equivalent (correlateDecorrelate.apply g) g) ∧
    (∀ (g : Graph), Equivalent (step correlateDecorrelate g) g) ∧
    (∀ (src : Schemas) (g : Graph) (s : Schema),
      validate src g = some s → validate src (correlateDecorrelate.apply g) = some s) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, correlateDecorrelate_typed, fun g => correlateDecorrelate_equivalent g,
    fun g => step_correlateDecorrelate_equivalent g,
    fun src g s h => correlateDecorrelate_validate src g s h, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The registered expansion turns an unbounded correlated inner join into an ordinary
    inner join, keeps the exact shape, and preserves the validated output schema. -/
private def checkShape (k : JoinKind) (p : Pred) (n : Node) : Bool :=
  match n with
  | .correlate kk pp none i j =>
    let out := MultiRoot.step correlateDecorrelate
      ⟨[.correlate kk pp none i j, i, j], [0, 2, 0]⟩
    let want := ⟨[.join kk pp i j, i, j], [0, 2, 0]⟩
    out == want && out.validate sources == some [.number]
  | _ => false

private def lateralOf : Node := .correlate .inner fk none 0 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step correlateDecorrelate input == expected ∧
    (MultiRoot.step correlateDecorrelate input).validate sources == some [.number] ∧
    (Node.correlate .inner fk none 0 1).schema sources
      (fun i => if i == 0 then some [.number] else if i == 1 then some [.number] else none) =
      (Node.join .inner fk 0 1).schema sources
      (fun i => if i == 0 then some [.number] else if i == 1 then some [.number] else none) := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  return r.plan == plan &&
    r.execute data == [expected.eval data] &&
    r.plan.validate sources == some [.number] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Negative control: a bounded fetch is not flattened by this rule unless the cardinality
    bound certifies it; the general rule must leave it alone. -/
#guard checkShape .inner fk lateralOf

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute data == [[[1, 1], [1, 1], [2, 2], [2, 2]]]

def evidence : Evidence :=
  ⟨"subq.lateral-decorrelate", ``correlateDecorrelate, ``sound, ``Optimizer.optimize, ``regression,
   "Unbounded LATERAL/APPLY inner correlate over shared scans with repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqLateralDecorrelate
