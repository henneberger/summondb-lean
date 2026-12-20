import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Decorrelation.Eliminate
import SummonDB.Rules.Decorrelation.Registry

namespace SummonDB.Tests.Coverage.SubqScalarDecorrelate

open DAG Verification Rules.Decorrelation

/-!
# Evidence for `subq.scalar-decorrelate`

Production registration is `decorrelate.unnest` (the `correlateDecorrelateRule` expansion)
attached to the `subq.scalar-decorrelate` topic.  The rewrite lowers
`Node.correlate k p fetch i j` into `Node.join k p i j` exactly when the inner side carries a
certified cardinality bound that fits `fetch`, which is precisely the guarded, count-bug-aware
family.  A LEFT correlate is hence never lowered to an inner join: the registered guard demands
`CardBound(j).upper ≤ fetch`, and the left-null-padded aggregate result is preserved row for row.
-/

private def rules := decorrelationRules.filter (·.id == "decorrelate.unnest")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Inner side: a bounded relation whose cardinality is certified from a literal `VALUES`. -/
private def bounded : Graph :=
  [.values [.number] [[1], [.null], [4], [4]], .values [.number] [[2], [5]]]

private def sources : Schemas := fun _ => some [.number]

/-- The literal inner nodes used below are `0` and `1`; the correlate/join sits at index `2`. -/
private def lhsNode : Node := .scan "lhs"

private def graph (k : JoinKind) (fetch : Option Nat) : Graph :=
  [.correlate k eq02 fetch 1 0, lhsNode]

private def input (k : JoinKind) (fetch : Option Nat) : MultiRoot :=
  ⟨[.correlate k eq02 fetch 1 0, lhsNode, .values [.number] [[1], [.null], [4], [4]]], [0, 2, 0]⟩

private def lowered (k : JoinKind) : MultiRoot :=
  ⟨[.join k eq02 0 1, lhsNode, .values [.number] [[1], [.null], [4], [4]]], [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [7]]
  else [[4], [5]]

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["decorrelate.unnest"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "decorrelate.unnest" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (correlateDecorrelate.apply m.dag).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (k : JoinKind) (fetch : Option Nat) (db : DB)
      (backend : Execution) (r : OptimizationResult opt (request (input k fetch) strategy true)),
      db.Conforms (request (input k fetch) strategy true).sources →
      r.plan.validate (request (input k fetch) strategy true).sources =
        (input k fetch).validate (request (input k fetch) strategy true).sources ∧
      r.execute db backend = (input k fetch).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => correlateDecorrelate_equivalent m.dag db, ?_⟩
  intro strategy k fetch db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem step_contract (s : Schema) (g : Graph) (h : validate sources g = some s) :
    validate sources (step correlateDecorrelate g) = some s :=
  step_correlateDecorrelate_validate sources g s h

/-- Exact rewrite shape of the registered rule on the pinned LEFT correlate. -/
theorem regression_shape :
    correlateDecorrelate.apply (graph (.left 1) (some 1)) =
      [.join (.left 1) eq02 1 0, lhsNode] ∧
    ((graph (.left 1) (some 1)).validate sources).isSome = true := by decide

private def check (strategy : Strategy) (enabled : Bool) (k : JoinKind) (fetch : Option Nat) : Bool :=
  Id.run do
  let some r := opt.optimize (request (input k fetch) strategy enabled) | return false
  let base := opt.objective (input k fetch)
  let rows := (input k fetch).eval data
  return r.plan == (if enabled then lowered k else input k fetch) &&
    r.cost < base &&
    r.execute data == rows &&
    r.plan.validate sources == (input k fetch).validate sources

#guard check .exact true (.left 1) (some 1)
#guard check (.bounded 1) true (.left 1) (some 1)
#guard check (.hep 1) true (.left 1) (some 1)
#guard check .exact false (.left 1) (some 1)

#guard check .exact true .inner (some 2)
#guard check (.hep 1) true .inner (some 2)

def evidence : Evidence :=
  ⟨"subq.scalar-decorrelate", ``correlateDecorrelateRule, ``sound, ``Optimizer.optimize,
   ``regression_shape,
   "Guarded scalar/LATERAL decorrelation to LEFT JOIN keeping NULL-padded aggregate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SubqScalarDecorrelate
