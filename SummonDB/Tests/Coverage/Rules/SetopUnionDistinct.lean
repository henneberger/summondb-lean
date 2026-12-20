import SummonDB.Optimizer
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopUnionDistinct
open DAG Verification

private def rules := setOpCandidateRules.filter (·.id == "setop.union-distinct")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def separate : MultiRoot :=
  ⟨[.union false 0 1, .values [.number] [[1], [2], [.null]],
    .values [.number] [[4], [5]]], [0]⟩

private def overlap : MultiRoot :=
  ⟨[.union false 0 1, .values [.number] [[1], [1]],
    .values [.number] [[1], [2]]], [0]⟩

private def nullOverlap : MultiRoot :=
  ⟨[.union false 0 1, .values [.number] [[1], [.null]],
    .values [.number] [[.null]]], [0]⟩

private def data : DB := fun _ => []

private def request (p : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := p, sources, strategy,
    disabled := if enabled then [] else ["setop.union-distinct"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.union-distinct" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.union-distinct" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((unionDistinctRule.toPass "setop.union-distinct").run m).eval db = m.eval db) ∧
    ∀ (p : MultiRoot) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request p strategy true)),
      db.Conforms (request p strategy true).sources →
      r.execute db backend = p.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (unionDistinctRule.toPass "setop.union-distinct").preserves db m, ?_⟩
  intro p strategy db backend r hd
  refine ⟨r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    separate.validate sources = some [[.number]] ∧
    overlap.validate sources = some [[.number]] ∧
    nullOverlap.validate sources = some [[.number]] := by
  decide

private def check (p : MultiRoot) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request p strategy enabled) | return false
  let baseline := opt.objective p
  return r.execute data == p.eval data &&
    r.plan.validate sources == some [[.number]] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

#guard check separate .exact true
#guard check separate (.bounded 1) true
#guard check separate (.hep 1) true
#guard check separate .exact false
#guard check overlap .exact true
#guard check nullOverlap .exact true

def evidence : Evidence :=
  ⟨"setop.union-distinct", ``unionDistinctRule, ``sound, ``Optimizer.optimize, ``regression,
   "UNION DISTINCT to UNION ALL for disjoint unique branches, with NULL and duplicate overlap refusals"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopUnionDistinct
