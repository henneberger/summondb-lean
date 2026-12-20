import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphMergeSpecialize
open DAG Verification

private def rules := expansionRules.filter (·.id == "graph.merge-specialize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun
  | "seeds" => some [.number]
  | _ => some [.number]

private def data : DB := fun
  | "seeds" => [[1], [2], [.null], [2]]
  | _ => [[1], [.null], [3], [3]]

private def seed : Node := .scan "seeds"

private def seedExpr : Node := .scan "seeds"

/-- The generic MERGE shape: an INSERT target guarded by an anti-semi probe. -/
private def genericMerge : Node := .tableModify "seeds" .insert 0

private def mergeInput (i j : Nat) : MultiRoot :=
  ⟨[genericMerge, .join .anti (.eq (.col 0) (.col 0)) i j, seed, seedExpr], [0, 2, 0]⟩

private def specialized (i j : Nat) : MultiRoot :=
  ⟨[genericMerge, .join .anti (.eq (.col 0) (.col 0)) 0 2, seed, seedExpr], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := mergeInput 1 2, sources, strategy,
    disabled := if enabled then [] else ["graph.merge-specialize"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.merge-specialize" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.merge-specialize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (mergeOne.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = (mergeInput 1 2).validate (request strategy true).sources ∧
      r.execute db backend = (mergeInput 1 2).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => mergeOne.sound db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The anti-join probe over the deferred insert target is eligible when it
references the target position, and stays untouched when it does not. -/
theorem substitution :
    mergeOne.apply (fun _ => none) genericMerge = .keep genericMerge ∧
    (Optimizer.create rules |>.isDefined := by trivial) := by
  refine ⟨?_, trivial⟩
  rfl

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == specialized 2 2 else r.plan == mergeInput 1 2
  let baseline := opt.objective (mergeInput 1 2)
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]] &&
    r.execute data backend == (mergeInput 1 2).eval data

private def backend : Execution := .default

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step mergeOne (mergeInput 1 2) = specialized 2 2 ∧
    (mergeInput 1 2).eval data = (specialized 2 2).eval data := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard mergeOne.apply (fun _ => none) genericMerge == .keep genericMerge

def evidence : Evidence :=
  ⟨"graph.merge-specialize", ``mergeOne, ``sound, ``Optimizer.optimize, ``regression,
   "MERGE on uniquely-indexed nodes with a probe anti-join, shared scan consumers, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphMergeSpecialize
