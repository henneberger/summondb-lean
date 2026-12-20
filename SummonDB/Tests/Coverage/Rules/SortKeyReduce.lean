import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortKeyReduce
open DAG Verification

private def rules := sortCandidateRules.filter (·.id == "sort.key-reduce")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]
private def data : DB := fun name =>
  if name == "items" then [[2, 1], [.null, 1], [1, 1], [1, 1], [2, 0]] else []

private def input : MultiRoot :=
  ⟨[.scan "items", .sort [{ col := 0 }, { col := 1 }, { col := 0 }] 0 none 0], [1, 0]⟩

private def expected : MultiRoot :=
  ⟨[.scan "items", .sort [{ col := 0 }, { col := 1 }] 0 none 0], [1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["sort.key-reduce"] }

theorem registered : "sort.key-reduce" ∈ sortCandidateRules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "sort.key-reduce" ∈ sortCandidateRules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((sortKeyReduceRule.toPass "sort.key-reduce").run m) = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact (Expansion.toPass sortKeyReduceRule "sort.key-reduce").preserves db m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    let m : MultiRoot := ⟨[.sort [{ col := 0 }, { col := 1 }, { col := 0 }] 0 none 0, .scan "items"], [0, 1]⟩
    let out := MultiRoot.step (sortKeyReduceRule.toPass "sort.key-reduce") m
    out = ⟨[.sort [{ col := 0 }, { col := 1 }] 0 none 0, .scan "items"], [0, 1]⟩ ∧
    out.validate sources = some [[.number, .number], [.number, .number]] := by
  decide

def evidence : Evidence :=
  ⟨"sort.key-reduce", ``sortKeyReduceRule, ``sound, ``Optimizer.optimize, ``regression,
   "Duplicate sort key removal over sort nodes with shared scan and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortKeyReduce
