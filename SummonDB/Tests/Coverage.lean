import SummonDB.Tests.Rules.Join.Acceptance
import SummonDB.Verification.Coverage
import SummonDB.Tests.CheckedSearch
import SummonDB.Tests.Fixtures

namespace SummonDB.Tests
open Verification DAG

theorem projectRegression : step pushDown q = pushed := by decide

private def opt : Optimizer :=
  { stats := {rows := fun _ => 100, selectivity := fun _ => 1000}, passes := [pushDown] }

#guard opt.checked (fun _ => some [.number]) q == some pushed
#guard opt.checked (fun _ => some [.number]) q (some 1) == some pushed

theorem projectionSound (db : DB) (g : Graph) :
    eval db (step pushDown g) = eval db g := step_sound _ _ _

private def evidence : List Evidence :=
  [⟨"pred.pushdown-project", ``filterThroughProject, ``projectionSound, ``schedule,
    ``projectRegression, "Projection substitution into calc for the closed expression language"⟩,
   ⟨"join.empty-prune", ``joinReduceRule, ``step_joinReduce_sound, ``structuralRule,
    ``Rules.Join.Acceptance.antiUnknownRegression,
    "Constant false and unknown conditions for inner, semi and anti joins"⟩]

run_cmd do
  let env ← Lean.getEnv
  if let .error msg := audit env evidence then throwError msg
  if (audit env (evidence ++ evidence)).isOk then throwError "Duplicate evidence accepted"
  for e in evidence do
    if (audit env [{ e with proof := e.implementation }]).isOk then
      throwError "Non-theorem evidence accepted"

end SummonDB.Tests
