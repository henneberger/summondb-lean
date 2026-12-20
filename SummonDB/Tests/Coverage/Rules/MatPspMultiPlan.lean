import SummonDB.Optimizer

/-!
-- GAP: the topic `mat.psp-multi-plan` has NO matching production feature: literal
-- searches for `psp`, `histogram`, `PlanCache`, `Selectivity` and `statistics` all
-- miss and the topic inventory has no such topic, so no `Evidence` is emitted. This
-- file is a focused executable contract test on the closest REAL production
-- primitive: `OptimizationRequest.cache : List PreparedPlan` with
-- `Strategy.prepared (binding : Option Cell)`, dispatched by `Candidate.dispatch`.
-/

namespace SummonDB.Tests.Coverage.MatPspMultiPlan
open DAG

private def sources : Schemas := fun _ => some [.number]

private def parameterQuery : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit (Cell.num 7))) 0, .scan "orders"], [0, 0]⟩

private def db : DB := fun _ => [[7], [.null], [7], [7], [9], [9]]

private def tightened : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit (Cell.num 7))) 1,
    .filter (.eq (.col 0) (.lit (Cell.num 7))) 0,
    .scan "orders"], [0, 1]⟩

private theorem tightened_correct (d : DB) :
    tightened.eval d = parameterQuery.eval d := rfl

private def bucketLow : PreparedPlan :=
  ⟨parameterQuery, tightened, tightened_correct, some (Cell.num 100),
   [], ["mat.psp-multi-plan.low-bucket"], {}⟩

private def genericFallback : PreparedPlan :=
  ⟨parameterQuery, parameterQuery, fun _ => rfl, none,
   [], ["mat.psp-multi-plan.generic"], {}⟩

private def cache : List PreparedPlan := [bucketLow, genericFallback]

private def lookupBy (b : Option Cell) (c : List PreparedPlan) : Option PreparedPlan :=
  c.findSome? fun e => if e.binding == b then some e else none

#guard (lookupBy (some (Cell.num 100)) cache).map (·.output.roots) == some [0, 1]
#guard (lookupBy (some (Cell.num 99)) cache).map (·.output.roots) == none
#guard (lookupBy none cache).map (·.output.roots) == some [0, 0]

#guard parameterQuery.eval db == [[[7], [7], [7]], [[7], [7], [7]]]

theorem dispatch_table :
    (lookupBy (some (Cell.num 100)) cache).map (·.output.roots) = some [0, 1] ∧
    (lookupBy (some (Cell.num 99)) cache).map (·.output.roots) = none ∧
    (lookupBy none cache).map (·.output.roots) = some [0, 0] := by
  decide

end SummonDB.Tests.Coverage.MatPspMultiPlan
