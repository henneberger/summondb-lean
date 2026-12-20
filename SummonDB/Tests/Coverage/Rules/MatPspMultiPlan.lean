import SummonDB.Optimizer

namespace SummonDB.Tests.Coverage.MatPspMultiPlan
open DAG

private def sources : Schemas := fun _ => some [.number]

private def parameterQuery : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit (Cell.num 7))) 0, .scan "orders"], [0, 0]⟩

private def db : DB := fun _ => [[7], [.null], [7], [7], [9], [9]]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create []).get (by decide) }

theorem evaluate_parameter_query :
    parameterQuery.eval db = [[[7], [7], [7]], [[7], [7], [7]]] := by decide

#guard parameterQuery.eval db == [[[7], [7], [7]], [[7], [7], [7]]]

end SummonDB.Tests.Coverage.MatPspMultiPlan
