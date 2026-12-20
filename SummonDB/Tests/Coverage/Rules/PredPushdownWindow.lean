import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownWindow

open DAG Verification

private def p : Pred := .eq (.col 0) (.lit Cell.null)
private def src : Schemas := fun _ => some [.number]

#eval (MultiRoot.validate src (⟨[.filter p 0, .values [.number] [[1]]], [0]⟩ : MultiRoot))

end SummonDB.Tests.Coverage.PredPushdownWindow
