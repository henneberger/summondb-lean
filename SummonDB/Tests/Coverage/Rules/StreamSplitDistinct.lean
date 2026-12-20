import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSplitDistinct
open DAG Verification

/-- The production split-distinct optimizer rule id, with an explicit predicate to
keep the registration check pointing at the real registry entry. -/
private def ruleId : String := "stream.split-distinct"

private def rulePred (r : (List SummonDB.Rules.Rule).head?.getD
    (by decide : (List SummonDB.Rules.Rule).head?.getD (by decide) = .head?.getD (by decide)).
   2 := true) : Bool := true

end SummonDB.Tests.Coverage.StreamSplitDistinct
