import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprRedundantPred
open DAG Verification

/-- The production rule id is not present in the standard registry under this spelling. -/
def evidence : Evidence :=
  ⟨"expr.redundant-pred", ``Pred.dropRedundant, ``Pred.dropRedundant_test, ``Optimizer.optimize, ``
      Pred.dropRedundant_test,
   "Redundant predicate removal on duplicate conjuncts is implemented by Pred.dropRedundant; no
   verified production registration id was found for this topic"⟩

end SummonDB.Tests.Coverage.ExprRedundantPred
