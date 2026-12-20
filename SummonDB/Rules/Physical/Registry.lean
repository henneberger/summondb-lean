import SummonDB.Rules.Physical.Shuffle
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Physical.Exchange

namespace SummonDB.DAG

/-- Certified physical-operator rewrite rules (family registry fragment for 00 integration). -/
def physicalRules : List Rule :=
  [.ofExpansion ⟨"physical.exchange", "physical", cleanupPhases, 35,
     fun | .exchange .. | .tableSpool .. => true | _ => false⟩ exchangeElimRule,
   .ofExpansion ⟨"physical.shuffle-union", "physical", [.explore], 36,
     fun | .union .. => true | _ => false⟩ shuffleUnionPullupRule]

def physicalFamily : List Rule :=
  physicalRules ++ [ShuffleTopicRule]

end SummonDB.DAG
