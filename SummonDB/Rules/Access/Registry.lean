import SummonDB.Rules.Access.Interleaved
import SummonDB.Rules.Access.Exclusion
import SummonDB.Rules.Access.TopFetch
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Access.ValuesFilter
import SummonDB.Rules.Access.Frozen

namespace SummonDB.DAG

/-- Certified access-path rewrite rules (family registry fragment for 00 integration). -/
def accessRules : List Rule :=
  [.ofExpansion ⟨"access.values-filter", "access", cleanupPhases, 37,
     fun | .filter .. => true | _ => false⟩ valuesFilterFoldRule,
   .ofExpansion ⟨"access.prewhere-split", "access", [.explore], 38,
     fun | .filter (.and _ _) _ => true | _ => false⟩ prewhereSplitRule]

def accessFamily : List Rule :=
  accessRules ++ [interleavedRule, ExclusionTopicRule, TopFetchTopicRule, valuesJoinSpecializeRule]

end SummonDB.DAG
