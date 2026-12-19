import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Sort.Limit

namespace SummonDB.DAG

def sortRules : List Rule :=
  [.ofExpansion ⟨"sort.compose", "sort", cleanupPhases, 30,
     fun | .sort .. => true | _ => false⟩ composeLimitsRule]

end SummonDB.DAG
