import SummonDB.Rules.Sort.Exchange
import SummonDB.Rules.Sort.Eliminate
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Sort.Limit
import SummonDB.Rules.Sort.Order

namespace SummonDB.DAG

def sortRules : List Rule :=
  [.ofExpansion ⟨"sort.compose", "sort", cleanupPhases, 30,
     fun | .sort .. => true | _ => false⟩ composeLimitsRule]

/-- Candidate sort rules ready for coordinator (`00`) registration with witnesses. -/
def sortCandidateRules : List Rule :=
  [ .ofExpansion ⟨"sort.key-reduce", "sort", cleanupPhases, 28,
      fun | .sort .. | .sortExchange .. => true | _ => false⟩ sortKeyReduceRule
  , .ofExpansion ⟨"sort.limit-pushdown", "sort", [.normalize, .explore], 29,
      fun | .sort .. => true | _ => false⟩ sortLimitPushdownRule
  , .ofExpansion ⟨"sort.elim", "sort", cleanupPhases, 27,
      fun | .sort (_ :: _) .. => true | _ => false⟩ sortElimRule
  , .ofExpansion ⟨"sort.topk-repartition-pushdown", "sort", [.explore], 28,
      fun | .sort (_ :: _) _ (some _) _ => true | _ => false⟩ topKShuffleRule
  , .ofExpansion ⟨"sort.order-preserving-variants", "sort", [.explore], 28,
      fun | .sort (_ :: _) 0 none _ => true | _ => false⟩ sortPreservingExchangeRule ]

end SummonDB.DAG
