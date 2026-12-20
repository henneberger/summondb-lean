import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Aggregate.Reduce
import SummonDB.Rules.Aggregate.Simplify

namespace SummonDB.DAG

def aggregateRules : List Rule :=
  [.ofExpansion ⟨"aggregate.reduce", "aggregate", cleanupPhases, 25,
     fun | .aggregate spec _ => spec.isGlobal | _ => false⟩ aggregateReduceRule]

/-- Candidate aggregate rules ready for coordinator (`00`) registration with witnesses. -/
def aggregateCandidateRules : List Rule :=
  [ .ofExpansion ⟨"aggregate.call-simplify", "aggregate", cleanupPhases, 22,
      fun | .aggregate _ _ => true | _ => false⟩ aggCallSimplifyRule
  , .ofExpansion ⟨"aggregate.reuse", "aggregate", cleanupPhases, 23,
      fun | .aggregate spec _ => spec.calls.eraseDups.length < spec.calls.length | _ => false⟩
      aggReuseRule
  , .ofExpansion ⟨"aggregate.const-keys", "aggregate", cleanupPhases, 24,
      fun | .aggregate spec _ => spec.hasEliminableConstKey | _ => false⟩ aggConstKeyRule
  , .ofExpansion ⟨"aggregate.union-pushdown", "aggregate", [.explore], 26,
      fun | .aggregate spec _ => spec.pushableThroughUnionAll | _ => false⟩ aggUnionPushdownRule ]

end SummonDB.DAG
