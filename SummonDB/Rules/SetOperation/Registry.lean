import SummonDB.Rules.SetOperation.Join
import SummonDB.Rules.SetOperation.Distribute
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.SetOperation.Simplify

namespace SummonDB.DAG

/-- Candidate set-operation rules ready for coordinator (`00`) registration with witnesses. -/
def setOpCandidateRules : List Rule :=
  [ .ofExpansion ⟨"setop.simplify", "setop", cleanupPhases, 32,
      fun | .union .. | .intersect .. | .minus .. => true | _ => false⟩ setOpSimplifyRule
  , .ofExpansion ⟨"setop.distinct-absorption", "setop", cleanupPhases, 33,
      fun | .union false .. | .intersect false .. | .minus false .. => true | _ => false⟩
      setOpDistinctAbsorptionRule
  , .ofExpansion ⟨"setop.to-filter", "setop", cleanupPhases, 34,
      fun | .intersect true .. => true | _ => false⟩ setOpToFilterRule
  , .ofExpansion ⟨"setop.filter-pushdown", "setop", [.normalize, .explore], 35,
      fun | .filter .. => true | _ => false⟩ filterThroughSetOp.expand
  , .ofExpansion ⟨"setop.join-distribute", "setop", [.explore], 37,
      fun | .join k .. => distributiveJoin k | _ => false⟩ joinDistributeRule
  , .ofExpansion ⟨"setop.union-distinct", "setop", cleanupPhases, 31,
      fun | .union false .. => true | _ => false⟩ unionDistinctRule
  , .ofExpansion ⟨"setop.intersect-except-join", "setop", [.explore], 28,
      fun | .intersect false .. | .minus false .. => true | _ => false⟩ setJoinRule ]

end SummonDB.DAG
