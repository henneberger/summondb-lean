import SummonDB.Rules.SetOperation.Factor
import SummonDB.Rules.SetOperation.Flatten
import SummonDB.Rules.SetOperation.Join
import SummonDB.Rules.SetOperation.Distribute
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.SetOperation.Simplify

namespace SummonDB.DAG

/-- Consume both UNION ALL inputs directly and only concatenate surviving rows. -/
def streamUnionCalc : Expansion where
  apply g n := match n with
    | .calc p es i => match prior g i with
      | .union true a b =>
        ⟨[.union true 0 1, .calc p es (a+1), .calc p es b],0⟩
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next p es i =>
      split
      · next a b hi =>
        simp only [Node.exec, ← prior_exec db g i, hi, setRows, ↓reduceIte,
          List.filter_append, List.map_append]
        rfl
      · rfl
    · rfl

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
      fun | .intersect false .. | .minus false .. => true | _ => false⟩ setJoinRule
  , .ofExpansion ⟨"setop.union-streaming", "setop", [.explore], 30,
      fun | .calc .. => true | _ => false⟩ streamUnionCalc ]

def setOperationFamily : List Rule :=
  setOpCandidateRules ++ [factorUnionAlternative, FlattenTopicRule]

end SummonDB.DAG
