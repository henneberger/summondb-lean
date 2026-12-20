import SummonDB.Rules.Join.CandidateRegistry
import SummonDB.Rules.Join.Spool
import SummonDB.Rules.Join.Temporal
import SummonDB.Rules.Join.Self
import SummonDB.Rules.JoinOrder.Strategies
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Join.Reduce

namespace SummonDB.DAG

def joinRules : List Rule :=
  [.ofExpansion ⟨"join.reduce", "join", cleanupPhases, 30,
     fun | .join .. => true | _ => false⟩ joinReduceRule]

def joinFamilyWith (ordering : List Rule) : List Rule :=
  joinRules ++
    joinCandidateRules ++
    joinOrderCandidateRules ++
    ordering ++
    [cteFilterRule, temporalRule, SelfTopicRule]

def joinFamily := joinFamilyWith orderStrategyRules

end SummonDB.DAG
