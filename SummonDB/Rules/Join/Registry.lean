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

def joinFamily : List Rule :=
  joinRules ++
    joinCandidateRules ++
    joinOrderCandidateRules ++
    orderStrategyRules ++
    [cteFilterRule, temporalRule, SelfTopicRule]

end SummonDB.DAG
