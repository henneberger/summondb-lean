import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Join.Reduce

namespace SummonDB.DAG

def joinRules : List Rule :=
  [.ofExpansion ⟨"join.reduce", "join", cleanupPhases, 30,
     fun | .join .. => true | _ => false⟩ joinReduceRule]

end SummonDB.DAG
