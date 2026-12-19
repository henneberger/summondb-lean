import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Materialization.Share

namespace SummonDB.DAG

def sharingRules : List Rule :=
  [.ofExpansion ⟨"materialize.share", "materialization", cleanupPhases, 50,
     fun _ => true⟩ shareRule]

end SummonDB.DAG
