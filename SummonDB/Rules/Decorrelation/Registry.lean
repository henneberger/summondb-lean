import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Decorrelation.Eliminate

namespace SummonDB.Rules.Decorrelation
open SummonDB.DAG

/-- Certified decorrelation family registry fragment for Coordinator 00 integration. -/
def decorrelationRules : List Rule :=
  [.ofExpansion ⟨"decorrelate.unnest", "decorrelation", [.normalize, .explore], 25,
     fun | .correlate .. => true | _ => false⟩ correlateDecorrelateRule]

end SummonDB.Rules.Decorrelation
