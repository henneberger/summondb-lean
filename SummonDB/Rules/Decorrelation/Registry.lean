import SummonDB.Rules.Decorrelation.Semi
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Decorrelation.Exists

namespace SummonDB.Rules.Decorrelation
open SummonDB.DAG

/-- Certified decorrelation family registry fragment for Coordinator 00 integration. -/
def decorrelationRules : List Rule :=
  [.ofExpansion ⟨"decorrelate.unnest", "decorrelation", [.normalize, .explore], 25,
     fun | .correlate .. => true | _ => false⟩ correlateDecorrelateRule,
   .ofExpansion ⟨"subq.exists-limit", "decorrelation", [.explore], 26,
     fun | .join .. | .correlate .. => true | _ => false⟩ existsLimit,
   .ofExpansion ⟨"subq.count-gt-zero-to-exists", "decorrelation", [.explore], 27,
     fun | .join .semi .. => true | _ => false⟩ countToExists,
   .ofExpansion ⟨"subq.sj-table-pullout", "decorrelation", [.explore], 28,
     fun | .join .semi .. => true | _ => false⟩ pulloutValues]

end SummonDB.Rules.Decorrelation
