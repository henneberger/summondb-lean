import SummonDB.Rules.Decorrelation.Unnest
import SummonDB.Rules.Decorrelation.Loose
import SummonDB.Rules.Decorrelation.Domain
import SummonDB.Rules.Decorrelation.Strategies
import SummonDB.Rules.Decorrelation.Semi
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Decorrelation.Once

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
     fun | .join .semi .. => true | _ => false⟩ pulloutValues,
   .ofExpansion ⟨"subq.uncorrelated-once", "decorrelation", [.explore], 29,
     fun | .correlate .. => true | _ => false⟩ existsOnceRule,
   .ofExpansion ⟨"subq.magic-decorrelate", "decorrelation", [.explore], 30,
     fun | .correlate .. => true | _ => false⟩ restrictDomainRule,
   .ofExpansion ⟨"subq.corr-in-lateral", "decorrelation", [.explore], 31,
     fun | .correlate .semi .. => true | _ => false⟩ lateralPullup,
   .ofExpansion ⟨"subq.sj-materialization", "decorrelation", [.explore], 32,
     fun | .join .semi .. => true | _ => false⟩ semiMaterialize,
   .ofExpansion ⟨"subq.in-to-exists", "decorrelation", [.explore], 33,
     fun | .join .semi .. => true | _ => false⟩ semiApply,
   .ofExpansion ⟨"subq.delim-elim", "decorrelation", [.explore], 34,
     fun | .join .semi .. | .join .anti .. => true | _ => false⟩ eliminateDomainRule,
   .ofExpansion ⟨"subq.sj-loosescan", "decorrelation", [.explore], 35,
     fun | .join .semi .. => true | _ => false⟩ looseSemiRule]

def decorrelationFamily : List Rule :=
  decorrelationRules ++ [uncollectRule]

end SummonDB.Rules.Decorrelation
