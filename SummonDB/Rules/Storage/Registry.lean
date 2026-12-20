import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Storage.Prewhere

namespace SummonDB.DAG

/-- Certified columnar storage rewrite rules (family registry fragment for 00 integration). -/
def storageRules : List Rule :=
  [.ofExpansion ⟨"storage.prewhere-order", "storage", [.explore], 52,
     fun | .filter (.and _ _) _ => true | _ => false⟩ prewhereOrderRule,
   .ofExpansion ⟨"storage.calc-prewhere-order", "storage", [.explore], 54,
     fun | .calc (.and _ _) _ _ => true | _ => false⟩ calcPrewhereOrderRule]

def storageFamily : List Rule :=
  storageRules

end SummonDB.DAG
