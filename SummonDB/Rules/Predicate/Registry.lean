import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Predicate.Normalize
import SummonDB.Rules.Predicate.TypedEmpty
import SummonDB.Rules.Expression.Simplify
import SummonDB.Rules.Predicate.PushDown
import SummonDB.Rules.Predicate.Reorder
import SummonDB.Rules.Predicate.Trivial

namespace SummonDB.DAG

def normalizationRules : List Rule :=
  [.ofPass ⟨"scalar.normalize", "scalar", cleanupPhases, 10, fun _ => true⟩
    (fun _ => scalarNormalize),
   ⟨⟨"predicate.empty", "predicate", cleanupPhases, 20, isEmptyNode⟩, typedEmptyAlternatives⟩]

def filterRules : List Rule :=
  [.ofExpansion ⟨"filter.trivial", "predicate", cleanupPhases, 40,
     fun | .filter .. => true | _ => false⟩ trivialRule]

def explorationRules : List Rule :=
  [.ofPass ⟨"filter.swap", "predicate", [.explore], 10,
     fun | .filter .. => true | _ => false⟩ (fun _ => swapFilters),
   .ofExpansion ⟨"filter.push", "predicate", [.explore], 20,
     fun | .filter .. => true | _ => false⟩ pushDownRule]

end SummonDB.DAG
