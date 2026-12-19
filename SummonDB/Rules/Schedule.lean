import SummonDB.Rewrite.Scheduling.HEP
import SummonDB.Rules.Predicate.Normalize
import SummonDB.Rules.Predicate.TypedEmpty
import SummonDB.Rules.Aggregate.Reduce
import SummonDB.Rules.Graph.Reachability
import SummonDB.Rules.Recursion.ZeroLimit
import SummonDB.Rules.Sort.Limit
import SummonDB.Rules.Join.Reduce
import SummonDB.Rules.Expression.Simplify
import SummonDB.Rules.Materialization.Share
import SummonDB.Rules.Predicate.PushDown
import SummonDB.Rules.Predicate.Reorder
import SummonDB.Rules.Predicate.Trivial

namespace SummonDB.DAG

private def cleanupPhases : List Phase := [.normalize, .cleanup]

def standardRules : List Rule :=
  [.ofPass ⟨"scalar.normalize", "scalar", cleanupPhases, 10, fun _ => true⟩
    (fun _ => scalarNormalize),
   ⟨⟨"predicate.empty", "predicate", cleanupPhases, 20, isEmptyNode⟩, typedEmptyAlternatives⟩,
   .ofExpansion ⟨"aggregate.reduce", "aggregate", cleanupPhases, 25,
     fun | .aggregate spec _ => spec.isGlobal | _ => false⟩ aggregateReduceRule,
   .ofExpansion ⟨"join.reduce", "join", cleanupPhases, 30,
     fun | .join .. => true | _ => false⟩ joinReduceRule,
   .ofExpansion ⟨"sort.compose", "sort", cleanupPhases, 30,
     fun | .sort .. => true | _ => false⟩ composeLimitsRule,
   .ofExpansion ⟨"recursive.zero", "recursion", cleanupPhases, 30,
     fun | .repeatUnion spec .. => spec.limit == 0 | _ => false⟩ zeroLimitRule,
   .ofExpansion ⟨"recursive.impossible", "graph", cleanupPhases, 31,
     fun | .repeatUnion spec .. => spec.limit != 0 | _ => false⟩
     Rules.Graph.Reachability.impossibleEdgeRule,
   .ofExpansion ⟨"filter.trivial", "predicate", cleanupPhases, 40,
     fun | .filter .. => true | _ => false⟩ trivialRule,
   .ofExpansion ⟨"materialize.share", "materialization", cleanupPhases, 50,
     fun _ => true⟩ shareRule,
   .ofPass ⟨"filter.swap", "predicate", [.explore], 10,
     fun | .filter .. => true | _ => false⟩ (fun _ => swapFilters),
   .ofExpansion ⟨"filter.push", "predicate", [.explore], 20,
     fun | .filter .. => true | _ => false⟩ pushDownRule]

def standardRegistry : Registry :=
  (Registry.create standardRules).get (by decide)

end SummonDB.DAG
