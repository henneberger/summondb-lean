import SummonDB.Rules.Predicate.Normalize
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

def structuralRule : Expansion := Expansion.dispatch fun
  | .join .. => joinReduceRule
  | .sort .. => composeLimitsRule
  | .repeatUnion spec .. =>
    if spec.limit == 0 then zeroLimitRule else Rules.Graph.Reachability.impossibleEdgeRule
  | _ => trivialRule

def structural := structuralRule.toPass "structural"

def cleanup : List Pass := [scalarNormalize, structural, share]

def scheduleWith (pushes : List Pass) : List Pass :=
  cleanup ++ [swapFilters] ++ pushes ++ cleanup

def schedule := scheduleWith [pushDown]

def perNode (g : MultiRoot) : List Pass :=
  scheduleWith ((List.range g.graph.length).map fun i =>
    pushDownRule.toPass s!"pushDown[{i}]" (some i))

end SummonDB.DAG
