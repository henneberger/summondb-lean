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
  | .repeatUnion .. => zeroLimitRule
  | _ => trivialRule

def structural := structuralRule.toPass "structural"

def cleanup : List Pass := [simplify, structural, share]

def scheduleWith (pushes : List Pass) : List Pass :=
  cleanup ++ [swapFilters] ++ pushes ++ cleanup

def schedule := scheduleWith [pushDown]

def perNode (g : Graph) : List Pass :=
  scheduleWith ((List.range g.length).map fun i =>
    pushDownRule.toPass s!"pushDown[{i}]" (some i))

end SummonDB.DAG
