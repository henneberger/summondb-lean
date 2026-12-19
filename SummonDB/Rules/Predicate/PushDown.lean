import SummonDB.Rules.Join.PushDown
import SummonDB.Rules.Projection.PushDown
import SummonDB.Rules.SetOperation.PushDown
import SummonDB.Rules.Predicate.Merge
import SummonDB.Rewrite.Composition

namespace SummonDB.DAG

def pushDownRule : Expansion :=
  (filterThroughProject.orElse mergeFilters |>.orElse filterThroughUnion
    |>.orElse filterIntoJoin).expand

def pushDown : Pass := pushDownRule.toPass "pushDown"

end SummonDB.DAG
