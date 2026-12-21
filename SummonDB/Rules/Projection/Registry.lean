import SummonDB.Rules.Projection.Placement
import SummonDB.Rules.Projection.Generated
import SummonDB.Rules.Projection.Common
import SummonDB.Rules.Projection.PushExpr
import SummonDB.Rules.Projection.Prune
import SummonDB.Rules.Projection.JoinPrune
import SummonDB.Rules.Projection.Literals
namespace SummonDB.DAG

def projectionFamily : List Rule :=
  [commonExpressionRule, subexprCseRule, placementRule, Generated.rule, PruneTopicRule, joinPruneRule, LiteralsTopicRule, PushExprTopicRule]

end SummonDB.DAG
