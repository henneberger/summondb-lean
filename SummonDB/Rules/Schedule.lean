import SummonDB.Rules.Access.Interleaved
import SummonDB.Rules.Join.Spool
import SummonDB.Rules.Projection.Placement
import SummonDB.Rules.Predicate.Sealed
import SummonDB.Rules.Projection.Generated
import SummonDB.Rules.Window.Pattern
import SummonDB.Rules.Join.Temporal
import SummonDB.Rules.Decorrelation.Unnest
import SummonDB.Rules.JoinOrder.Strategies
import SummonDB.Rules.Access.TopFetch
import SummonDB.Rules.Graph.EdgeBind
import SummonDB.Rules.Projection.PushExpr
import SummonDB.Rules.Materialization.UnionReuse
import SummonDB.Rules.Stream.ConstantAnti
import SummonDB.Rules.Graph.Optional
import SummonDB.Rules.Stream.JoinWidth
import SummonDB.Rules.Stream.Inequality
import SummonDB.Rules.Graph.CountLimit
import SummonDB.Rules.Predicate.Membership
import SummonDB.Rules.Access.Exclusion
import SummonDB.Rules.Join.Self
import SummonDB.Rules.Projection.Literals
import SummonDB.Rules.Recursion.Cycle
import SummonDB.Rules.Projection.Prune
import SummonDB.Rules.SetOperation.Flatten
import SummonDB.Rules.Physical.Shuffle
import SummonDB.Rules.Projection.Common
import SummonDB.Rules.Access.Registry
import SummonDB.Rules.Decorrelation.Registry
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Physical.Registry
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Rules.Storage.Registry
import SummonDB.Rules.Stream.Registry
import SummonDB.Rules.Window.Registry
import SummonDB.Rules.Join.CandidateRegistry
import SummonDB.Rewrite.Scheduling.HEP
import SummonDB.Rules.Predicate.Registry
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.Join.Registry
import SummonDB.Rules.Sort.Registry
import SummonDB.Rules.SetOperation.Factor
import SummonDB.Rules.Recursion.Registry
import SummonDB.Rules.Materialization.Registry

namespace SummonDB.DAG

def standardRules : List Rule :=
  normalizationRules ++ aggregateRules ++ joinRules ++ sortRules ++ recursionRules ++
    filterRules ++ sharingRules ++ explorationRules ++ [factorUnionAlternative, commonExpressionRule] ++
    scalarWave08Rules ++ accessRules ++ joinCandidateRules ++ joinOrderCandidateRules ++
    Rules.Decorrelation.decorrelationRules ++ aggregateCandidateRules ++ sortCandidateRules ++
    setOpCandidateRules ++ windowCandidateRules ++ materializationExtendedRules ++ physicalRules ++
    recursionExtendedRules ++ Rules.Graph.graphRules ++ storageRules ++ streamCandidateRules
    ++ [interleavedRule, cteFilterRule, placementRule, sealValuesRule, Generated.rule, singleRowPattern, temporalRule, uncollectRule]
    ++ orderStrategyRules ++ membershipRules ++ [ShuffleTopicRule, FlattenTopicRule, PruneTopicRule, CycleTopicRule,
      LiteralsTopicRule, SelfTopicRule, ExclusionTopicRule, CountLimitTopicRule,
      InequalityTopicRule, JoinWidthTopicRule, OptionalTopicRule, ConstantAntiTopicRule,
      UnionReuseTopicRule, PushExprTopicRule, EdgeBindTopicRule, TopFetchTopicRule]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def standardRegistry : Registry :=
  (Registry.create standardRules).get (by decide)

end SummonDB.DAG
