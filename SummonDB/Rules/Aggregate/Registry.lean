import SummonDB.Rules.Factorization.LeftJoinHistogram
import SummonDB.Rules.Aggregate.ArgmaxJoin
import SummonDB.Rules.Aggregate.Subsumption
import SummonDB.Rules.Aggregate.GlobalRollup
import SummonDB.Rules.Aggregate.KeyElim
import SummonDB.Rules.Aggregate.FactorProduct
import SummonDB.Rules.Aggregate.SemiPush
import SummonDB.Rules.Aggregate.TopKey
import SummonDB.Rules.Aggregate.Domain
import SummonDB.Rules.Aggregate.Keys
import SummonDB.Rules.Aggregate.Combine
import SummonDB.Rules.Aggregate.Distinct
import SummonDB.Rules.Aggregate.Stack
import SummonDB.Rules.Aggregate.Filter
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Aggregate.Reduce
import SummonDB.Rules.Aggregate.Simplify
import SummonDB.Rules.Aggregate.Deduplicate

namespace SummonDB.DAG

def aggregateRules : List Rule :=
  [.ofExpansion ⟨"aggregate.reduce", "aggregate", cleanupPhases, 25,
     fun | .aggregate spec _ => spec.isGlobal | _ => false⟩ aggregateReduceRule]

/-- Candidate aggregate rules ready for coordinator (`00`) registration with witnesses. -/
def aggregateCandidateRules : List Rule :=
  [ .ofExpansion ⟨"aggregate.call-simplify", "aggregate", cleanupPhases, 22,
      fun | .aggregate _ _ => true | _ => false⟩ aggCallSimplifyRule
  , .ofExpansion ⟨"aggregate.reuse", "aggregate", cleanupPhases, 23,
      fun | .aggregate spec _ => spec.calls.eraseDups.length < spec.calls.length | _ => false⟩
      aggReuseRule
  , .ofExpansion ⟨"aggregate.const-keys", "aggregate", cleanupPhases, 24,
      fun | .aggregate spec _ => spec.hasEliminableConstKey | _ => false⟩ aggConstKeyRule
  , .ofExpansion ⟨"aggregate.union-pushdown", "aggregate", [.explore], 26,
      fun | .aggregate spec _ => spec.pushableThroughUnionAll | _ => false⟩ aggUnionPushdownRule
  , .ofExpansion ⟨"agg.filter-extract", "aggregate", [.normalize, .explore], 21,
      fun | .aggregate spec _ => spec.isGlobal | _ => false⟩ extractAggregateFilterRule
  , .ofExpansion ⟨"agg.merge-stacked", "aggregate", cleanupPhases, 26,
      fun | .aggregate spec _ => spec.isGlobal | _ => false⟩ mergeStackedRule
  , .ofExpansion ⟨"agg.distinct-to-groupby", "aggregate", [.explore, .cleanup], 28,
      fun | .union false .. => true | _ => false⟩ distinctToGroupRule
  , .ofExpansion ⟨"agg.groupby-elim", "aggregate", cleanupPhases, 27,
      fun | .aggregate spec _ => spec.calls.isEmpty | _ => false⟩ groupElimRule
  , .ofExpansion ⟨"agg.two-phase", "aggregate", [.explore], 28,
      fun | .aggregate spec _ => spec.pushableThroughUnionAll | _ => false⟩ partialGatherRule
  , .ofExpansion ⟨"agg.scalar-aggregate-merge", "aggregate", cleanupPhases, 28,
      fun | .join .inner (.const true) .. => true | _ => false⟩ scalarMergeRule
  , .ofExpansion ⟨"agg.state-class-split", "aggregate", [.explore], 28,
      fun | .aggregate spec _ => spec.isGlobal | _ => false⟩ stateSplitRule
  , .ofExpansion ⟨"agg.minmax-index", "aggregate", cleanupPhases, 28,
      fun | .aggregate spec _ => spec == globalGroup [.count] | _ => false⟩ metadataCountRule
  , .ofExpansion ⟨"agg.grouping-sets", "aggregate", [.explore], 28,
      fun | .aggregate spec _ => spec.sets.isSome | _ => false⟩ expandGroupingSetsRule
  , .ofExpansion ⟨"agg.eager", "aggregate", [.explore], 28,
      fun | .aggregate spec _ => spec.calls.isEmpty | _ => false⟩ eagerDistinctRule
  , .ofExpansion ⟨"agg.pullup", "aggregate", [.explore], 28,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩ pullupDistinctRule
  , .ofExpansion ⟨"agg.groupby-reduce", "aggregate", cleanupPhases, 28,
      fun | .aggregate spec _ => spec.sets.isNone | _ => false⟩ (rekeyRule false)
  , .ofExpansion ⟨"agg.groupby-reorder", "aggregate", [.explore], 28,
      fun | .aggregate spec _ => spec.sets.isNone | _ => false⟩ (rekeyRule true)
  , .ofExpansion ⟨"agg.distinct-split", "aggregate", [.explore], 29,
      fun | .aggregate s _ => s.calls.any (·.distinct) | _ => false⟩ distinctSplit
  , .ofExpansion ⟨"agg.injective-key-elim", "aggregate", [.explore], 29,
      fun | .aggregate ⟨[_, .abs _],none,_⟩ _ => true | _ => false⟩ injectiveKey
  , .ofExpansion ⟨"agg.domain-restriction", "aggregate", [.explore], 29,
      fun | .join .semi .. => true | _ => false⟩ restrictDomain
  , .ofExpansion ⟨"agg.distinct-join-components", "aggregate", [.explore], 29,
      fun | .aggregate s _ => s.calls.isEmpty | _ => false⟩ distinctComponents
  , .ofExpansion ⟨"agg.semi-cte-reuse", "aggregate", [.explore], 29,
      fun | .join .semi .. => true | _ => false⟩ semiSink
  , .ofExpansion ⟨"agg.limited-distinct", "aggregate", [.explore], 29,
      fun | .sort [] 0 (some 1) _ => true | _ => false⟩ limitedDistinct
  , .ofExpansion ⟨"agg.groupby-top-key", "aggregate", [.explore], 29,
      fun | .sort [⟨0,_,_⟩] _ (some _) _ => true | _ => false⟩ groupTopKey
  , .ofExpansion ⟨"agg.measures", "aggregate", [.explore], 29,
      fun | .aggregate ⟨[],none,[⟨.avg _,_,_,_⟩]⟩ _ => true | _ => false⟩ expandMeasure
  , .ofExpansion ⟨"agg.percentile-fusion", "aggregate", [.explore], 29,
      fun | .join .inner (.const true) .. => true | _ => false⟩ fuseRanks
  , .ofExpansion ⟨"col.topn-metric-first", "aggregate", [.explore], 29,
      fun | .sort [⟨1,_,_⟩] _ (some _) _ => true | _ => false⟩ metricFirst
  , .ofExpansion ⟨"col.tsdb-post-agg-dim-extract", "aggregate", [.explore], 29,
      fun | .aggregate ⟨[_,.call _ _ _],none,_⟩ _ => true | _ => false⟩ lateDimension ]

def aggregateFamily : List Rule :=
  aggregateRules ++ aggregateCandidateRules ++
    [ factorProductRule
    , aggSemiPushRule
    , aggUniqueKeyElimRule
    , .ofExpansion ⟨"agg.nonnull-count-star", "aggregate", cleanupPhases, 24,
        fun | .aggregate spec _ => spec.calls.any fun c =>
              !c.distinct && (match c.fn with | .countExpr (.col _) => true | _ => false)
            | _ => false⟩
        nonNullCountToStarRule
    , .ofExpansion ⟨"agg.global-from-grouped", "aggregate", [.normalize, .explore, .cleanup], 31,
        fun | .aggregate g _ => g.keys.isEmpty && g.sets.isNone | _ => false⟩
        globalFromGroupedRule
    , .ofExpansion ⟨"agg.argmax-join", "aggregate", [.explore], 45,
        fun | .join .inner .. => true | _ => false⟩
        argmaxJoinExpansion
    , .ofBagExpansion ⟨"agg.weighted-left-count", "aggregate", [.explore], 28,
        fun | .aggregate spec _ => (Factorization.LeftJoinHistogram.matchInnerCountGrouping spec).isSome
            | _ => false⟩
        Factorization.LeftJoinHistogram.weightedCountExpansion
    , reuseGroupedResultsRule
    , coarseSubsumptionRule
    , restrictAggDomainJoinRule
    , restrictProjectedDomainRule ]

end SummonDB.DAG
