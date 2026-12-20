import SummonDB.Rules.Aggregate.Keys
import SummonDB.Rules.Aggregate.Combine
import SummonDB.Rules.Aggregate.Distinct
import SummonDB.Rules.Aggregate.Stack
import SummonDB.Rules.Aggregate.Filter
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Aggregate.Reduce
import SummonDB.Rules.Aggregate.Simplify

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
  , .ofExpansion ⟨"agg.distinct-to-groupby", "aggregate", [.explore], 28,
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
      fun | .aggregate spec _ => spec.sets.isNone | _ => false⟩ (rekeyRule true) ]

end SummonDB.DAG
