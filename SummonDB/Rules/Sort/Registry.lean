import SummonDB.Rules.Sort.Span
import SummonDB.Rules.Sort.Exchange
import SummonDB.Rules.Sort.Eliminate
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Sort.Limit
import SummonDB.Rules.Sort.Order
import SummonDB.Rules.Sort.TopKJoinPush

namespace SummonDB.DAG

/-- Retain offset plus fetch below the exchange and discard the offset above it. -/
def localSortWiden : Expansion where
  apply g n := match n with
    | .sort ks (off+1) (some len) i => match prior g i with
      | .exchange d j =>
        ⟨[.sort [] (off+1) none 0, .exchange d 0, .sort ks 0 (some (off+1+len)) j],0⟩
      | _ => .keep n
    | _ => .keep n
  sound db g n := by
    split
    · next ks off len i =>
      split
      · next d j hi =>
        let rows := orderRows ks (read (tables db g) j)
        change (rows.take (off+1+len)).drop (off+1) =
          ((orderRows ks (read (tables db g) i)).drop (off+1)).take len
        rw [← prior_exec db g i, hi, List.drop_take, Nat.add_sub_cancel_left]
        rfl
      · rfl
    · rfl

def sortRules : List Rule :=
  [.ofExpansion ⟨"sort.compose", "sort", cleanupPhases, 30,
     fun | .sort .. => true | _ => false⟩ composeLimitsRule]

/-- Candidate sort rules ready for coordinator (`00`) registration with witnesses. -/
def sortCandidateRules : List Rule :=
  [ .ofExpansion ⟨"sort.key-reduce", "sort", cleanupPhases, 28,
      fun | .sort .. | .sortExchange .. => true | _ => false⟩ sortKeyReduceRule
  , .ofExpansion ⟨"sort.limit-pushdown", "sort", [.normalize, .explore], 29,
      fun | .sort .. => true | _ => false⟩ sortLimitPushdownRule
  , .ofExpansion ⟨"sort.elim", "sort", cleanupPhases, 27,
      fun | .sort (_ :: _) .. => true | _ => false⟩ sortElimRule
  , .ofExpansion ⟨"sort.topk-repartition-pushdown", "sort", [.explore], 28,
      fun | .sort (_ :: _) _ (some _) _ => true | _ => false⟩ topKShuffleRule
  , .ofExpansion ⟨"sort.order-preserving-variants", "sort", [.explore], 28,
      fun | .sort (_ :: _) 0 none _ => true | _ => false⟩ sortPreservingExchangeRule
  , .ofExpansion ⟨"sort.local-sort-widen", "sort", [.explore], 29,
      fun | .sort _ (_+1) (some _) _ => true | _ => false⟩ localSortWiden
  , .ofExpansion ⟨"sort.interesting-orders-fsm", "sort", [.explore], 29,
      fun | .sort (_ :: _) .. => true | _ => false⟩ interestingOrder
  , .ofExpansion ⟨"sort.limit-proj-push", "sort", cleanupPhases, 29,
      fun | .sort [] _ (some _) _ => true | _ => false⟩ limitThroughProjectRule
  , .ofExpansion ⟨"sort.topn-left-join-push", "sort", [.explore], 27,
      fun | .sort (_ :: _) 0 (some _) _ => true | _ => false⟩ topNLeftJoinPushRule
  -- Keep the original join available when the extra eligibility probe costs more.
  , .ofTypedBagPass ⟨"sort.topk-semi-eligibility", "sort", [.explore], 28,
      fun | .sort (_ :: _) _ (some _) _ => true | _ => false⟩ fun sources =>
        { name := "sort.topk-semi-eligibility"
          run := Rules.Sort.TopKJoinPush.topKSemiEligibility sources
          preserves := Rules.Sort.TopKJoinPush.topKSemiEligibility_refines_bag sources }
  , .ofExpansion ⟨"sort.split-span-union", "sort", [.explore], 29,
      fun | .sort (_ :: _) 0 none _ => true | _ => false⟩ Spans.splitSpanUnion ]

def sortFamily : List Rule :=
  sortRules ++ sortCandidateRules

end SummonDB.DAG
