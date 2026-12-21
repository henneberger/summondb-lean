import SummonDB.Rules.Materialization.Share
import SummonDB.Rules.Predicate.Sealed
import SummonDB.Rules.Predicate.Partition
import SummonDB.Rules.Predicate.Having
import SummonDB.Rules.Join.Existence
import SummonDB.Rules.Join.SplitPred
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Predicate.Normalize
import SummonDB.Rules.Predicate.TypedEmpty
import SummonDB.Rules.Predicate.NonNull
import SummonDB.Rules.Expression.Simplify
import SummonDB.Rules.Predicate.PushDown
import SummonDB.Rules.Predicate.Reorder
import SummonDB.Rules.Predicate.Trivial
import SummonDB.Rules.Predicate.OrFactor
import SummonDB.Rules.Projection.Compose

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
     fun | .filter .. => true | _ => false⟩ pushDownRule,
   .ofExpansion ⟨"pred.pushdown-join", "predicate", [.normalize, .explore], 21,
     fun | .filter .. => true | _ => false⟩ filterThroughJoin,
   .ofTypedBagPass ⟨"pred.split-inner-join", "predicate", [.normalize, .explore, .cleanup], 26,
     fun | .join .inner .. | .filter .. | .calc .. => true | _ => false⟩ deepFilterPushPass,
   .ofExpansion ⟨"pred.pushdown-cte", "predicate", [.explore], 22,
     fun | .filter .. => true | _ => false⟩ filterThroughSpool.expand,
   .ofExpansion ⟨"pred.pushdown-agg", "predicate", [.explore], 23,
     fun | .filter .. => true | _ => false⟩ filterThroughGrouping.expand,
   .ofExpansion ⟨"pred.pushdown-window", "predicate", [.explore], 24,
     fun | .filter .. => true | _ => false⟩ filterWindow]

/-- Family registry fragment for Wave 08 scalar, non-null, and projection rules
    (prepared for coordinator 00 to enable together without altering existing registered lists). -/
def scalarWave08Rules : List Rule :=
  [nonNullSimplifyRule,
   .ofExpansion ⟨"filter.calc-merge", "predicate", [.explore], 22,
     fun | .filter .. => true | _ => false⟩ filterThroughCalc.expand] ++
  projectionRules

/-- Expose a repeated conjunct before sharing, retaining the residual on its
    own branch. Both rewrites must survive together in the search beam. -/
private def splitSharedFilter (common : Pred) : Expansion where
  apply _ n := match n with
    | .filter (.and p q) i =>
      if q == common then ⟨[.filter p 0, .filter q i], 0⟩
      else if p == common then ⟨[.filter q 0, .filter p i], 0⟩
      else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p i =>
      cases p with
      | and a b =>
        dsimp only
        split_ifs
        all_goals first | rfl | simp only [Replacement.result, List.cons_append,
          List.nil_append, tables_cons, read, List.getElem?_cons_zero, Option.getD_some, Node.exec, List.filter_filter]
        all_goals apply List.filter_congr; intro r _; simp [Bool.and_comm]
      | _ => rfl
    | _ => rfl

private def sharedFilterRule : Rule where
  toRuleDescriptor := ⟨"pred.share-conjunct", "predicate", [.cleanup], 48,
    fun | .filter (.and ..) _ => true | _ => false⟩
  generate p :=
    let common := p.dag.graph.filterMap fun
      | .filter q _ => some q
      | _ => none
    common.eraseDups.filterMap fun q => do
      guard (p.dag.graph.any fun
        | .filter (.and a b) _ => a == q || b == q
        | _ => false)
      let a ← Alternative.fromPass p ((splitSharedFilter q).toPass "split-conjunct")
      let b ← Alternative.fromPass a.output share
      return a.thenDo b

def predicateFamily : List Rule :=
  normalizationRules ++
    filterRules ++
    explorationRules ++
    scalarWave08Rules ++
    membershipRules ++
    [sealValuesRule, sharedFilterRule,
     .ofExpansion ⟨"pred.or-factor", "predicate", [.normalize], 15,
       fun | .filter .. | .join .inner .. => true | _ => false⟩ orFactorExpansion]

end SummonDB.DAG
