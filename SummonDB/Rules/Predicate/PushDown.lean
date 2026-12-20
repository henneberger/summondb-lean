import SummonDB.Rules.Join.PushDown
import SummonDB.Rules.Projection.PushDown
import SummonDB.Rules.SetOperation.PushDown
import SummonDB.Rules.Predicate.Merge
import SummonDB.Rewrite.Composition

namespace SummonDB.DAG

def filterThroughSpool : FilterRule where
  match? p
    | .tableSpool i => some [.tableSpool 0, .filter p i]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> simp at h
    subst out
    rfl

def pushDownRule : Expansion :=
  (filterThroughProject.orElse mergeFilters |>.orElse filterThroughUnion
    |>.orElse filterIntoJoin).expand

def pushDown : Pass := pushDownRule.toPass "pushDown"

end SummonDB.DAG
