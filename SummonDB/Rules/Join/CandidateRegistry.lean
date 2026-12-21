import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Join.Existence
import SummonDB.Rules.Join.OuterToInner
import SummonDB.Rules.Join.Elimination
import SummonDB.Rules.Join.UniqueElim
import SummonDB.Rules.Join.Transitive
import SummonDB.Rules.JoinOrder.Enumeration
import SummonDB.Rules.JoinOrder.InnerComm
import SummonDB.Rules.Join.SemiReduce
import SummonDB.Rules.Join.SemiPullup
import SummonDB.Rules.Join.LeftToInner

namespace SummonDB.DAG

/-- Candidate wave-09 join transformation rules for Coordinator 00 to enable together with
their positive changed-DAG witnesses. Leaves `joinRules` unchanged until that gate. -/
def joinCandidateRules : List Rule :=
  [.ofExpansion ⟨"join.left-to-inner", "join", [.normalize, .explore, .cleanup], 10,
      fun | .filter .. | .calc .. => true | _ => false⟩ leftToInnerExpansion,
   .ofExpansion ⟨"pred.push-left-join", "join", [.normalize, .explore, .cleanup], 11,
      fun | .filter .. => true | _ => false⟩ pushFilterLeftJoinExpansion,
   .ofExpansion ⟨"join.outer-to-inner", "join", cleanupPhases, 25,
      fun | .filter .. => true | _ => false⟩ outerToInnerExpansion,
   .ofPass ⟨"join.empty-prune", "join", cleanupPhases, 26,
      fun | .join .. => true | _ => false⟩ emptyJoinPass,
   .ofExpansion ⟨"join.empty-anti-bypass", "join", cleanupPhases, 27,
      fun | .join .anti .. | .join .semi .. => true | _ => false⟩ emptyAntiBypassExpansion,
   .ofExpansion ⟨"join.cross-to-inner", "join", [.normalize, .explore, .cleanup], 28,
      fun | .filter .. => true | _ => false⟩ crossToInnerRule.expand,
   .ofExpansion ⟨"join.single-row-values", "join", cleanupPhases, 29,
      fun | .join .inner .. => true | _ => false⟩ singleRowValuesExpansion,
   .ofExpansion ⟨"join.semijoin-idempotence", "join", cleanupPhases, 31,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩ semijoinIdemExpansion,
   .ofExpansion ⟨"join.elim-outer-unique", "join", cleanupPhases, 32,
      fun | .project .. => true | _ => false⟩ uniqueJoinElimExpansion,
   .ofExpansion ⟨"join.transitive-filter", "join", [.explore], 22,
      fun | .join .inner .. => true | _ => false⟩ transitiveFilterExpansion,
   .ofExpansion ⟨"join.redundant-distinct", "join", [.explore], 33,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩ dropExistenceDistinct,
   .ofExpansion ⟨"join.semi-below-inner", "join", [.explore], 32,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩ semiBelowInnerExpansion,
   .ofPass ⟨"join.projected-semi-push", "join", [.explore], 32,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩ (fun _ => projectedSemiPush),
   .ofExpansion ⟨"join.inner-below-semi", "join", [.explore], 33,
      fun | .join .inner .. => true | _ => false⟩ innerBelowSemiExpansion,
   semiReduceRule]

/-- Candidate wave-09 exact join-order exploration rules for Coordinator 00 to enable together. -/
def joinOrderCandidateRules : List Rule :=
  [.ofExpansion ⟨"order.bushy", "join-order", [.explore], 30,
      fun | .join .inner .. => true | _ => false⟩ innerAssocExpansion,
   .ofExpansion ⟨"order.outer-reorder", "join-order", [.explore], 31,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩ semiAntiReorderExpansion,
   .ofExpansion ⟨"order.semi-right-comm", "join-order", [.explore], 32,
      fun | .join .semi .. | .join .anti .. => true | _ => false⟩ semiRightCommExpansion,
   innerCommRule]

end SummonDB.DAG
