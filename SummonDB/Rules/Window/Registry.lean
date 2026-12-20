import SummonDB.Rules.Window.Top
import SummonDB.Rules.Window.Lower
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Window.Simplify

namespace SummonDB.DAG

/-- Candidate window rules ready for coordinator (`00`) registration with witnesses. -/
def windowCandidateRules : List Rule :=
  [ .ofExpansion ⟨"window.frame-optimize", "window", cleanupPhases, 36,
      fun | .window .. => true | _ => false⟩ windowFrameOptimizeRule
  , .ofExpansion ⟨"window.merge", "window", cleanupPhases, 37,
      fun | .window .. => true | _ => false⟩ windowMergeRule
  , .ofExpansion ⟨"win.prune", "window", cleanupPhases, 34,
      fun | .project .. => true | _ => false⟩ windowPruneRule
  , .ofExpansion ⟨"win.to-agg", "window", [.explore], 37,
      fun | .window .. => true | _ => false⟩ windowToAggRule
  , .ofExpansion ⟨"win.topn", "window", [.explore], 28,
      fun | .filter .. => true | _ => false⟩ windowFirstRule ]

end SummonDB.DAG
