import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Window.Simplify

namespace SummonDB.DAG

/-- Candidate window rules ready for coordinator (`00`) registration with witnesses. -/
def windowCandidateRules : List Rule :=
  [ .ofExpansion ⟨"window.frame-optimize", "window", cleanupPhases, 36,
      fun | .window .. => true | _ => false⟩ windowFrameOptimizeRule
  , .ofExpansion ⟨"window.merge", "window", cleanupPhases, 37,
      fun | .window .. => true | _ => false⟩ windowMergeRule ]

end SummonDB.DAG
