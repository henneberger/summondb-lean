import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Stream.Rewrite

namespace SummonDB.DAG

/-- Candidate streaming/incremental DAG rewrite rules ready for Coordinator 00 registration
alongside positive changed-DAG witnesses and negative controls. -/
def streamCandidateRules : List Rule :=
  [ .ofExpansion ⟨"stream.filter-fuse", "stream", cleanupPhases, 60,
      fun | .filter .. => true | _ => false⟩ Rules.Stream.filterFuseRule
  , .ofExpansion ⟨"stream.calc-fuse", "stream", [.explore], 61,
      fun | .project .. => true | _ => false⟩ Rules.Stream.calcFuseRule
  , .ofExpansion ⟨"stream.exchange-elide", "stream", cleanupPhases, 62,
      fun | .exchange .. => true | _ => false⟩ Rules.Stream.exchangeElideRule
  , .ofExpansion ⟨"stream.calc-trivial", "stream", cleanupPhases, 63,
      fun | .calc .. => true | _ => false⟩ Rules.Stream.calcTrivialRule ]

end SummonDB.DAG
