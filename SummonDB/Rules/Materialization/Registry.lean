import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Materialization.Share
import SummonDB.Rules.Materialization.EquivShare
import SummonDB.Rules.Materialization.SnapshotSetOp

namespace SummonDB.DAG

def sharingRules : List Rule :=
  [.ofExpansion ⟨"materialize.share", "materialization", cleanupPhases, 50,
     fun _ => true⟩ shareRule]

/-- Extended certified materialization, spool, snapshot, and set-op reuse rules
    for Coordinator 00 integration. -/
def materializationExtendedRules : List Rule :=
  [.ofExpansion ⟨"materialize.equiv-share", "materialization", cleanupPhases, 49,
     fun _ => true⟩ Rules.Materialization.equivShareRule,
   .ofExpansion ⟨"materialize.spool-inline", "materialization", [.explore], 51,
     fun | .tableSpool _ => true | _ => false⟩ Rules.Materialization.spoolInlineRule,
   .ofExpansion ⟨"materialize.snapshot", "materialization", cleanupPhases, 48,
     fun | .snapshot .. => true | _ => false⟩ Rules.Materialization.snapshotSimplifyRule,
   .ofExpansion ⟨"merge.setop-reuse", "materialization", cleanupPhases, 47,
     fun | .union .. | .intersect .. | .minus .. => true | _ => false⟩
     Rules.Materialization.setOpReuseRule]

end SummonDB.DAG
